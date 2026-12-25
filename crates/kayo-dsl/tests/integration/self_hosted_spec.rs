//! Self-hosted `kayo-lang` formal specification verification tests (`semantics/kayo-lang/spec/`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use kayo_dsl::lang::audit::grammar_analysis::{
    GrammarClass, GrammarClassRequirement, analyze_grammar,
};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_fn_with_coverage};
use kayo_dsl::lang::val::CtorVal;
use kayo_dsl::lang::project::load_project_with_overrides;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "proves LR(1) unambiguity and lossless CST + canonical AST roundtrip across all declared files"
)]
fn self_hosted_kayo_grammar_is_proved_lr1_and_parses_all_corpus_and_spec_files() {
    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj = load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");
    assert!(!core.grammars.is_empty(), "expected KayoLang grammar");

    let proof = analyze_grammar("kayo-lang", &core.grammars[0], GrammarClassRequirement::Lr1);
    eprintln!(
        "KayoLang grammar: class={:?} states={} rules={} conflicts={} witness={:?}",
        proof.class,
        proof.lr1_states,
        proof.rule_count,
        proof.conflicts.len(),
        proof.ambiguity_witness
    );
    for (i, c) in proof.conflicts.iter().enumerate().take(40) {
        eprintln!("  conflict {}: {c}", i + 1);
    }

    // Parse all corpus `.kayo` files using the self-hosted `KayoLang` grammar!
    let corpus_dir = repo_root().join("semantics/kayo-lang/corpus");
    let mut files: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read corpus dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    files.sort();
    let lang = corpus_dir.parent().expect("language directory");
    let declared = kayo_dsl::lang::flow::source_corpus_files(lang).expect("source corpus");
    assert_eq!(
        files,
        declared
            .into_iter()
            .filter(|p| p.parent() == Some(corpus_dir.as_path()))
            .collect::<Vec<_>>()
    );

    // Also verify true metacircular self-parsing: KayoLang parses all of its own spec files!
    let spec_dir = repo_root().join("semantics/kayo-lang/spec");
    let mut spec_files: Vec<PathBuf> = fs::read_dir(&spec_dir)
        .expect("read spec dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    spec_files.sort();
    assert_eq!(spec_files.len(), 15, "expected 15 self-hosted spec .kayo files");
    files.extend(spec_files);

    let mut parsed_ok = 0usize;
    let mut failed = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("read corpus file");
        let name = path
            .file_name()
            .expect("filename")
            .to_string_lossy()
            .into_owned();
        let (out, _, _) = eval_fn_with_coverage(&core, "parse_kayo_ok", vec![Val::str(src.clone())], &BTreeMap::new());
        if matches!(out, EvalOutcome::Finished(Val::Bool(true))) {
            parsed_ok += 1;
        } else {
            // Find the first top-level item that fails to parse for clear diagnostics.
            let mut detail = format!("{out:?}");
            let mut cur = String::new();
            let mut first_line = 1usize;
            for (li, line) in src.lines().enumerate() {
                if (line.starts_with("fn ") || line.starts_with("struct ") || line.starts_with("enum ")) && !cur.trim().is_empty() {
                    let (r, _, _) = eval_fn_with_coverage(&core, "parse_kayo_ok", vec![Val::str(cur.clone())], &BTreeMap::new());
                    if !matches!(r, EvalOutcome::Finished(Val::Bool(true))) {
                        detail = format!("{out:?} (first failing item at line {first_line}: {})", cur.lines().next().unwrap_or(""));
                        break;
                    }
                    cur.clear();
                    first_line = li + 1;
                }
                cur.push_str(line);
                cur.push('\n');
            }
            failed.push((name, detail));
        }
    }
    eprintln!("Self-hosted KayoLang parsed {parsed_ok}/{} corpus files", files.len());
    for (f, err) in &failed {
        eprintln!("  PARSE FAIL: {f} -> {err}");
    }

    assert_eq!(
        proof.class,
        GrammarClass::Lr1,
        "KayoLang grammar must be proved LR(1) unambiguous (conflicts={})",
        proof.conflicts.len()
    );
    assert!(failed.is_empty(), "failed to parse {} corpus files", failed.len());

    // Bidirectional Roundtrip Laws on all corpus + spec files:
    // 1. Lossless CST: `unparse_cst(parse_cst(src)) == src` byte-for-byte
    // 2. Canonical AST: `parse_cst(unparse(ast)).ast == ast`
    let g = &core.grammars[0];
    let mut cst_ok = 0usize;
    let mut ast_rt_ok = 0usize;
    let mut rt_failures = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("read file");
        let name = path
            .file_name()
            .expect("filename")
            .to_string_lossy()
            .into_owned();
        let Some(tree) = kayo_dsl::lang::cst::parse_cst_lr(g, &src) else {
            rt_failures.push(format!("{name}: parse_cst_lr returned None"));
            continue;
        };
        if kayo_dsl::lang::cst::cst_tree_from_green(g, &src).as_ref() != Some(&tree) {
            rt_failures.push(format!("{name}: green CST adapter differs from parse_cst_lr"));
        }
        let reconstructed = kayo_dsl::lang::cst::unparse_cst(&tree);
        if reconstructed == src {
            cst_ok += 1;
        } else {
            rt_failures.push(format!("{name}: lossless CST mismatch"));
            continue;
        }
        let Some(unparsed) = kayo_dsl::lang::cst::unparse_ast(g, &tree.ast) else {
            rt_failures.push(format!("{name}: unparse_ast returned None"));
            continue;
        };
        match kayo_dsl::lang::cst::parse_cst_lr(g, &unparsed) {
            Some(tree2) if tree2.ast == tree.ast => ast_rt_ok += 1,
            Some(tree2) => {
                let mut detail = format!("{name}: AST mismatch after parse(unparse(ast))");
                if let (Val::Ctor(cv), Val::Ctor(cv2)) = (&tree.ast, &tree2.ast)
                    && let (Some(Val::List(i1)), Some(Val::List(i2))) =
                        (cv.args.first(), cv2.args.first())
                {
                    for (idx, (a, b)) in i1.iter().zip(i2.iter()).enumerate() {
                        if a != b {
                            detail = format!(
                                "{name}: AST mismatch at item #{idx} (orig={a:?}, rt={b:?})"
                            );
                            break;
                        }
                    }
                }
                rt_failures.push(detail);
            }
            None => {
                let mut detail = format!(
                    "{name}: parse_cst_lr(unparse(ast)) returned None (len={})",
                    unparsed.len()
                );
                if let Val::Ctor(cv) = tree.ast
                    && let Some(Val::List(items)) = cv.args.first()
                {
                    for (idx, it) in items.iter().enumerate() {
                        let single = Val::ctor(
                            "KProgram",
                            "Program",
                            vec![Val::List(vec![it.clone()].into()), Val::List(Vec::new().into())],
                        );
                        if let Some(u) = kayo_dsl::lang::cst::unparse_ast(g, &single)
                            && kayo_dsl::lang::cst::parse_cst_lr(g, &u).is_none()
                        {
                            detail = format!("{name}: item #{idx} failed reparse: {u}");
                            break;
                        }
                    }
                }
                rt_failures.push(detail);
            }
        }
    }
    eprintln!(
        "Bidirectional Laws: lossless CST {cst_ok}/{}, canonical AST roundtrip {ast_rt_ok}/{}",
        files.len(),
        files.len()
    );
    for f in &rt_failures {
        eprintln!("  RT FAIL: {f}");
    }
    assert!(
        rt_failures.is_empty(),
        "{} roundtrip failures out of {} files",
        rt_failures.len(),
        files.len()
    );
}

#[test]
fn self_hosted_static_checker_matches_rust_oracle_on_all_corpus_files() {
    use kayo_dsl::lang::parser::parse_program;
    use kayo_dsl::lang::LangError;

    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj = load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");

    let corpus_dir = repo_root().join("semantics/kayo-lang/corpus");
    let mut files: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read corpus dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    files.sort();

    let mut matched = 0usize;
    let mut mismatches = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("read corpus file");
        let name = path
            .file_name()
            .expect("filename")
            .to_string_lossy()
            .into_owned();
        let expected_static: Option<String> = match parse_program(&src).and_then(|p| check_and_elaborate(&p)) {
            Ok(_) => None,
            Err(LangError::Refusal { code, .. }) => Some(code.to_owned()),
            Err(LangError::Parse { .. }) => Some("parse-error".to_owned()),
            Err(e) => Some(format!("other:{e}")),
        };
        let (out, _, _) = eval_fn_with_coverage(&core, "check_kayo_source", vec![Val::str(src)], &BTreeMap::new());
        let got_static: Option<String> = match out {
            EvalOutcome::Finished(Val::Ok(_)) => None,
            EvalOutcome::Finished(Val::Err(b)) => match *b {
                Val::Str(s) => Some(s.to_string()),
                other => Some(format!("{other:?}")),
            },
            other => Some(format!("eval-err:{other:?}")),
        };
        if got_static == expected_static {
            matched += 1;
        } else {
            mismatches.push(format!("{name}: expected={expected_static:?} got={got_static:?}"));
        }
    }
    eprintln!("Self-hosted static checker matched {matched}/{} corpus files", files.len());
    for m in &mismatches {
        eprintln!("  MISMATCH: {m}");
    }
    assert!(mismatches.is_empty(), "{} static checker mismatches", mismatches.len());
}

#[test]
fn flat_grammar_recursive_lists_agree_with_the_self_hosted_evaluator() {
    use kayo_dsl::lang::{core_eval::eval_program, elaborate_spec};

    let spec = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let project = load_project_with_overrides(&spec, &BTreeMap::new()).expect("load spec");
    let hosted = check_and_elaborate(&project.program).expect("elaborate spec");
    for (repeat, tokens, expected) in [
        ("+", r#""[", "1", ",", "[", "2", ",", "3", "]", "]""#, true),
        ("+", r#""[", "]""#, false),
        ("*", r#""[", "]""#, true),
        ("*", r#""[", "1", ",", "]""#, false),
        ("+", r#""[", "[", "1", "]""#, false),
    ] {
        let src = format!(
            r#"enum Tree {{ Leaf(Int), Branch(List<Tree>) }}
tokens Lex {{ Num: Int = "[0-9]+", }}
grammar Parse : Lex <-> Tree {{
    Num(n) <-> Tree::Leaf(n);
    "[" xs:{{Tree ","}}{repeat} "]" <-> Tree::Branch(xs);
}}
test t {{ Parse_parse([{tokens}]) is Option::Some(_) }}"#
        );
        let core = elaborate_spec(&src).expect("elaborate grammar");
        assert_eq!(
            eval_program(&core),
            EvalOutcome::Finished(Val::Bool(expected)),
            "{src}"
        );
        let got = eval_fn_with_coverage(
            &hosted,
            "eval_kayo_source",
            vec![Val::str(src.clone())],
            &BTreeMap::new(),
        )
        .0;
        assert_eq!(
            got,
            EvalOutcome::Finished(Val::Ok(Box::new(Val::str(format!("bool({expected})"))))),
            "{src}"
        );
    }
}

#[test]
fn undef_agrees_with_the_self_hosted_evaluator() {
    use kayo_dsl::lang::{core_eval::eval_program, elaborate_spec};

    let spec = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let project = load_project_with_overrides(&spec, &BTreeMap::new()).expect("load spec");
    let hosted = check_and_elaborate(&project.program).expect("elaborate spec");
    let src = r#"fn pick(b: Bool) -> U8 { if b { 7 } else { undef("neg_index") } }
test t { pick(false) }"#;
    let refusal = "undef:neg_index".to_owned();
    assert_eq!(
        eval_program(&elaborate_spec(src).expect("elaborate")),
        EvalOutcome::Refused(refusal.clone())
    );
    let got = eval_fn_with_coverage(
        &hosted,
        "eval_kayo_source",
        vec![Val::str(src)],
        &BTreeMap::new(),
    )
    .0;
    assert_eq!(got, EvalOutcome::Finished(Val::Err(Box::new(Val::str(refusal)))));
}

#[test]
fn undef_refuses_strictly_on_the_symbolic_leg() {
    use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, RefusalPhase, evaluate_leg};

    for (src, label) in [
        (
            r#"fn pick(b: Bool) -> U8 { if b { 7 } else { undef("neg_index") } }
test t { pick(false) }"#,
            "neg_index",
        ),
        (
            r#"fn f() -> U8 { let _: U8 = undef("unused"); 1 }
test t { f() }"#,
            "unused",
        ),
    ] {
        let expected = CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: format!("undef:{label}"),
        };
        for leg in [
            CompareLeg::CoreEval,
            CompareLeg::Native,
            CompareLeg::Symbolic,
        ] {
            assert_eq!(evaluate_leg(leg, src), expected, "{leg:?}: {src}");
        }
    }
}

#[test]
fn self_hosted_evaluator_matches_rust_oracle_on_all_corpus_files() {
    use kayo_dsl::lang::compare::canonicalize_val_for;
    use kayo_dsl::lang::core_eval::eval_program;
    use kayo_dsl::lang::parser::parse_program;
    use kayo_dsl::lang::LangError;

    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj = load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");
    let session = kayo_dsl::lang::core_eval::PreparedProgram::new(&core);
    let eval_limits = kayo_dsl::lang::core_eval::NormativeLimits {
        call_fuel: 300_000,
        ..kayo_dsl::lang::core_eval::NormativeLimits::DEFAULT
    };

    let corpus_dir = repo_root().join("semantics/kayo-lang/corpus");
    let mut files: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read corpus dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    files.sort();

    let mut matched = 0usize;
    let mut mismatches = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("read corpus file");
        let name = path
            .file_name()
            .expect("filename")
            .to_string_lossy()
            .into_owned();
        let expected: String = match parse_program(&src).and_then(|p| check_and_elaborate(&p)) {
            Ok(c) => match eval_program(&c) {
                EvalOutcome::Finished(v) => format!("ok:{}", canonicalize_val_for(&v, Some(&c))),
                EvalOutcome::Refused(refusal) => format!("refused:{refusal}"),
                EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
                EvalOutcome::SoundnessFault { reason } => panic!("{name}: soundness fault: {reason}"),
            },
            Err(LangError::Refusal { code, .. }) => format!("refused:{code}"),
            Err(LangError::Parse { .. }) => "refused:parse-error".to_owned(),
            Err(e) => format!("err:{e}"),
        };
        let out = session.eval_fn("eval_kayo_source", vec![Val::str(src)], eval_limits);
        let got: String = match out {
            EvalOutcome::Finished(Val::Ok(b)) => match *b {
                Val::Str(s) => format!("ok:{s}"),
                other => format!("ok-raw:{other:?}"),
            },
            EvalOutcome::Finished(Val::Err(b)) => match *b {
                Val::Str(s) if s.starts_with("incomplete:") => s.to_string(),
                Val::Str(s) => format!("refused:{s}"),
                other => format!("err-raw:{other:?}"),
            },
            EvalOutcome::Refused(c) => format!("host-refused:{c}"),
            EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
            EvalOutcome::SoundnessFault { reason } => panic!("{name}: soundness fault: {reason}"),
            other @ EvalOutcome::Finished(_) => format!("host-other:{other:?}"),
        };
        if got == expected {
            matched += 1;
        } else {
            mismatches.push(format!("{name}:\n    expected: {expected}\n    got:      {got}"));
        }
    }
    eprintln!("Self-hosted evaluator matched {matched}/{} corpus files", files.len());
    for m in &mismatches {
        eprintln!("  MISMATCH {m}");
    }
    assert!(mismatches.is_empty(), "{} evaluator mismatches", mismatches.len());
}

#[expect(clippy::too_many_lines, reason = "compiles self-hosted lib.rs and runs native bootstrap driver over all corpus files")]
fn run_native_bootstrap_driver(lib_rs_contents: &str, corpus_dir: &std::path::Path) -> BTreeMap<String, String> {
    let tmp_dir = std::env::temp_dir().join(format!(
        "kayo-self-hosted-native-bootstrap-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("mkdir bootstrap tmp");
    let lib_path = tmp_dir.join("lib.rs");
    let rlib_path = tmp_dir.join("libkayo_spec.rlib");
    let driver_rs = tmp_dir.join("driver.rs");
    let driver_bin = tmp_dir.join("driver");
    fs::write(&lib_path, lib_rs_contents).expect("write lib.rs");

    let rustc_lib = kayo_dsl::lang::compare::native_rustc(&tmp_dir)
        .expect("runtime")
        .args([
            "--edition",
            "2021",
            "-O",
            "--crate-type",
            "lib",
            "--crate-name",
            "kayo_spec",
        ])
        .arg(&lib_path)
        .arg("-o")
        .arg(&rlib_path)
        .timeout(std::time::Duration::from_secs(900))
        .run()
        .expect("run rustc on self-hosted lib.rs");
    assert!(
        rustc_lib.success(),
        "rustc failed on self-hosted NativeBackend lib.rs:\n{}",
        rustc_lib.stderr_lossy()
    );

    let driver_src = r#"
extern crate kayo_spec;
use std::fs;
use std::path::PathBuf;

fn main() {
    let dir = std::env::args().nth(1).expect("corpus dir");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("kayo"))
        .collect();
    files.sort();
    for p in &files {
        let src = fs::read_to_string(p).unwrap();
        let name = p.file_name().unwrap().to_str().unwrap();
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| kayo_spec::eval_kayo_source(src))) {
            Ok(Ok(v)) => println!("{name}\tok:{v}"),
            Ok(Err(e)) if e.starts_with("incomplete:") => println!("{name}\t{e}"),
            Ok(Err(e)) => println!("{name}\trefused:{e}"),
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("");
                if let Some(rest) = msg.split("\"__kayo_incomplete:").nth(1) {
                    let reason = rest.split('"').next().unwrap_or("");
                    let limit = match reason {
                        "call-depth-limit" => format!(":{}", kayo_spec::__KayoHooks::default().__depth_limit()),
                        "fuel-exhausted" => format!(":{}", kayo_spec::__KayoHooks::default().__machine_steps()),
                        _ => String::new(),
                    };
                    println!("{name}\tincomplete:{reason}{limit}");
                } else {
                    std::panic::resume_unwind(payload);
                }
            }
        }
    }
}
"#;
    fs::write(&driver_rs, driver_src).expect("write driver.rs");
    let rustc_drv = kayo_dsl::lang::compare::native_rustc(&tmp_dir)
        .expect("runtime")
        .args(["--edition", "2021", "-O"])
        .arg(&driver_rs)
        .arg("--extern")
        .arg(format!("kayo_spec={}", rlib_path.display()))
        .arg("-o")
        .arg(&driver_bin)
        .run()
        .expect("run rustc on bootstrap driver");
    assert!(
        rustc_drv.success(),
        "rustc failed on bootstrap driver:\n{}",
        rustc_drv.stderr_lossy()
    );

    let run = kayo_process::ProcessSpec::new(&driver_bin)
        .arg(corpus_dir)
        .run()
        .expect("execute native self-hosted driver");
    let _ = fs::remove_dir_all(&tmp_dir);
    assert!(
        run.status.success(),
        "native bootstrap driver failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut got_map = BTreeMap::new();
    for line in stdout.lines() {
        if let Some((k, v)) = line.split_once('\t') {
            got_map.insert(k.to_owned(), v.to_owned());
        }
    }
    got_map
}

#[test]
fn self_hosted_spec_bootstraps_all_four_backends_and_native_matches_core_eval_on_all_corpus_files() {
    use kayo_dsl::lang::backend::lean::LeanBackend;
    use kayo_dsl::lang::backend::native::NativeBackend;
    use kayo_dsl::lang::backend::symbolic::SymbolicBackend;
    use kayo_dsl::lang::backend::tooling::ToolingBackend;
    use kayo_dsl::lang::backend::Backend;
    use kayo_dsl::lang::compare::canonicalize_val_for;
    use kayo_dsl::lang::core_eval::eval_program;
    use kayo_dsl::lang::parser::parse_program;
    use kayo_dsl::lang::LangError;

    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj =
        load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");

    // 1. SymbolicLayer: emits valid KORE passing `parse_definition` + `validate_definition`.
    let sym = SymbolicBackend
        .emit(&core)
        .expect("SymbolicBackend emits valid KORE for self-hosted spec");
    let kore = sym
        .files
        .iter()
        .find(|f| f.path == "definition.kore")
        .expect("definition.kore");
    assert!(kore.contents.len() > 1_000_000, "expected >1MB self-hosted KORE");

    // 2. LeanLayer: emits O(N)-size, zero-sorry/zero-axiom/zero-native_decide Lean 4 with mutual SCCs.
    let lean = LeanBackend
        .emit(&core)
        .expect("LeanBackend emits clean Lean 4 for self-hosted spec");
    let spec_lean = lean
        .files
        .iter()
        .find(|f| f.path == "Spec.lean")
        .expect("Spec.lean");
    assert!(
        spec_lean.contents.len() < 8_000_000,
        "Spec.lean must stay O(N) linear (guard against O(2^N) grammar blowup); got {} bytes",
        spec_lean.contents.len()
    );
    assert!(!spec_lean.contents.contains("sorry"));
    assert!(!spec_lean.contents.contains("\naxiom "));
    assert!(!spec_lean.contents.contains("native_decide"));
    assert!(spec_lean.contents.contains("mutual\ninductive KBlock"));
    assert!(spec_lean.contents.contains("inductive KExpr"));

    // 3. ToolingLayer: emits TextMate + Tree-sitter bundle.
    let tooling = ToolingBackend
        .emit(&core)
        .expect("ToolingBackend emits editor artifacts for self-hosted spec");
    assert!(tooling.files.iter().any(|f| f.path.ends_with("grammar.js")));

    // 4. NativeLayer: compiles `#![no_std]` Rust with `rustc -O` and executes `eval_kayo_source`
    //    across ALL 101 corpus files with 100% character-for-character parity against CoreEval!
    let native = NativeBackend
        .emit(&core)
        .expect("NativeBackend emits Rust for self-hosted spec");
    let lib_rs = native
        .files
        .iter()
        .find(|f| f.path == "src/lib.rs")
        .expect("src/lib.rs");

    let corpus_dir = repo_root().join("semantics/kayo-lang/corpus");
    let got_map = run_native_bootstrap_driver(&lib_rs.contents, &corpus_dir);

    let mut files: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read corpus dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    files.sort();
    assert_eq!(got_map.len(), files.len(), "native driver must output every corpus file");

    let mut mismatches = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("read corpus file");
        let name = path.file_name().expect("filename").to_string_lossy().into_owned();
        let expected: String = match parse_program(&src).and_then(|p| check_and_elaborate(&p)) {
            Ok(c) => match eval_program(&c) {
                EvalOutcome::Finished(v) => format!("ok:{}", canonicalize_val_for(&v, Some(&c))),
                EvalOutcome::Refused(refusal) => format!("refused:{refusal}"),
                EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
                EvalOutcome::SoundnessFault { reason } => panic!("{name}: soundness fault: {reason}"),
            },
            Err(LangError::Refusal { code, .. }) => format!("refused:{code}"),
            Err(LangError::Parse { .. }) => "refused:parse-error".to_owned(),
            Err(e) => format!("err:{e}"),
        };
        let got = got_map.get(&name).cloned().unwrap_or_default();
        if got != expected {
            mismatches.push(format!("{name}:\n    expected: {expected}\n    got:      {got}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "native self-hosted bootstrap mismatches ({}):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies Antimirov regex matcher parity against Rust TokenDfa and direct UTF-8/fail-closed edge cases"
)]
fn antimirov_regex_matcher_matches_rust_token_dfa_on_complex_patterns() {
    use kayo_dsl::lang::compare::canonicalize_val;
    use kayo_dsl::lang::core_eval::eval_program;
    use kayo_dsl::lang::parser::parse_program;

    let sample = r#"
tokens RegexLex {
    #[skip]
    Ws = "[ \t\r\n]+",
    Hex4: U32 = "0x[0-9a-f]{4}",
    Tag: Str = "[a-z]+_[0-9]{2}",
    Choice: Str = "(?:foo|bar)[0-9]+",
    Dec: Str = "[0-9]+\\.[0-9]+",
    OptA: Str = "a*",
}

enum RegexAst {
    H4(U32),
    Tg(Str),
    Ch(Str),
    Dc(Str),
    As(Str),
}

grammar RegexLang: RegexLex <-> RegexAst {
    "h" Hex4(v) <-> RegexAst::H4(v);
    "t" Tag(s) <-> RegexAst::Tg(s);
    "c" Choice(s) <-> RegexAst::Ch(s);
    "d" Dec(s) <-> RegexAst::Dc(s);
    "a" OptA(s) <-> RegexAst::As(s);
}

test antimirov_parity {
    let h_ok = RegexLang_parse(["h", "0x00ff"]);
    let h_short = RegexLang_parse(["h", "0x00"]);
    let h_long = RegexLang_parse(["h", "0x00fff"]);
    let h_upper = RegexLang_parse(["h", "0x00FF"]);
    let t_ok = RegexLang_parse(["t", "ab_42"]);
    let t_short = RegexLang_parse(["t", "ab_4"]);
    let t_bad = RegexLang_parse(["t", "ab"]);
    let c_foo = RegexLang_parse(["c", "foo7"]);
    let c_bar = RegexLang_parse(["c", "bar99"]);
    let c_baz = RegexLang_parse(["c", "baz7"]);
    let d_ok = RegexLang_parse(["d", "12.34"]);
    let d_bad = RegexLang_parse(["d", "12x34"]);
    let a_ok = RegexLang_parse(["a", "aaa"]);
    let a_bad = RegexLang_parse(["a", "ab"]);
    let a_empty = RegexLang_parse(["a", ""]);
    (
        ((h_ok, h_short), (h_long, h_upper)),
        ((t_ok, t_short), (t_bad, (c_foo, c_bar, c_baz))),
        ((d_ok, d_bad), (a_ok, a_bad, a_empty)),
    )
}
"#;

    let rust_core = check_and_elaborate(&parse_program(sample).expect("parse")).expect("check");
    let EvalOutcome::Finished(rust_val) = eval_program(&rust_core) else {
        panic!("Rust oracle must finish");
    };
    let expected = format!("ok:{}", canonicalize_val(&rust_val));

    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj =
        load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");
    let (out, _, _) = eval_fn_with_coverage(
        &core,
        "eval_kayo_source",
        vec![Val::str(sample)],
        &BTreeMap::new(),
    );
    let got = match out {
        EvalOutcome::Finished(Val::Ok(b)) => match *b {
            Val::Str(s) => format!("ok:{s}"),
            other => format!("ok-raw:{other:?}"),
        },
        other => format!("unexpected:{other:?}"),
    };
    assert_eq!(
        got, expected,
        "Antimirov regex matcher must match Rust TokenDfa on every positive & negative regex case"
    );

    // Direct edge-case checks on `re_matches_exact` (UTF-8 scalars, shorthands inside classes,
    // fail-closed invalid quantifiers/escapes/anchors).
    let edge_cases: &[(&str, &str, bool)] = &[
        ("^.$", "é", true),
        ("^..$", "é", false),
        ("é+", "éé", true),
        ("é+", "a", false),
        ("[^a]", "é", true),
        ("[^a]", "a", false),
        (r"[\D]", "a", true),
        (r"[\D]", "5", false),
        (r"[^\D]", "5", true),
        (r"[^\D]", "a", false),
        ("^a$|b", "a", true),
        ("^a$|b", "b", true),
        // Word boundaries (`syntax.kayo`'s own BoolLit & Keyword), UTF-8 `\x80..\xFF`, grouped anchors:
        (r"\b(?:true|false)\b", "true", true),
        (r"\b(?:true|false)\b", "false", true),
        (r"\b(?:true|false)\b", "true1", false),
        (r"a\Bb", "ab", true),
        (r"a\B-", "a-", false),
        (r"\xe9", "é", true),
        (r"[\xe9]", "é", true),
        (r"(?:^foo$)", "foo", true),
        (r"(?:^foo$)", "fooo", false),
        // Round-2 Antimirov anchor, escape, class-range, boundary, and blowup regressions:
        (r"(^a)+", "a", true),
        (r"(^a)+", "aa", false),
        (r"(^a)*", "aa", false),
        (r"(\Aa){2}", "aa", false),
        (r"(a|^b)*", "ab", false),
        (r"\a", "\x07", true),
        (r"\a", "a", false),
        (r"\u{41}", "uuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuuu", false),
        (r"\1", "1", false),
        (r"[\b]", "b", false),
        (r"[^a-\xff]", "é", false),
        (r"a\bé", "aé", false),
        (r"((a{64}){64}){64}", "a", false),
        // Round-3 Antimirov ASCII-punct escapes, class set ops, and compact UTF-8 scalar quantifiers:
        (r"\_", "_", true),
        (r"[a-z\_]+", "a_b", true),
        (r"\ ", " ", true),
        (r"a\ b", "a b", true),
        (r"[[a]]", "a]", false),
        (r"[[a]]", "a", false),
        (r"[a--a]", "a", false),
        (r"[a--a]", "-", false),
        (r"[a&&b]", "a", false),
        (r"[a&&b]", "&", false),
        (r"[a~~a]", "a", false),
        (r"[a~~a]", "~", false),
        (r".{11}", "abcdefghijk", true),
        (r"[^a]{11}", "bcdefghijkl", true),
        (r"\D{11}", "abcdefghijk", true),
        (r"(?:.{6})+", "abcdef", true),
        // Round-4 Antimirov range upper-bound `[`, `&&`, `~~` fail-closed regressions:
        (r"[!-[]", "A", false),
        (r"[A-[]", "A", false),
        (r"[!-&&]", "!", false),
        (r"[!-&&a]", "a", false),
        (r"[a-~~]", "a", false),
        (r"[a-~~b]", "b", false),
        // Round-5 Antimirov `regex-syntax` parity regressions (`\<`/`\>`, unescaped `{`, leading `]`):
        (r"\<foo\>", "<foo>", false),
        (r"[\<]", "<", false),
        (r"[\>]", ">", false),
        (r"{foo}", "{foo}", false),
        (r"a{foo}", "a{foo}", false),
        (r"a{1,2", "a{1,2", false),
        (r"a{}", "a{}", false),
        (r"a\b{start}", "a{start}", false),
        (r"[]-z]", "a", false),
        (r"[]-z]", "-", true),
        (r"[]-z]", "]", true),
        (r"[]-z]", "z", true),
        (r"[^]-z]", "a", true),
        (r"[^]-z]", "-", false),
        (r"[]-0]", "]", true),
        (r"[]-0]", "-", true),
        (r"[]-0]", "0", true),
        // Round-6 Antimirov `\b` global quit-byte, fail-closed `\D`/`\W`/`\S`, leading `[--...]`, `Re::Plus`:
        (r"éa\b", "éa", false),
        (r"é|a\b", "é", false),
        (r"é\b?", "é", false),
        (r"\D", "٠", false),
        (r"[\D]", "٠", false),
        (r"[^\d]", "٠", false),
        (r"[^\D]", "é", false),
        (r"\W", "é", false),
        (r"[\W]", "é", false),
        (r"\S", "\u{00A0}", false),
        (r"[\S]", "\u{00A0}", false),
        (r"\S+", "é", true),
        (r"[\S]+", "é", true),
        (r"\s", "\u{00A0}", true),
        (r"[a-z]{1,100}", "abc", true),
        (r"(?i)ab", "AB", true),
        (r"(?i:ab)c", "ABc", true),
        (r"(?i:ab)c", "ABC", false),
        (r"(?P<n>a)b", "ab", true),
        (r"(?<n>a)b", "ab", true),
        (r"(?<0>a)b", "ab", false),
        (r"(?i)k", "K", true),
        (r"(?i)k", "\u{212A}", false),
        (r"(?i)[^k]", "k", false),
        (r"(?i)[^k]", "K", false),
        (r"(?i)[^k]", "\u{212A}", true),
        (r"«[^»]*»", "«hi»", true),
        (r"«[^»]*»", "«a»b»", false),
        (r"(?i)[^k»]", "»", false),
        (r"(?i)[^k»]", "«", true),
        (r"(?i)[^k»]", "\u{212A}", true),
        (r"a(?i)*", "a", false),
        (r"a{2}{2}", "aaaa", true),
        (r"[--a]", "-", true),
        (r"[--a]", "a", true),
        (r"[--]", "-", true),
        (r"[^--a]", "b", true),
        (r"[^--a]", "-", false),
        // Stacked quantifiers (valid in Rust regex-syntax):
        ("a**", "aa", true),
        ("a+*", "aa", true),
        // Fail-closed malformed / unsupported patterns:
        (r"\0", "\0", false),
        ("a{5,2}", "aaa", false),
        ("a{100}", "a", false),
        (r"\x1", "x1", false),
        (r"\x", "x", false),
        (r"[a-\d]", "a", false),
        ("a^b", "ab", false),
        ("a$b", "ab", false),
    ];
    for &(pat, tok, want) in edge_cases {
        let (out, _, _) = eval_fn_with_coverage(
            &core,
            "re_matches_exact",
            vec![Val::str(pat), Val::str(tok)],
            &BTreeMap::new(),
        );
        assert_eq!(
            out,
            EvalOutcome::Finished(Val::Bool(want)),
            "re_matches_exact({pat:?}, {tok:?}) expected {want}, got {out:?}"
        );
        let rust_match = kayo_lang_eval::lang::grammar_lr::compile_token_dfa(pat)
            .is_ok_and(|dfa| dfa.longest_prefix(tok) == Some(tok.len()));
        assert_eq!(
            rust_match, want,
            "Rust compile_token_dfa({pat:?}) parity mismatch with eval_base.kayo on {tok:?}"
        );
    }

    // Round 17 Lens A P0-3 & P0-4: exact refusal-code parity between Rust `elaborate_spec` and
    // self-hosted `check_kayo` on struct variants, `Option::Some`, and `List::fold`.
    let refusal_cases: &[(&str, &str)] = &[
        ("enum E { S { x: Int } }\nfn f() -> E { E::S(1) }", "type-mismatch"),
        ("enum E { S { x: Int } }\nfn f() -> E { E::S }", "type-mismatch"),
        ("enum E { S { x: Int } }\nfn f() -> E { 1 |> E::S }", "type-mismatch"),
        ("fn f() -> Int { List::fold([1, 2], 0) }", "ctor-arity-mismatch"),
        ("fn f() -> Int { List::fold([1, 2], 0, nope) }", "unresolved-name"),
        ("fn f() -> Int { List::fold([1, 2], 0, 42) }", "type-mismatch"),
        ("fn f() -> Option<Int> { Option::Some(nope, 1) }", "unresolved-name"),
        ("fn f() -> Option<Int> { Option::Some(1, 2) }", "type-mismatch"),
        // Round 18 Lens A P1-1 & P1-2: argument resolution before variant arity/struct checks,
        // unknown variant paths, effect-op bare paths, and QualStruct field checks.
        ("enum E { T(Int) }\nfn f() -> E { E::T(nope, 1) }", "unresolved-name"),
        ("enum E { U }\nfn f() -> E { E::U(nope) }", "unresolved-name"),
        ("enum E { S { x: Int } }\nfn f() -> E { E::S(nope) }", "unresolved-name"),
        ("enum E { T(Int, Int) }\nfn f() -> E { E::T(nope) }", "unresolved-name"),
        ("enum E { U }\nfn f() -> E { nope |> E::U }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { nope |> E::T(1) }", "unresolved-name"),
        ("enum E { S { x: Int } }\nfn f() -> E { nope |> E::S }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { E::T(1, Option::Some(nope)) }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { E::T(1, |x| nope) }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { E::Nope }", "type-mismatch"),
        ("enum E { T(Int) }\nfn f() -> Int { let x = E::Nope; 1 }", "type-mismatch"),
        ("enum E { T(Int) }\nfn f() -> E { E::T { x: 1 } }", "type-mismatch"),
        ("enum E { U }\nfn f() -> E { E::U {} }", "type-mismatch"),
        ("enum E { S { x: Int } }\nfn f() -> E { E::S {} }", "type-mismatch"),
        ("enum E { S { x: Int } }\nfn f() -> E { E::S { x: 1, y: 2 } }", "unknown-struct-field"),
        ("effect Bus { fn read(addr: U8) -> U8; }\nmachine M [Bus] {\n    tapes { x: U8 }\n    rule r { x: _ => Bus::read, }\n}", "ctor-arity-mismatch"),
        // Round 19 Lens A P1-A & P1-B: QualStruct resolves field values before field/variant checks
        // and enforces missing/unknown/duplicate fields on generic enum struct variants.
        ("enum E { S { x: Int } }\nfn f() -> E { E::S { y: nope } }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { E::T { x: nope } }", "unresolved-name"),
        ("enum E { U }\nfn f() -> E { E::Q { x: nope } }", "unresolved-name"),
        ("enum E { S { x: Int, y: Int } }\nfn f() -> E { E::S { y: 1, z: nope } }", "unresolved-name"),
        ("enum O<T> { N, R { x: T } }\nfn f() -> O<Int> { O::R {} }", "type-mismatch"),
        ("enum O<T> { N, R { x: T } }\nfn f() -> O<Int> { O::R { y: 1 } }", "unknown-struct-field"),
        ("enum O<T> { N, R { x: T } }\nfn f() -> O<Int> { O::R { x: 1, x: 2 } }", "type-mismatch"),
        // 3-pass name resolution before type/arity checks, effect-op arity, tuple-variant arg types,
        // and portable token-regex validation in `check.kayo`.
        ("fn f() -> Int { (1 + true) + nope }", "unresolved-name"),
        ("enum E { T(Int) }\nfn f() -> E { E::T(true) }", "type-mismatch"),
        ("effect Bus { fn read(addr: U8) -> U8; }\nmachine M [Bus] {\n    tapes { x: U8 }\n    rule r { x: _ => Bus::read(1, 2), }\n}", "ctor-arity-mismatch"),
        ("enum E { S { x: Int } }\nfn f() -> E { E::S { y: 1 + true } }", "unknown-struct-field"),
        ("tokens Bad { T: Str = \"\\p{L}+\", }", "parse-error"),
        ("tokens Bad { T: Str = \"\", }", "parse-error"),
    ];
    for &(prog, want_code) in refusal_cases {
        let actual_refusal = match kayo_lang_eval::lang::elaborate_spec(prog) {
            Err(kayo_dsl::lang::LangError::Refusal { code, .. }) => code.to_owned(),
            Err(kayo_dsl::lang::LangError::Parse { message, .. }) => {
                assert!(
                    message.contains("regex failed to compile"),
                    "expected token-regex compile error on `{prog}`, got: {message}"
                );
                "parse-error".to_owned()
            }
            other => panic!("Rust elaborate_spec expected refusal on `{prog}`, got {other:?}"),
        };
        assert_eq!(
            actual_refusal, want_code,
            "Rust elaborate_spec unexpected code on `{prog}`"
        );
        let (spec_out, _, _) = eval_fn_with_coverage(
            &core,
            "check_kayo_source",
            vec![Val::str(prog)],
            &BTreeMap::new(),
        );
        assert_eq!(
            spec_out,
            EvalOutcome::Finished(Val::Err(Box::new(Val::str(want_code)))),
            "self-hosted check_kayo_source mismatch on `{prog}`"
        );
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "runs 3-way differential parity across semantics/kayo-regex, Rust compile_token_dfa, and semantics/kayo-lang"
)]
fn standalone_kayo_regex_corpus_matches_rust_dfa_and_kayo_lang_three_way() {
    let regex_toml = repo_root().join("semantics/kayo-regex/kayo.toml");
    let regex_proj =
        load_project_with_overrides(&regex_toml, &BTreeMap::new()).expect("load kayo-regex");
    let regex_core = check_and_elaborate(&regex_proj.program).expect("elaborate kayo-regex");

    let lang_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let lang_proj =
        load_project_with_overrides(&lang_toml, &BTreeMap::new()).expect("load kayo-lang");
    let lang_core = check_and_elaborate(&lang_proj.program).expect("elaborate kayo-lang");

    let corpus_dir = repo_root().join("semantics/kayo-regex/corpus");
    let mut files: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read kayo-regex corpus")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "rxcase"))
        .collect();
    files.sort();
    assert!(
        files.len() >= 33,
        "expected full kayo-regex corpus (>= 33 .rxcase files), found {}",
        files.len()
    );

    let unescape_lit = |raw: &str| -> String {
        let inner = raw
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or(raw);
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('\\') | None => out.push('\\'),
                    Some('"') => out.push('"'),
                    Some(other) => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(c);
            }
        }
        out
    };

    let mut total_checks = 0usize;
    let mut syntax_refusals = 0usize;
    for path in &files {
        let src = fs::read_to_string(path).expect("read rxcase");
        let name = path.file_name().expect("filename").to_string_lossy();
        let (doc_out, _, _) = eval_fn_with_coverage(
            &regex_core,
            "eval_regex_case",
            vec![Val::str(src.clone())],
            &BTreeMap::new(),
        );
        let Some(tree) = kayo_dsl::lang::cst::parse_cst_lr(&regex_core.grammars[0], &src) else {
            assert_eq!(
                doc_out,
                EvalOutcome::Finished(Val::Err(Box::new(Val::str("parse-error")))),
                "{name}: unparseable .rxcase must return Err(\"parse-error\")"
            );
            syntax_refusals += 1;
            continue;
        };
        let Val::Ctor(cv) = tree.ast else {
            panic!("{name}: expected RegexDoc::Doc");
        };
        let doc_args = &cv.args;
        let Some(Val::List(stmts)) = doc_args.first() else {
            panic!("{name}: expected statement list");
        };

        let mut expected_bits = String::new();
        let mut first_err: Option<String> = None;
        for stmt in stmts {
            let Val::Ctor(cv) = stmt else {
                panic!("{name}: expected RegexStmt variant");
            };
            let CtorVal { variant, args, .. } = &**cv;
            if variant == "Valid" {
                let Some(Val::Str(pat_lit)) = args.first() else {
                    panic!("{name}: expected one string literal in RegexStmt::Valid");
                };
                let pat = unescape_lit(pat_lit);
                total_checks += 1;
                let (rx_out, _, _) = eval_fn_with_coverage(
                    &regex_core,
                    "re_is_valid_token_regex",
                    vec![Val::str(pat.clone())],
                    &BTreeMap::new(),
                );
                let rx_ok = match rx_out {
                    EvalOutcome::Finished(Val::Bool(b)) => b,
                    other => panic!("{name}: unexpected kayo-regex valid {other:?}"),
                };
                let rust_ok =
                    kayo_lang_eval::lang::grammar_lr::validate_token_regex_hybrid(&pat).is_ok();
                let (lang_out, _, _) = eval_fn_with_coverage(
                    &lang_core,
                    "re_is_valid_token_regex",
                    vec![Val::str(pat.clone())],
                    &BTreeMap::new(),
                );
                let lang_ok = match lang_out {
                    EvalOutcome::Finished(Val::Bool(b)) => b,
                    other => panic!("{name}: unexpected kayo-lang valid {other:?}"),
                };
                assert_eq!(rx_ok, rust_ok, "{name}: kayo-regex vs Rust valid mismatch on pat={pat:?}");
                assert_eq!(lang_ok, rust_ok, "{name}: kayo-lang vs Rust valid mismatch on pat={pat:?}");
                expected_bits.push(if rust_ok { 'T' } else { 'F' });
                continue;
            }
            let (Some(Val::Str(pat_lit)), Some(Val::Str(tok_lit))) = (args.first(), args.get(1))
            else {
                panic!("{name}: expected two string literals in RegexStmt::{variant}");
            };
            let pat = unescape_lit(pat_lit);
            let tok = unescape_lit(tok_lit);
            total_checks += 1;

            if variant == "Exact" {
                let (rx_out, _, _) = eval_fn_with_coverage(
                    &regex_core,
                    "re_matches_exact",
                    vec![Val::str(pat.clone()), Val::str(tok.clone())],
                    &BTreeMap::new(),
                );
                let rx_hit = match rx_out {
                    EvalOutcome::Finished(Val::Bool(b)) => b,
                    other => panic!("{name}: unexpected kayo-regex exact {other:?}"),
                };
                let rust_hit = match kayo_lang_eval::lang::grammar_lr::validate_token_regex_hybrid(&pat) {
                    Ok(()) => {
                        let spec = kayo_dsl::lang::core_ir::CoreTokenSpec {
                            name: "T".to_owned(),
                            ty: kayo_dsl::lang::ast::TypeExpr::Str,
                            pattern: pat.clone(),
                            scope: "token".to_owned(),
                            is_skip: false,
                        };
                        if tok.is_empty() {
                            match kayo_lang_eval::lang::grammar_lr::compile_token_dfa(&pat) {
                                Ok(dfa) => dfa
                                    .states
                                    .get(dfa.start as usize)
                                    .is_some_and(|s| s.accept),
                                Err(_) => kayo_lang_eval::lang::grammar_lr::token_matches_spec(
                                    &spec, "",
                                ),
                            }
                        } else {
                            kayo_lang_eval::lang::grammar_lr::token_matches_spec(&spec, &tok)
                        }
                    }
                    Err(_) => false,
                };
                let (lang_out, _, _) = eval_fn_with_coverage(
                    &lang_core,
                    "re_matches_exact",
                    vec![Val::str(pat.clone()), Val::str(tok.clone())],
                    &BTreeMap::new(),
                );
                let lang_hit = match lang_out {
                    EvalOutcome::Finished(Val::Bool(b)) => b,
                    other => panic!("{name}: unexpected kayo-lang exact {other:?}"),
                };
                assert_eq!(rx_hit, rust_hit, "{name}: kayo-regex vs Rust exact mismatch on pat={pat:?} tok={tok:?}");
                assert_eq!(lang_hit, rust_hit, "{name}: kayo-lang vs Rust exact mismatch on pat={pat:?} tok={tok:?}");
                expected_bits.push(if rust_hit { 'T' } else { 'F' });
                continue;
            }

            if variant == "Prefix" {
                let (rx_out, _, _) = eval_fn_with_coverage(
                    &regex_core,
                    "re_longest_prefix",
                    vec![Val::str(pat.clone()), Val::str(tok.clone())],
                    &BTreeMap::new(),
                );
                let rx_res: Result<u64, String> = match rx_out {
                    EvalOutcome::Finished(Val::Ok(v)) => match *v {
                        Val::Int(_, n) => Ok(n.try_into().expect("non-negative prefix len")),
                        other => panic!("{name}: unexpected kayo-regex prefix Ok({other:?})"),
                    },
                    EvalOutcome::Finished(Val::Err(e)) => match *e {
                        Val::Str(s) => Err(s.to_string()),
                        other => panic!("{name}: unexpected kayo-regex prefix Err({other:?})"),
                    },
                    other => panic!("{name}: unexpected kayo-regex prefix outcome {other:?}"),
                };
                let rust_res: Result<u64, String> =
                    match kayo_lang_eval::lang::grammar_lr::compile_token_dfa(&pat) {
                        Ok(dfa) => Ok(dfa.longest_prefix(&tok).unwrap_or(0) as u64),
                        Err(_) => Err("invalid-regex".to_owned()),
                    };
                let (lang_compiled, _, _) = eval_fn_with_coverage(
                    &lang_core,
                    "re_compile",
                    vec![Val::str(pat.clone())],
                    &BTreeMap::new(),
                );
                let lang_res: Result<u64, String> = match lang_compiled {
                    EvalOutcome::Finished(Val::None) => Err("invalid-regex".to_owned()),
                    EvalOutcome::Finished(compiled @ Val::Some(_)) => {
                        let (m, _, _) = eval_fn_with_coverage(
                            &lang_core,
                            "re_longest_prefix_at",
                            vec![
                                compiled,
                                Val::str(tok.clone()),
                                Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 0),
                                Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, tok.len() as i128),
                            ],
                            &BTreeMap::new(),
                        );
                        match m {
                            EvalOutcome::Finished(Val::Int(_, n)) => {
                                Ok(n.try_into().expect("non-negative lang prefix len"))
                            }
                            other => panic!("{name}: unexpected kayo-lang prefix {other:?}"),
                        }
                    }
                    other => panic!("{name}: unexpected kayo-lang re_compile {other:?}"),
                };
                assert_eq!(
                    rx_res, rust_res,
                    "{name}: kayo-regex vs Rust longest_prefix mismatch on pat={pat:?} src={tok:?}"
                );
                assert_eq!(
                    lang_res, rust_res,
                    "{name}: kayo-lang vs Rust longest_prefix mismatch on pat={pat:?} src={tok:?}"
                );
                match &rust_res {
                    Ok(n) => {
                        use std::fmt::Write as _;
                        let _ = write!(expected_bits, "{n};");
                    }
                    Err(code) if first_err.is_none() => first_err = Some(code.clone()),
                    Err(_) => {}
                }
                continue;
            }

            // 1. Standalone `semantics/kayo-regex` (`re_parse_and_match`)
            let (rx_out, _, _) = eval_fn_with_coverage(
                &regex_core,
                "re_parse_and_match",
                vec![Val::str(pat.clone()), Val::str(tok.clone())],
                &BTreeMap::new(),
            );
            let rx_res: Result<bool, String> = match rx_out {
                EvalOutcome::Finished(Val::Ok(b)) => match *b {
                    Val::Bool(v) => Ok(v),
                    other => panic!("{name}: unexpected kayo-regex Ok({other:?})"),
                },
                EvalOutcome::Finished(Val::Err(e)) => match *e {
                    Val::Str(s) => Err(s.to_string()),
                    other => panic!("{name}: unexpected kayo-regex Err({other:?})"),
                },
                other => panic!("{name}: unexpected kayo-regex outcome {other:?}"),
            };

            // 2. Rust portable token-regex validator + DFA/hybrid matcher
            let rust_res: Result<bool, String> =
                match kayo_lang_eval::lang::grammar_lr::validate_token_regex_hybrid(&pat) {
                    Ok(()) => {
                        let spec = kayo_dsl::lang::core_ir::CoreTokenSpec {
                            name: "T".to_owned(),
                            ty: kayo_dsl::lang::ast::TypeExpr::Str,
                            pattern: pat.clone(),
                            scope: "token".to_owned(),
                            is_skip: false,
                        };
                        if tok.is_empty() {
                            match kayo_lang_eval::lang::grammar_lr::compile_token_dfa(&pat) {
                                Ok(dfa) => Ok(dfa
                                    .states
                                    .get(dfa.start as usize)
                                    .is_some_and(|s| s.accept)),
                                Err(_) => Ok(kayo_lang_eval::lang::grammar_lr::token_matches_spec(
                                    &spec, "",
                                )),
                            }
                        } else {
                            Ok(kayo_lang_eval::lang::grammar_lr::token_matches_spec(
                                &spec, &tok,
                            ))
                        }
                    }
                    Err(_) => Err("invalid-regex".to_owned()),
                };

            // 3. `semantics/kayo-lang` (`re_is_valid_token_regex` + `re_matches_exact`)
            let (lang_valid, _, _) = eval_fn_with_coverage(
                &lang_core,
                "re_is_valid_token_regex",
                vec![Val::str(pat.clone())],
                &BTreeMap::new(),
            );
            let lang_res: Result<bool, String> = match lang_valid {
                EvalOutcome::Finished(Val::Bool(false)) => Err("invalid-regex".to_owned()),
                EvalOutcome::Finished(Val::Bool(true)) => {
                    let (m, _, _) = eval_fn_with_coverage(
                        &lang_core,
                        "re_matches_exact",
                        vec![Val::str(pat.clone()), Val::str(tok.clone())],
                        &BTreeMap::new(),
                    );
                    match m {
                        EvalOutcome::Finished(Val::Bool(v)) => Ok(v),
                        other => panic!("{name}: unexpected kayo-lang match {other:?}"),
                    }
                }
                other => panic!("{name}: unexpected kayo-lang valid {other:?}"),
            };

            assert_eq!(
                rx_res, rust_res,
                "{name}: kayo-regex vs Rust compile_token_dfa mismatch on pat={pat:?} tok={tok:?}"
            );
            assert_eq!(
                lang_res, rust_res,
                "{name}: kayo-lang vs Rust compile_token_dfa mismatch on pat={pat:?} tok={tok:?}"
            );

            match &rust_res {
                Ok(true) => expected_bits.push('T'),
                Ok(false) => expected_bits.push('F'),
                Err(code) if first_err.is_none() => first_err = Some(code.clone()),
                Err(_) => {}
            }
        }

        let want_doc = match first_err {
            Some(code) => EvalOutcome::Finished(Val::Err(Box::new(Val::str(code)))),
            None => EvalOutcome::Finished(Val::Ok(Box::new(Val::str(expected_bits)))),
        };
        assert_eq!(doc_out, want_doc, "{name}: eval_regex_case aggregate mismatch");
    }
    assert_eq!(
        syntax_refusals, 3,
        "expected exact syntax refusal count (3), got {syntax_refusals}"
    );
    assert!(
        total_checks >= 120,
        "expected broad 3-way coverage, got checks={total_checks}"
    );
}

fn hosted_spec() -> &'static kayo_dsl::lang::core_ir::CoreProgram {
    static SPEC: std::sync::OnceLock<kayo_dsl::lang::core_ir::CoreProgram> =
        std::sync::OnceLock::new();
    SPEC.get_or_init(|| {
        let spec = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
        let project = load_project_with_overrides(&spec, &BTreeMap::new()).expect("load spec");
        check_and_elaborate(&project.program).expect("elaborate spec")
    })
}

/// Refusal code (or `None`) of the self-hosted checker on `arg` through `entry`.
fn spec_refusal(entry: &str, arg: Val) -> Option<String> {
    match eval_fn_with_coverage(hosted_spec(), entry, vec![arg], &BTreeMap::new()).0 {
        EvalOutcome::Finished(Val::Ok(_)) => None,
        EvalOutcome::Finished(Val::Err(code)) => match *code {
            Val::Str(code) => Some(code.to_string()),
            other => panic!("{other:?}"),
        },
        other => panic!("{entry}: {other:?}"),
    }
}

/// Rust and self-hosted refusal codes of a project whose last module `main` is the entry.
fn module_refusals(modules: &[(&str, &str)]) -> (Option<String>, Option<String>) {
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, src) in modules {
        fs::write(dir.path().join(format!("{name}.kayo")), src).expect("write module");
    }
    let rust = kayo_dsl::lang::load_and_elaborate_with_overrides(
        &dir.path().join("main.kayo"),
        &BTreeMap::new(),
    )
    .err()
    .map(|e| e.refusal_code().unwrap_or("non-refusal").to_owned());
    let srcs = modules
        .iter()
        .map(|(n, s)| {
            Val::Tuple(
                Box::new(Val::str((*n).to_owned())),
                Box::new(Val::str((*s).to_owned())),
            )
        })
        .collect::<Vec<_>>();
    (
        rust,
        spec_refusal("check_kayo_modules", Val::List(srcs.into())),
    )
}

/// `(module, source)` pairs and the refusal code that checking them yields, if any.
type ModuleCase<'a> = (&'a [(&'a str, &'a str)], Option<&'a str>);

#[test]
fn self_hosted_spec_isolates_module_namespaces_like_rust() {
    let pa =
        "pub struct Step { n: U8 }\npub fn pa_run(s: Step) -> U8 { s.n }\npub enum Node { A }\n";
    let pb = "pub struct Step { m: U64, k: U8 }\nenum Node { B(U8) }\n\
              pub fn pb_make() -> U8 { let s = new Step { m: 1, k: 2 }; s.k }\n";
    let out_of_range = "pub struct W<const N: Nat> { b: U8 }\npub struct S { w: W<2 - 5> }\n";
    let cases: [ModuleCase<'_>; 8] = [
        (
            &[("lib", out_of_range), ("main", "import lib::{S};\nfn f(s: S) -> U8 { 1 }\n")],
            Some("const-nat-out-of-range"),
        ),
        (
            &[
                ("lib", out_of_range),
                (
                    "main",
                    "import lib::{S};\nfn f(b: Bool) -> U8 { match b { true => 1 } }\n",
                ),
            ],
            Some("non-exhaustive-match"),
        ),
        (
            &[
                (
                    "lib",
                    "fn helper() -> U8 { 1 }\npub fn lib_val() -> U8 { helper() }\n",
                ),
                (
                    "main",
                    "import lib::{lib_val};\nfn helper() -> U8 { 2 }\nfn f() -> U8 { helper() + lib_val() }\n",
                ),
            ],
            None,
        ),
        (
            &[
                ("pa", pa),
                ("pb", pb),
                (
                    "main",
                    "import pa::{Step, pa_run};\nimport pb::{pb_make};\n\
                     fn f() -> U8 { pa_run(new Step { n: 1 }) + pb_make() }\n",
                ),
            ],
            None,
        ),
        (
            &[
                ("pa", pa),
                ("pb", pb),
                ("main", "import pa::{Node};\nfn f(n: Node) -> U8 { 1 }\n"),
            ],
            None,
        ),
        (
            &[
                ("pa", pa),
                ("pb", pb),
                (
                    "main",
                    "import pa::{Step};\nimport pb::{Step};\nfn f() -> U8 { 1 }\n",
                ),
            ],
            Some("duplicate-declaration"),
        ),
        (
            &[
                ("pa", pa),
                (
                    "main",
                    "import pa::{Step};\nstruct Step { z: U8 }\nfn f() -> U8 { 1 }\n",
                ),
            ],
            Some("duplicate-declaration"),
        ),
        (
            &[("main", "fn helper() -> U8 { 1 }\nfn helper() -> U8 { 2 }\n")],
            Some("duplicate-declaration"),
        ),
    ];
    for (modules, expected) in cases {
        let expected = expected.map(str::to_owned);
        assert_eq!(
            module_refusals(modules),
            (expected.clone(), expected),
            "{modules:?}"
        );
    }
}

#[test]
fn self_hosted_spec_resolves_pub_import_reexports_like_rust() {
    let sub = "pub fn foo() -> U8 { 1 }\nfn hidden() -> U8 { 2 }\npub struct S { n: U8 }\n";
    let other = "pub fn foo() -> U8 { 9 }\npub fn other_val() -> U8 { foo() }\n";
    let facade = "pub import sub::{foo, S};\npub fn twice() -> U8 { foo() + foo() }\n";
    let use_s = "fn f() -> U8 { let s = new S { n: 1 }; s.n + foo() + twice() }\n";
    let cases: [ModuleCase<'_>; 7] = [
        (
            &[
                ("sub", sub),
                ("facade", facade),
                ("main", &format!("import facade::{{foo, S, twice}};\n{use_s}")),
            ],
            None,
        ),
        (
            &[
                ("sub", sub),
                ("other", other),
                ("facade", facade),
                ("outer", "pub import facade::{foo, S};\n"),
                (
                    "main",
                    "import outer::{foo, S};\nimport other::{other_val};\n\
                     fn f() -> U8 { let s = new S { n: other_val() }; s.n + foo() }\n",
                ),
            ],
            None,
        ),
        (
            &[
                ("sub", sub),
                ("facade", "pub import sub::{hidden};\n"),
                ("main", "import facade::{hidden};\n"),
            ],
            Some("private-import"),
        ),
        (
            &[
                ("sub", sub),
                ("facade", "import sub::{foo};\npub fn g() -> U8 { foo() }\n"),
                ("main", "import facade::{foo};\n"),
            ],
            Some("private-import"),
        ),
        (
            &[
                ("sub", sub),
                ("facade", facade),
                ("main", "import facade::{foo};\nfn foo() -> U8 { 3 }\n"),
            ],
            Some("duplicate-declaration"),
        ),
        (
            &[
                ("sub", sub),
                ("other", other),
                ("facade", facade),
                ("main", "import facade::{foo};\nimport other::{foo};\n"),
            ],
            Some("duplicate-declaration"),
        ),
        (
            &[
                ("sub", sub),
                ("facade", facade),
                ("main", "import facade::{S};\nfn f(s: S) -> Bool { s.n }\n"),
            ],
            Some("type-mismatch"),
        ),
    ];
    for (modules, expected) in cases {
        let expected = expected.map(str::to_owned);
        assert_eq!(
            module_refusals(modules),
            (expected.clone(), expected),
            "{modules:?}"
        );
    }
}

#[test]
fn self_hosted_spec_keys_imported_types_by_declaring_module_like_rust() {
    let m = "pub struct Box { v: U8 }\npub fn mk() -> Box { new Box { v: 1 } }\n";
    let cases: [(&str, Option<&str>); 4] = [
        (
            "import m::{mk};\nstruct Box { w: Bool }\nfn g() -> Box { mk() }\n",
            Some("type-mismatch"),
        ),
        (
            "import m::{mk};\nstruct Box { w: Bool }\nfn g() -> U8 { mk().v }\n",
            None,
        ),
        ("import m::{mk};\nfn g() -> U8 { mk().v }\n", None),
        ("import m::{Box, mk};\nfn g() -> Box { mk() }\n", None),
    ];
    for (main, expected) in cases {
        let modules: &[(&str, &str)] = &[("m", m), ("main", main)];
        let expected = expected.map(str::to_owned);
        assert_eq!(
            module_refusals(modules),
            (expected.clone(), expected),
            "{main}"
        );
    }
}

#[test]
fn self_hosted_spec_refuses_private_types_and_data_recursion_like_rust() {
    for (src, expected) in [
        (
            "enum Hidden { A }\npub mapping wrap : U8 <-> Hidden { 0 <-> Hidden::A }\n",
            Some("private-in-public"),
        ),
        (
            "enum Hidden { Num(Int) }\npub grammar G : Str <-> Hidden {\n    token Num : Int = \"[0-9]+\";\n    Hidden { Num(n) <-> Hidden::Num(n); }\n}\n",
            Some("private-in-public"),
        ),
        (
            "struct Secret { key: U64 }\ntapes Hid { s: Secret }\npub machine M { tapes { ..Hid } rule step() { s: x => x } }\n",
            Some("private-in-public"),
        ),
        (
            "pub struct Secret { key: U64 }\ntapes Hid { s: Secret }\npub machine M { tapes { ..Hid } rule step() { s: x => x } }\n",
            None,
        ),
        (
            "enum S<T> { Nil, Cons(T, S<List<T>>) }\n",
            Some("polymorphic-recursion"),
        ),
        ("enum L<T> { Nil, Cons(T, L<T>) }\n", None),
    ] {
        let rust = kayo_dsl::lang::elaborate_spec(src)
            .err()
            .map(|e| e.refusal_code().unwrap_or("non-refusal").to_owned());
        let spec = spec_refusal("check_kayo_source", Val::str(src));
        let expected = expected.map(str::to_owned);
        assert_eq!((rust, spec), (expected.clone(), expected), "{src}");
    }
}

#[test]
fn generic_argument_parse_error_matches_rust_and_self_hosted_checker() {
    use kayo_dsl::lang::parser::parse_program;
    use kayo_dsl::lang::LangError;

    let spec_toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj =
        load_project_with_overrides(&spec_toml, &BTreeMap::new()).expect("load spec/kayo.toml");
    let core = check_and_elaborate(&proj.program).expect("elaborate self-hosted spec");

    for src in [
        "fn f(x: Option<Int, Int>) -> Int { 0 }",
        "enum E { A(Map<Int>) }",
        "machine M { tapes { xs: List<Int, Int>, } }",
        "fn f(x: Set<Int, Int>) -> Int { 0 }",
        "fn f() -> Int { let x: Result<Int> = Result::Ok(1); 0 }",
        "fn f(x: List) -> Int { 0 }",
        // Multi-item priority: parse-error must beat earlier typecheck errors (Round 5 P0-5).
        "fn g() -> Int { true }\nfn f(x: Option<Int, Int>) -> Int { 0 }",
        "struct S { a: Int }\nfn g() -> S { new S { a: true } }\nstruct T { b: Map<Int> }",
        "const A: Int = 2;\nstruct W<const N: Nat> { b: U8 }\nstruct S { w: W<A * A> }",
        "struct W<const N: Nat> { b: U8 }\nstruct S<const A: Nat, const B: Nat> { w: W<A * B> }",
        // Parameterized NT call cannot carry repeat suffix (Round 5 P0-4).
        "enum E { N(Int), L(List<E>) }\ntokens Lex { Num: Int = \"[0-9]+\", }\ngrammar G: Lex <-> E { E { xs:R(2)* <-> E::L(xs); } R(p: Int) -> E { n:Num <-> E::N(n); } }",
        // Nested NT block inside NT block is a parse-error in both parsers (Round 5 P1-2).
        "enum E { N(Int), W(E) }\ntokens Lex { Num: Int = \"[0-9]+\", }\ngrammar G: Lex <-> E { E { x:S <-> E::W(x); S -> E { n:Num <-> E::N(n); } } }",
    ] {
        let rust_code = match parse_program(src).and_then(|p| check_and_elaborate(&p)) {
            Err(LangError::Parse { .. }) => "parse-error".to_owned(),
            Err(LangError::Refusal { code, .. }) => code.to_owned(),
            other => panic!("expected Rust parse-error on `{src}`, got {other:?}"),
        };
        assert_eq!(rust_code, "parse-error", "Rust code for `{src}`");
        let (out, _, _) = eval_fn_with_coverage(
            &core,
            "check_kayo_source",
            vec![Val::str(src)],
            &BTreeMap::new(),
        );
        assert_eq!(
            out,
            EvalOutcome::Finished(Val::Err(Box::new(Val::str("parse-error")))),
            "check_kayo_source must agree with Rust parse-error on `{src}`"
        );
    }
}

#[test]
fn ddg_depth_limit_memo_never_reuses_shallow_entry_past_256() {
    use kayo_dsl::lang::parser::parse_program;

    // 1. Depth limit 253 succeeds (`Finished(true)`), whereas 254 exceeds depth 256 and yields
    //    `Incomplete` (NEVER a truncated `Finished(false)` and never stale shallow memo reuse).
    for (limit, expect_incomplete) in [(254, true), (253, false)] {
        let src = format!(
            "enum E {{ A, W(E) }}\n\
             tokens Lex {{ #[skip] Ws = \"[ \\t\\r\\n]+\", }}\n\
             grammar G: Lex <-> E {{\n\
               E {{ x:D(0) <-> x; }}\n\
               D(n: Int) -> E {{\n\
                 x:X <-> x where {{ requires n == {limit}; }};\n\
                 y:D(n + 1) <-> E::W(y) where {{ requires n < {limit}; }};\n\
               }}\n\
               X -> E {{ y:Y <-> y; }}\n\
               Y -> E {{ \"a\" <-> E::A; }}\n\
             }}\n\
             fn run() -> Bool {{ G_parse_str(\"a\") is Option::Some(_) }}"
        );
        let prog = parse_program(&src).expect("parse");
        let core = check_and_elaborate(&prog).expect("elaborate");
        let (out, _, _) = eval_fn_with_coverage(&core, "run", vec![], &BTreeMap::new());
        if expect_incomplete {
            assert!(
                matches!(&out, EvalOutcome::Incomplete { reason } if reason.starts_with("ddg-depth-limit:")),
                "depth limit {limit} must yield Incomplete, got {out:?}"
            );
        } else {
            assert_eq!(
                out,
                EvalOutcome::Finished(Val::Bool(true)),
                "depth limit {limit} must succeed cleanly"
            );
        }
    }

    // 2. Iterative left-recursion does not consume nesting depth: 300-operand left-associative
    //    guarded chain parses cleanly (`Finished(true)`), matching Tier A.
    let lr300_src = "enum E { N(Int), Sub(E, Int) }\n\
        tokens Lex { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\n\
        grammar G: Lex <-> E { E { n:Num <-> E::N(n); a \"-\" n:Num <-> E::Sub(a, n) where { requires true; }; } }\n\
        fn run(s: Str) -> Bool { G_parse_str(s) is Option::Some(_) }";
    let lr300_core = check_and_elaborate(&parse_program(lr300_src).expect("parse")).expect("elab");
    let chain300 = format!("1{}", " - 1".repeat(299));
    let (lr_out, _, _) =
        eval_fn_with_coverage(&lr300_core, "run", vec![Val::str(chain300)], &BTreeMap::new());
    assert_eq!(lr_out, EvalOutcome::Finished(Val::Bool(true)));

    // 3. Ambiguous binary left-rec (`a "-" b`): 140 operands finishes fast (`Finished(true)`),
    //    and 300 operands aborts cleanly with `Incomplete` instead of blowing up exponentially.
    let ambig_src = "enum E { N(Int), Sub(E, E) }\n\
        tokens Lex { #[skip] Ws = \"[ \\t\\r\\n]+\", Num: Int = \"[0-9]+\", }\n\
        grammar G: Lex <-> E { E { n:Num <-> E::N(n); a \"-\" b <-> E::Sub(a, b) where { requires true; }; } }\n\
        fn run(s: Str) -> Bool { G_parse_str(s) is Option::Some(_) }";
    let ambig_core = check_and_elaborate(&parse_program(ambig_src).expect("parse")).expect("elab");
    let chain140 = format!("1{}", " - 1".repeat(139));
    let (a140, _, _) =
        eval_fn_with_coverage(&ambig_core, "run", vec![Val::str(chain140)], &BTreeMap::new());
    assert_eq!(a140, EvalOutcome::Finished(Val::Bool(true)));
    let chain300 = format!("1{}", " - 1".repeat(299));
    let (a300, _, _) =
        eval_fn_with_coverage(&ambig_core, "run", vec![Val::str(chain300)], &BTreeMap::new());
    assert!(
        matches!(
            &a300,
            EvalOutcome::Finished(Val::Bool(true)) | EvalOutcome::Incomplete { .. }
        ),
        "300-operand ambiguous right-recursive chain must finish fast (valid parse or Incomplete, never hang or truncated false), got {a300:?}"
    );
    assert_ne!(
        a300,
        EvalOutcome::Finished(Val::Bool(false)),
        "must NEVER silently truncate to Finished(false)"
    );
}

#[test]
fn self_hosted_corrupted_elaboration_full_suite() {
    let outcome = |entry| eval_fn_with_coverage(hosted_spec(), entry, vec![], &BTreeMap::new()).0;
    let EvalOutcome::Finished(Val::List(misjudged)) = outcome("corrupted_elaboration_full") else {
        panic!("corrupted_elaboration_full: {:?}", outcome("corrupted_elaboration_full"));
    };
    assert!(misjudged.is_empty(), "misjudged cases: {misjudged:?}");
    assert_eq!(
        outcome("corrupted_entries_full"),
        EvalOutcome::Finished(Val::Ok(Box::new(Val::List(Vec::new().into()))))
    );
}

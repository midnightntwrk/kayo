#![forbid(unsafe_code)]
//! End-to-end differential tests comparing [`KayoKFrontend`] against [`RustKFrontend`] on real
//! `.k` definitions, `semantics/kore/cases/`, and `kayo-benchmarks/kernels/k-ref/`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_check::{
    KCompileRequest, KFrontend, KPatchOutcome, KRulePatch, KSource, KSourceSet, KayoKFrontend,
    RustKFrontend, SYNTAX_FALLBACK_UNAVAILABLE,
};
use kayo_kore::{Definition, Pattern, Sentence, Sort};
use kayo_telemetry::NullTelemetrySink;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn k_ref_benchmark_dir() -> Option<PathBuf> {
    if let Ok(env_dir) = std::env::var("KAYO_BENCHMARKS_DIR") {
        let p = PathBuf::from(&env_dir);
        let nested = p.join("kernels/k-ref");
        if nested.is_dir() {
            return Some(nested);
        }
        if p.is_dir() {
            return Some(p);
        }
    }
    let candidates = [
        repo_root().join("kayo-benchmarks/kernels/k-ref"),
        repo_root().join("../kayo-benchmarks/kernels/k-ref"),
        PathBuf::from(
            "/home/sebastiengllmt/git/workspaces/matching-logic/kayo-benchmarks/kernels/k-ref",
        ),
    ];
    candidates.into_iter().find(|p| p.is_dir())
}

#[derive(Debug, PartialEq, Eq)]
struct SymbolSignature {
    hooked: bool,
    arg_sorts: Vec<String>,
    result_sort: String,
}

fn render_sort(sort: &Sort) -> String {
    match sort {
        Sort::Variable(name) => name.as_str().to_owned(),
        Sort::Actual { name, args } => {
            let rendered: Vec<String> = args.iter().map(render_sort).collect();
            format!("{}{{{}}}", name.as_str(), rendered.join(","))
        }
    }
}

fn extract_symbols(def: &Definition) -> BTreeMap<String, SymbolSignature> {
    let mut out = BTreeMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            let (name, arg_sorts, result_sort, hooked) = match sentence {
                Sentence::SymbolDecl {
                    symbol,
                    arg_sorts,
                    result_sort,
                    ..
                } => (symbol.as_str(), arg_sorts, result_sort, false),
                Sentence::HookedSymbolDecl {
                    symbol,
                    arg_sorts,
                    result_sort,
                    ..
                } => (symbol.as_str(), arg_sorts, result_sort, true),
                _ => continue,
            };
            out.entry(name.to_owned()).or_insert(SymbolSignature {
                hooked,
                arg_sorts: arg_sorts.iter().map(render_sort).collect(),
                result_sort: render_sort(result_sort),
            });
        }
    }
    out
}

fn extract_rule_labels(def: &Definition) -> Vec<String> {
    let mut labels = Vec::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            if let Some(lbl) = sentence.attributes().string_arg("label") {
                labels.push(lbl.to_owned());
            }
            for attr in sentence.attributes() {
                if let Pattern::Application { symbol, args, .. } = attr
                    && symbol.as_str() == "label"
                    && let [Pattern::StringLiteral(val)] = args.as_ref()
                    && !labels.iter().any(|existing| existing == val)
                {
                    labels.push(val.clone());
                }
            }
        }
    }
    labels.sort();
    labels.dedup();
    labels
}

#[test]
fn kayo_k_frontend_matches_rust_frontend_on_inline_definition() {
    let src = r#"
module DEMO-SYNTAX
  syntax Val ::= "a" | "b"
endmodule

module DEMO
  imports DEMO-SYNTAX
  configuration <k> $PGM:Val </k>
  rule [step-ab]: a => b
endmodule
"#;

    let req = KCompileRequest {
        sources: KSourceSet::Memory(vec![KSource::new("demo.k", src)]),
        main_file: PathBuf::from("demo.k"),
        main_module: "DEMO".to_owned(),
        syntax_module: Some("DEMO-SYNTAX".to_owned()),
        include_dirs: Vec::new(),
        emit_standard_kore: true,
    };

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let rust_ws = rust_fe
        .compile(&req, &NullTelemetrySink)
        .expect("RustKFrontend compiles inline demo");
    let kayo_ws = kayo_fe
        .compile(&req, &NullTelemetrySink)
        .expect("KayoKFrontend compiles inline demo");

    assert_eq!(
        extract_rule_labels(rust_ws.definition()),
        extract_rule_labels(kayo_ws.definition())
    );
    assert!(rust_ws.sentence_index_for_label("step-ab").is_some());
    assert!(kayo_ws.sentence_index_for_label("step-ab").is_some());

    let rust_bubbles = rust_fe
        .rule_bubbles(&KSource::new("demo.k", src))
        .expect("RustKFrontend scans bubbles");
    let kayo_bubbles = kayo_fe
        .rule_bubbles(&KSource::new("demo.k", src))
        .expect("KayoKFrontend scans bubbles");
    assert_eq!(rust_bubbles.len(), kayo_bubbles.len());
    for (r, k) in rust_bubbles.iter().zip(&kayo_bubbles) {
        assert_eq!(r.ordinal, k.ordinal);
        assert_eq!(r.module, k.module);
        assert_eq!(r.kind, k.kind);
        assert_eq!(r.label, k.label);
    }

    let patch_outcome = kayo_fe
        .patch_rules(
            &*kayo_ws,
            &[KRulePatch {
                sentence_index: kayo_ws
                    .sentence_index_for_label("step-ab")
                    .expect("step-ab indexed"),
                replacement_source: "rule [step-ab]: b => a".to_owned(),
            }],
        )
        .expect("patch_rules returns sound fallback");
    assert!(matches!(patch_outcome, KPatchOutcome::FallbackRequired { .. }));

    let Err(err) = kayo_fe.syntax_parser(&*kayo_ws, "NO-SUCH-MODULE") else {
        panic!("missing syntax module must report SYNTAX_FALLBACK_UNAVAILABLE");
    };
    assert_eq!(err.code, SYNTAX_FALLBACK_UNAVAILABLE);
}

#[test]
fn kayo_k_frontend_compiles_kore_case_definitions() {
    let cases_dir = repo_root().join("semantics/kore/cases");
    let mut dirs: Vec<PathBuf> = fs::read_dir(&cases_dir)
        .unwrap_or_else(|err| panic!("read {}: {err}", cases_dir.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.join("def.k").is_file())
        .collect();
    dirs.sort();
    assert_eq!(
        dirs.len(),
        71,
        "expected all 71 semantics/kore/cases/*/def.k"
    );

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let mut kayo_compiled = 0_usize;
    let mut rust_compiled = 0_usize;
    let mut compared_symbols = 0_usize;
    let mut failures: Vec<String> = Vec::new();

    for dir in dirs {
        let case_name = dir
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("?")
            .to_owned();
        let def_path = dir.join("def.k");
        let text = fs::read_to_string(&def_path).expect("read def.k");
        let Some(main_module) = text
            .lines()
            .filter_map(|line| line.trim().strip_prefix("module "))
            .filter_map(|rest| rest.split_whitespace().next())
            .next_back()
            .map(str::to_owned)
        else {
            failures.push(format!("{case_name}: no module declaration found"));
            continue;
        };
        let req = KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: def_path,
            main_module,
            syntax_module: None,
            include_dirs: vec![dir],
            emit_standard_kore: false,
        };
        let kayo_ws = match kayo_fe.compile(&req, &NullTelemetrySink) {
            Ok(ws) => ws,
            Err(err) => {
                failures.push(format!("{case_name}: KayoKFrontend compile failed: {err}"));
                continue;
            }
        };
        let kayo_syms = extract_symbols(kayo_ws.definition());
        if kayo_syms.is_empty() {
            failures.push(format!(
                "{case_name}: KayoKFrontend emitted empty symbol table"
            ));
            continue;
        }
        kayo_compiled += 1;

        if let Ok(rust_ws) = rust_fe.compile(&req, &NullTelemetrySink) {
            rust_compiled += 1;
            let rust_syms = extract_symbols(rust_ws.definition());
            for (name, sig) in &kayo_syms {
                if let Some(expected) = rust_syms.get(name) {
                    if sig != expected {
                        failures.push(format!(
                            "{case_name}: symbol `{name}` mismatch\n  kayo: {sig:?}\n  rust: {expected:?}"
                        ));
                    } else {
                        compared_symbols += 1;
                    }
                }
            }
        }
    }

    eprintln!(
        "kore/cases summary: kayo_compiled={kayo_compiled}/71, rust_compiled={rust_compiled}/71, compared_symbols={compared_symbols}, failures={}",
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "KayoKFrontend kore/cases failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert_eq!(kayo_compiled, 71);
}

#[test]
fn kayo_k_frontend_compiles_k_ref_benchmark_kernels() {
    let bench_dir = k_ref_benchmark_dir()
        .expect("kayo-benchmarks/kernels/k-ref directory must be discoverable");

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let benchmarks: [(&str, &str, bool); 6] = [
        ("imp/imp.k", "IMP", false),
        ("fn.k", "FN", true),
        ("map-build.k", "MAP-BUILD", true),
        ("owise-functions.k", "OWISE-FUNCTIONS", true),
        ("shared-branch.k", "SHARED-BRANCH", false),
        ("append/test.k", "TEST", true),
    ];

    let mut kayo_passed = 0_usize;
    let mut rust_passed = 0_usize;
    let mut failures: Vec<String> = Vec::new();

    for (rel_path, main_module, expect_rust_ok) in benchmarks {
        let path = bench_dir.join(rel_path);
        assert!(path.is_file(), "missing benchmark file {}", path.display());
        let parent_dir = path.parent().unwrap_or(&bench_dir).to_path_buf();
        let req = KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: path.clone(),
            main_module: main_module.to_owned(),
            syntax_module: None,
            include_dirs: vec![parent_dir, bench_dir.clone()],
            emit_standard_kore: false,
        };
        let rust_res = rust_fe.compile(&req, &NullTelemetrySink);
        if rust_res.is_ok() {
            rust_passed += 1;
        }
        if expect_rust_ok {
            assert!(
                rust_res.is_ok(),
                "expected RustKFrontend to compile {rel_path}: {:?}",
                rust_res.err()
            );
        }
        match kayo_fe.compile(&req, &NullTelemetrySink) {
            Ok(kayo_ws) => {
                if kayo_ws.definition().modules.is_empty() {
                    failures.push(format!("{rel_path}: empty definition"));
                    continue;
                }
                if let Ok(rust_ws) = rust_res {
                    let rust_syms = extract_symbols(rust_ws.definition());
                    let kayo_syms = extract_symbols(kayo_ws.definition());
                    for (name, sig) in &kayo_syms {
                        if let Some(expected) = rust_syms.get(name)
                            && sig != expected
                        {
                            failures.push(format!(
                                "{rel_path}: symbol `{name}` mismatch\n  kayo: {sig:?}\n  rust: {expected:?}"
                            ));
                        }
                    }
                }
                kayo_passed += 1;
            }
            Err(err) => {
                failures.push(format!("{rel_path}: KayoKFrontend compile failed: {err}"));
            }
        }
    }

    eprintln!(
        "k-ref benchmarks summary: kayo_passed={kayo_passed}/6, rust_passed={rust_passed}/6, failures={}",
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "KayoKFrontend k-ref failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert_eq!(kayo_passed, 6);
}

#[test]
fn kayo_k_frontend_syntax_parser_and_parse_to_kast_matches_rust_frontend() {
    let src = r#"
module CALC-KAST-SYNTAX
  syntax Num ::= r"[0-9]+" [token]
  syntax KorePattern ::= Num
                       | "(" KorePattern ")" [bracket]
                       | KorePattern "*" KorePattern [left, klabel(mul)]
                       > KorePattern "+" KorePattern [left, klabel(add)]
  syntax KoreDefinition ::= "def" KorePattern [klabel(mkDef)]
endmodule

module CALC-KAST
  imports CALC-KAST-SYNTAX
  configuration <k> $PGM:KorePattern </k>
endmodule
"#;

    let req = KCompileRequest {
        sources: KSourceSet::Memory(vec![KSource::new("calc_kast.k", src)]),
        main_file: PathBuf::from("calc_kast.k"),
        main_module: "CALC-KAST".to_owned(),
        syntax_module: Some("CALC-KAST-SYNTAX".to_owned()),
        include_dirs: Vec::new(),
        emit_standard_kore: false,
    };

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let rust_ws = rust_fe
        .compile(&req, &NullTelemetrySink)
        .expect("RustKFrontend compiles calc_kast");
    let kayo_ws = kayo_fe
        .compile(&req, &NullTelemetrySink)
        .expect("KayoKFrontend compiles calc_kast");

    let rust_parser = rust_fe
        .syntax_parser(&*rust_ws, "CALC-KAST-SYNTAX")
        .expect("RustKFrontend builds syntax_parser");
    let kayo_parser_1 = kayo_fe
        .syntax_parser(&*kayo_ws, "CALC-KAST-SYNTAX")
        .expect("KayoKFrontend builds syntax_parser");
    let kayo_parser_2 = kayo_fe
        .syntax_parser(&*kayo_ws, "CALC-KAST-SYNTAX")
        .expect("KayoKFrontend builds second syntax_parser");

    assert_eq!(
        kayo_parser_1.grammar_digest(),
        kayo_parser_2.grammar_digest(),
        "grammar_digest must be deterministic"
    );

    for (input, is_def) in [
        ("1 + 2 * 3", false),
        ("(1 + 2) * 3", false),
        ("42", false),
        ("def 1 + 2 * 3", true),
    ] {
        let rust_kast = rust_parser
            .parse_to_kast(input, is_def)
            .unwrap_or_else(|err| panic!("RustKFrontend parse_to_kast `{input}` failed: {err}"));
        let kayo_kast = kayo_parser_1
            .parse_to_kast(input, is_def)
            .unwrap_or_else(|err| panic!("KayoKFrontend parse_to_kast `{input}` failed: {err}"));
        assert_eq!(
            kayo_kast, rust_kast,
            "KAST mismatch on `{input}` (is_definition={is_def})"
        );
    }

    assert!(
        kayo_parser_1.parse_to_kast("1 + * 2", false).is_err(),
        "invalid input must fail closed"
    );
}

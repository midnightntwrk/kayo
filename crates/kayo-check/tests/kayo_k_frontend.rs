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
    let candidates = [
        repo_root().join("kayo-benchmarks/kernels/k-ref"),
        repo_root().join("../kayo-benchmarks/kernels/k-ref"),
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
    assert!(!dirs.is_empty(), "expected semantics/kore/cases/*/def.k");

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let mut compared = 0_usize;
    for dir in dirs.into_iter().take(5) {
        let def_path = dir.join("def.k");
        let text = fs::read_to_string(&def_path).expect("read def.k");
        let Some(main_module) = text
            .lines()
            .filter_map(|line| line.trim().strip_prefix("module "))
            .filter_map(|rest| rest.split_whitespace().next())
            .next_back()
            .map(str::to_owned)
        else {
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
        let Ok(rust_ws) = rust_fe.compile(&req, &NullTelemetrySink) else {
            continue;
        };
        let kayo_ws = kayo_fe
            .compile(&req, &NullTelemetrySink)
            .expect("KayoKFrontend compiles case definition");

        let rust_syms = extract_symbols(rust_ws.definition());
        let kayo_syms = extract_symbols(kayo_ws.definition());
        assert!(
            !kayo_syms.is_empty(),
            "KayoKFrontend emitted empty symbol table"
        );
        for (name, sig) in &kayo_syms {
            if let Some(expected) = rust_syms.get(name) {
                assert_eq!(sig, expected, "symbol `{name}` signature mismatch");
            }
        }
        compared += 1;
    }
    assert!(compared >= 1, "expected at least one kore case compared");
}

#[test]
fn kayo_k_frontend_compiles_k_ref_benchmark_kernels() {
    let Some(bench_dir) = k_ref_benchmark_dir() else {
        return;
    };

    let rust_fe = RustKFrontend;
    let kayo_fe = KayoKFrontend::interpreted();

    let mut k_files: Vec<PathBuf> = fs::read_dir(&bench_dir)
        .expect("read k-ref dir")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "k"))
        .collect();
    k_files.sort();

    for path in k_files {
        let text = fs::read_to_string(&path).expect("read benchmark .k");
        let Some(main_module) = text
            .lines()
            .filter_map(|line| line.trim().strip_prefix("module "))
            .filter_map(|rest| rest.split_whitespace().next())
            .next_back()
            .map(str::to_owned)
        else {
            continue;
        };
        let req = KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: path.clone(),
            main_module,
            syntax_module: None,
            include_dirs: vec![bench_dir.clone()],
            emit_standard_kore: false,
        };
        if rust_fe.compile(&req, &NullTelemetrySink).is_err() {
            continue;
        }
        let kayo_ws = kayo_fe
            .compile(&req, &NullTelemetrySink)
            .unwrap_or_else(|err| panic!("KayoKFrontend failed on {}: {err}", path.display()));
        assert!(
            !kayo_ws.definition().modules.is_empty(),
            "empty definition for {}",
            path.display()
        );
    }
}

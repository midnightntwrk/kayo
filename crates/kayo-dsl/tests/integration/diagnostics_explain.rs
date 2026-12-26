//! Verification tests for the compiler-owned diagnostic registry, structured `LangError`
//! rendering (`annotate-snippets`), multi-file source attachment, and `hillclimb` diagnostic
//! coverage integration.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::audit::{AuditOptions, run_audit};
use kayo_dsl::lang::compare::CompareLeg;
use kayo_dsl::lang::diagnostics::{
    DIAGNOSTIC_CATALOG, DiagnosticPhase, lookup_diagnostic, lookup_diagnostic_family,
    static_refusal_codes, suggest_similar_codes,
};
use kayo_dsl::lang::{LangError, Span, compile_path, elaborate_spec};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", dir.display()));
    for entry in entries {
        let path = entry.expect("dir entry").path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn collect_refusal_literals_in_crates(names: &[&str]) -> BTreeSet<String> {
    let mut files = Vec::new();
    let crates = repo_root().join("crates");
    for name in names {
        collect_rs_files(&crates.join(name).join("src"), &mut files);
    }

    let mut codes = BTreeSet::new();
    for path in files {
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if fname == "diagnostics.rs" || fname == "tests.rs" || fname.ends_with("_tests.rs") {
            continue;
        }
        let full_text = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let text = full_text
            .split("\n#[cfg(test)]")
            .next()
            .unwrap_or(full_text.as_str());
        let bytes = text.as_bytes();
        let needle = b"LangError::refusal(";
        let mut i = 0;
        while i + needle.len() < bytes.len() {
            if &bytes[i..i + needle.len()] == needle {
                let mut j = i + needle.len();
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'"' {
                    let start = j + 1;
                    let mut end = start;
                    while end < bytes.len() && bytes[end] != b'"' {
                        end += 1;
                    }
                    if end < bytes.len() {
                        codes.insert(text[start..end].to_owned());
                    }
                }
                i += needle.len();
            } else {
                i += 1;
            }
        }
    }
    codes
}

/// Extract every static refusal code emitted via `LangError::refusal("...")` in `kayo-lang-core`.
fn collect_all_emitted_static_refusal_codes() -> BTreeSet<String> {
    let crates = repo_root().join("crates");
    let mut codes = collect_refusal_literals_in_crates(&["kayo-lang-core"]);
    // The v2 static checker (`abi` conformance, `refinement`, transparency, `law_group` scoping)
    // emits through a local `refuse("code", span, msg)` wrapper around `LangError::refusal`.
    let v2_checker = std::fs::read_to_string(crates.join("kayo-lang-core/src/lang/check.rs"))
        .expect("read check.rs");
    let mut rest = v2_checker.as_str();
    while let Some(at) = rest.find("refuse(") {
        rest = &rest[at + "refuse(".len()..];
        let arg = rest.trim_start();
        if let Some(lit) = arg.strip_prefix('"')
            && let Some(end) = lit.find('"')
        {
            codes.insert(lit[..end].to_owned());
        }
    }
    // Selected by `#[proof_only]`-ness before being passed to `refuse`.
    codes.insert("proof-only-relation-in-exec".to_owned());
    codes.insert("relation-in-exec".to_owned());
    let pattern =
        include_str!("../../../../semantics/kayo-lang/corpus/148-refuse-invalid-ctor-pattern.kayo");
    let err = elaborate_spec(pattern).expect_err("constructor pattern mismatch");
    codes.insert(err.refusal_code().expect("pattern refusal").to_owned());
    // Dynamic linear/affine scope-exit codes computed from `Linearity` enum in `compose/linearity.rs`
    codes.insert("linear-unconsumed".to_owned());
    codes.insert("affine-unconsumed".to_owned());
    // Constant-named refusal codes emitted via `const` bindings in `kayo-lang-core/src/lang/mod.rs`.
    codes.insert("dev-dep-in-world1".to_owned());
    codes.insert("workspace-root-escape".to_owned());
    codes
}

#[test]
fn diagnostic_catalog_is_complete_unique_and_non_empty() {
    let mut seen = BTreeSet::new();
    for doc in DIAGNOSTIC_CATALOG {
        assert!(
            seen.insert(doc.code),
            "duplicate diagnostic code `{}` in DIAGNOSTIC_CATALOG",
            doc.code
        );
        assert!(
            !doc.summary.trim().is_empty(),
            "empty summary for `{}`",
            doc.code
        );
        assert!(
            !doc.explanation.trim().is_empty(),
            "empty explanation for `{}`",
            doc.code
        );
        assert!(
            !doc.how_to_fix.trim().is_empty(),
            "empty how_to_fix for `{}`",
            doc.code
        );
        assert_eq!(lookup_diagnostic_family(doc.code), Some(doc));
        if doc.parameter().is_none() {
            assert_eq!(lookup_diagnostic(doc.code), Some(doc));
        }
    }

    let emitted = collect_all_emitted_static_refusal_codes();
    let cataloged_static: BTreeSet<String> = static_refusal_codes().map(str::to_owned).collect();

    let undocumented: Vec<&String> = emitted.difference(&cataloged_static).collect();
    assert!(
        undocumented.is_empty(),
        "compiler emits static refusal code(s) missing from DIAGNOSTIC_CATALOG: {undocumented:?}"
    );

    let stale: Vec<&String> = cataloged_static.difference(&emitted).collect();
    assert!(
        stale.is_empty(),
        "DIAGNOSTIC_CATALOG lists static refusal code(s) not emitted by compiler: {stale:?}"
    );

    let all_emitted = collect_refusal_literals_in_crates(&[
        "kayo-lang-core",
        "kayo-lang-eval",
        "kayo-lang-verify",
        "kayo-lang-flow",
        "kayo-dsl",
        "kayo-cli",
    ]);
    let undocumented_any: Vec<&String> = all_emitted
        .iter()
        .filter(|code| lookup_diagnostic(code).is_none())
        .collect();
    assert!(
        undocumented_any.is_empty(),
        "workspace emits refusal code(s) missing from DIAGNOSTIC_CATALOG: {undocumented_any:?}"
    );
}

#[test]
fn structured_diagnostic_and_annotate_snippets_rendering() {
    let src = "\
machine BadMut {
    tapes {
        readonly schedule: U64,
        pc: U64,
    }
    rule illegal_write {
        schedule: s => s + 1,
        pc: p => p + 1,
    }
}
";
    let err = elaborate_spec(src).expect_err("readonly mutation must refuse");
    assert_eq!(err.refusal_code(), Some("readonly-tape-mutation"));
    let span = err.span().expect("real source span should be preserved");
    assert_eq!(span.line, 7);

    let rendered = err.render_plain();
    assert!(
        rendered.contains("error[readonly-tape-mutation]"),
        "expected refusal code header in rendered diagnostic:\n{rendered}"
    );
    assert!(
        rendered.contains("schedule: s => s + 1"),
        "expected source line in rendered diagnostic:\n{rendered}"
    );
    assert!(
        rendered.contains("kayo explain readonly-tape-mutation"),
        "expected explain hint in rendered diagnostic:\n{rendered}"
    );

    let structured = err.to_diagnostic();
    assert_eq!(structured.kind, "refusal");
    assert_eq!(structured.code, Some("readonly-tape-mutation"));
    assert_eq!(structured.phase, Some(DiagnosticPhase::Static));
    assert_eq!(
        structured.explain.as_deref(),
        Some("kayo explain readonly-tape-mutation")
    );
    assert!(structured.span.is_some());
    assert!(structured.help.is_some());

    let enriched = err
        .with_label(Span::new(29, 51, 3, 9), "tape declared `readonly` here")
        .with_note("witness: rule `illegal_write` updates `schedule`");
    let rendered_enriched = enriched.render_plain();
    assert!(
        rendered_enriched.contains("tape declared `readonly` here"),
        "expected secondary label in rendered diagnostic:\n{rendered_enriched}"
    );
    assert!(
        rendered_enriched.contains("witness: rule `illegal_write` updates `schedule`"),
        "expected note in rendered diagnostic:\n{rendered_enriched}"
    );
}

#[test]
fn multifile_import_error_attaches_exact_offending_file() {
    let dir = tempfile::tempdir().expect("tempdir");
    let helper = dir.path().join("helper.kayo");
    let main_file = dir.path().join("main.kayo");

    std::fs::write(
        &helper,
        "pub fn ok() -> Int { 1 }\nfn secret() -> Int { 2 }\n",
    )
    .expect("write helper");
    std::fs::write(
        &main_file,
        "import helper::{secret};\nfn use_it() -> Int { secret() }\n",
    )
    .expect("write main");

    let err = compile_path(&main_file).expect_err("private import must refuse");
    assert_eq!(err.refusal_code(), Some("private-import"));
    let path = err.source_path().expect("path should be attached");
    assert!(
        path.ends_with("main.kayo"),
        "expected main.kayo path, got {path}"
    );
    let rendered = err.render_plain();
    assert!(
        rendered.contains("import helper::{secret};"),
        "expected offending import line in snippet:\n{rendered}"
    );

    // Now trigger a parse error inside the imported module and verify helper.kayo is highlighted.
    std::fs::write(&helper, "pub fn broken( -> Int { 1 }\n").expect("write broken helper");
    let parse_err = compile_path(&main_file).expect_err("broken helper must fail parse");
    assert!(matches!(parse_err, LangError::Parse { .. }));
    let parse_path = parse_err.source_path().expect("helper path attached");
    assert!(
        parse_path.ends_with("helper.kayo"),
        "expected helper.kayo path, got {parse_path}"
    );
    let rendered_parse = parse_err.render_plain();
    assert!(
        rendered_parse.contains("pub fn broken( -> Int"),
        "expected broken helper source line:\n{rendered_parse}"
    );
}

#[test]
fn suggest_similar_codes_handles_typos_and_substrings() {
    let typo = suggest_similar_codes("readonly-tape-mutaton");
    assert!(
        typo.contains(&"readonly-tape-mutation"),
        "expected readonly-tape-mutation suggestion, got {typo:?}"
    );

    let substr = suggest_similar_codes("underflow");
    assert!(
        substr.contains(&"int-underflow"),
        "expected int-underflow suggestion, got {substr:?}"
    );
}

#[test]
fn hillclimb_require_compiler_diagnostics_surfaces_uncovered_codes() {
    let dir = tempfile::tempdir().expect("tempdir");
    let corpus = dir.path().join("corpus");
    std::fs::create_dir_all(&corpus).expect("mkdir corpus");
    std::fs::write(
        corpus.join("01-readonly.kayo"),
        "\
machine Bad {
    tapes { readonly x: U64 }
    rule w { x: v => v + 1 }
}
test t { Bad::run({ x: 0 }).last.tapes }
",
    )
    .expect("write corpus case");
    let manifest_path = dir.path().join("hillclimb.toml");
    std::fs::write(
        &manifest_path,
        "\
[hillclimb]
title = \"Minimal Diagnostic Coverage Probe\"
require_compiler_diagnostics = true

[[case]]
id = \"01-readonly\"
file = \"corpus/01-readonly.kayo\"
",
    )
    .expect("write hillclimb.toml");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let report = run_audit(&manifest_path, &opts).expect("run_audit");
    let diag_axis = report
        .axes
        .iter()
        .find(|a| a.key == "compiler-diagnostics")
        .expect("compiler-diagnostics axis should be present");
    assert_eq!(diag_axis.passed, 1, "only readonly-tape-mutation is covered");
    assert!(
        diag_axis.uncovered > 0,
        "remaining static diagnostics should be flagged as uncovered"
    );
    assert!(
        !report.gate_ok,
        "gate must fail when require_compiler_diagnostics is true and codes are uncovered"
    );
    assert!(
        report
            .gaps
            .iter()
            .any(|g| g.axis == "compiler-diagnostics" && g.action.contains("kayo explain")),
        "gaps should include actionable kayo explain hints"
    );
}

#[test]
fn compiler_fixtures_require_the_actual_refusal() {
    let dir = tempfile::tempdir().expect("scratch");
    let path = dir.path();
    std::fs::write(path.join("input.kayo"), "test t { 1 }").expect("input");
    std::fs::write(
        path.join("hillclimb.toml"),
        r#"
[hillclimb]
compiler_cases = [{ file = "bad.kayo", expect = "unresolved-name" }]
[[case]]
id = "input"
file = "input.kayo"
"#,
    )
    .expect("manifest");
    let audit = |src| {
        std::fs::write(path.join("bad.kayo"), src).expect("fixture");
        run_audit(
            path,
            &AuditOptions {
                legs: vec![CompareLeg::CoreEval],
                run_mutations: false,
                run_prove: false,
                ..AuditOptions::default()
            },
        )
    };
    let report = audit("test t { missing }").expect("matching diagnostic");
    assert_eq!(
        report.coverage.static_refusal_codes["unresolved-name"].len(),
        1
    );
    for src in ["test t { 1 }", "test t { U8::unknown(1) }"] {
        let err = audit(src).expect_err("wrong or missing diagnostic");
        assert!(
            err.to_string().contains("expected unresolved-name"),
            "{err}"
        );
    }
}

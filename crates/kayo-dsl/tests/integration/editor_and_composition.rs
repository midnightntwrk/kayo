//! Generic `ToolingLayer` editor extension bundle generation (VS Code + Neovim Tree-sitter)
//! for BOTH self-hosted `semantics/kayo-lang/spec/kayo.toml` AND an arbitrary user-defined language grammar.

use kayo_dsl::lang::backend::tooling::emit_editor_bundles;
use kayo_dsl::lang::{elaborate_spec, emit_editor_bundles_for_path};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn assert_kayo_lang_lsp_bundle(out_dir: &Path, files: &[String]) {
    let expected_files: BTreeSet<&str> = [
        "vscode/kayo-lang/package.json",
        "vscode/kayo-lang/language-configuration.json",
        "vscode/kayo-lang/syntaxes/kayo-lang.tmLanguage.json",
        "vscode/kayo-lang/extension.js",
        "nvim/kayo-lang/grammar.js",
        "nvim/kayo-lang/queries/highlights.scm",
        "nvim/kayo-lang/plugin/kayo-lang.lua",
        "zed/extension.toml",
        "zed/languages/kayo-lang/config.toml",
        "zed/src/lib.rs",
        "zed/Cargo.toml",
        "helix/languages.toml",
    ]
    .into_iter()
    .collect();
    let actual_files: BTreeSet<&str> = files.iter().map(String::as_str).collect();
    assert_eq!(
        actual_files, expected_files,
        "expected syntax + LSP bundle files for spec/kayo.toml"
    );
    for rel in &expected_files {
        assert!(out_dir.join(rel).is_file(), "missing emitted file {rel}");
    }

    let pkg_text = fs::read_to_string(out_dir.join("vscode/kayo-lang/package.json"))
        .expect("read generated VS Code package.json");
    let pkg: serde_json::Value = serde_json::from_str(&pkg_text).expect("valid package.json");
    assert_eq!(pkg["contributes"]["languages"][0]["id"], "kayo-lang");
    assert_eq!(pkg["contributes"]["languages"][0]["extensions"][0], ".kayo");
    assert_eq!(pkg["main"], "./extension.js");

    let ext_js = fs::read_to_string(out_dir.join("vscode/kayo-lang/extension.js"))
        .expect("read generated VS Code extension.js");
    assert!(!ext_js.contains("TransportKind"), "{ext_js}");
    assert!(
        ext_js.contains(r#"vscode.workspace.getConfiguration("kayo").get("specPath")"#),
        "{ext_js}"
    );

    let tm_text =
        fs::read_to_string(out_dir.join("vscode/kayo-lang/syntaxes/kayo-lang.tmLanguage.json"))
            .expect("read generated tmLanguage.json");
    let tm: serde_json::Value = serde_json::from_str(&tm_text).expect("valid tmLanguage.json");
    assert_eq!(tm["scopeName"], "source.kayolang");
    assert_eq!(pkg["contributes"]["grammars"][0]["scopeName"], tm["scopeName"]);

    let nvim_lua = fs::read_to_string(out_dir.join("nvim/kayo-lang/plugin/kayo-lang.lua"))
        .expect("read generated nvim lua plugin");
    assert!(nvim_lua.contains(r#"["kayo"] = "kayo-lang""#));
    assert!(nvim_lua.contains("vim.lsp.config"));
    assert!(nvim_lua.contains("vim.lsp.enable"));

    let zed_cfg: toml::Value = toml::from_str(
        &fs::read_to_string(out_dir.join("zed/languages/kayo-lang/config.toml"))
            .expect("read generated zed config.toml"),
    )
    .expect("valid zed config.toml");
    assert!(zed_cfg.get("grammar").is_none());

    let helix_cfg: toml::Value = toml::from_str(
        &fs::read_to_string(out_dir.join("helix/languages.toml"))
            .expect("read generated helix/languages.toml"),
    )
    .expect("valid helix/languages.toml");
    assert!(helix_cfg["language-server"]["kayo-kayo-lang"].is_table());
}

#[test]
fn generic_editor_bundles_generate_valid_vscode_and_nvim_for_any_grammar() {
    // 1. Package editor + LSP bundles from self-hosted `semantics/kayo-lang/spec/kayo.toml`
    let kayo_spec_path = repo_path("semantics/kayo-lang/spec/kayo.toml");
    let out_dir = std::env::temp_dir().join(format!("kayo-editor-bundle-{}", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    let files = emit_editor_bundles_for_path(&kayo_spec_path, &out_dir, Some(".kayo"))
        .expect("emit editor bundles for spec/kayo.toml");
    assert_kayo_lang_lsp_bundle(&out_dir, &files);
    let _ = fs::remove_dir_all(&out_dir);

    // 2. Prove ToolingLayer is 100% generic on an arbitrary brand-new user language (`TinyQuery`)!
    let custom_lang = r#"
        tokens QLex {
            #[skip] Ws = "[ \t\r\n]+",
                    Num : Int = "[0-9]+",
                    Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
        }
        enum QExpr {
            Col(Str),
            Lit(Int),
            And(QExpr, QExpr),
            Eq(QExpr, QExpr),
            Select(QExpr, QExpr),
        }
        grammar TinyQuery : QLex <-> QExpr {
            Ident(c) <-> QExpr::Col(c);
            Num(n) <-> QExpr::Lit(n);
            a "==" b <-> QExpr::Eq(a, b);
            a "and" b <-> QExpr::And(a, b);
            "select" col "where" cond <-> QExpr::Select(col, cond);
            precedence {
                left QExpr::Eq;
                left QExpr::And;
                QExpr::Select;
            }
        }
    "#;
    let core = elaborate_spec(custom_lang).expect("elaborate TinyQuery grammar");
    let bundle = emit_editor_bundles(&core, Some(".tql")).expect("emit TinyQuery editor bundles");
    assert_eq!(bundle.files.len(), 6);
    let tq_pkg = bundle
        .files
        .iter()
        .find(|f| f.path == "vscode/tiny-query/package.json")
        .expect("TinyQuery VS Code package.json");
    let tq_pkg_json: serde_json::Value =
        serde_json::from_str(&tq_pkg.contents).expect("valid TinyQuery package.json");
    assert_eq!(tq_pkg_json["contributes"]["languages"][0]["extensions"][0], ".tql");
    let tq_tm = bundle
        .files
        .iter()
        .find(|f| f.path == "vscode/tiny-query/syntaxes/tiny-query.tmLanguage.json")
        .expect("TinyQuery TextMate grammar");
    assert!(tq_tm.contents.contains("select") && tq_tm.contents.contains("where"));
}

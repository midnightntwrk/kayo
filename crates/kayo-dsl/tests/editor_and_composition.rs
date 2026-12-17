#![forbid(unsafe_code)]
//! Tests for:
//! 1. Generic `ToolingLayer` editor extension bundle generation (VS Code + Neovim Tree-sitter)
//!    for BOTH self-hosted `semantics/kayo-lang/spec/kayo.toml` AND an arbitrary user-defined language grammar.
//! 2. Optional multi-machine stateful/coroutine composition (SM83 CPU typestate coroutine +
//!    mid-run Joypad `handle` + PPU scanline machine + temporal `Trace` query) verified across
//!    all 4 legs (`CoreEval == Native == Symbolic == Lean`) when `KAYO_EXTERNAL_SEMANTICS_DIR` is set.

use kayo_dsl::lang::backend::tooling::emit_editor_bundles;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_leg, lean_toolchain_available,
};
use kayo_dsl::lang::{elaborate_spec, emit_editor_bundles_for_path};
use std::fs;
use std::path::{Path, PathBuf};

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
}

#[test]
fn generic_editor_bundles_generate_valid_vscode_and_nvim_for_any_grammar() {
    // 1. Package editor bundles from self-hosted `semantics/kayo-lang/spec/kayo.toml`
    let kayo_spec_path = repo_path("semantics/kayo-lang/spec/kayo.toml");
    let out_dir = std::env::temp_dir().join(format!("kayo-editor-bundle-{}", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    let files = emit_editor_bundles_for_path(&kayo_spec_path, &out_dir, Some(".kayo"))
        .expect("emit editor bundles for spec/kayo.toml");
    assert_eq!(files.len(), 6, "expected 6 VS Code + Neovim files per grammar");

    let pkg_text = fs::read_to_string(out_dir.join("vscode/kayo-lang/package.json"))
        .expect("read generated VS Code package.json");
    let pkg: serde_json::Value = serde_json::from_str(&pkg_text).expect("valid package.json");
    assert_eq!(pkg["contributes"]["languages"][0]["id"], "kayo-lang");
    assert_eq!(pkg["contributes"]["languages"][0]["extensions"][0], ".kayo");

    let tm_text =
        fs::read_to_string(out_dir.join("vscode/kayo-lang/syntaxes/kayo-lang.tmLanguage.json"))
            .expect("read generated tmLanguage.json");
    let tm: serde_json::Value = serde_json::from_str(&tm_text).expect("valid tmLanguage.json");
    assert_eq!(tm["scopeName"], "source.kayolang");
    assert_eq!(pkg["contributes"]["grammars"][0]["scopeName"], tm["scopeName"]);

    let nvim_lua = fs::read_to_string(out_dir.join("nvim/kayo-lang/plugin/kayo-lang.lua"))
        .expect("read generated nvim lua plugin");
    assert!(nvim_lua.contains(r#"["kayo"] = "kayo-lang""#));
    assert!(out_dir.join("nvim/kayo-lang/grammar.js").is_file());
    assert!(out_dir.join("nvim/kayo-lang/queries/highlights.scm").is_file());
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
        grammar TinyQuery -> QExpr {
            ..QLex;
            Ident(c) => QExpr::Col(c);
            Num(n) => QExpr::Lit(n);
            a "==" b => QExpr::Eq(a, b);
            a "and" b => QExpr::And(a, b);
            "select" col "where" cond => QExpr::Select(col, cond);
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

#[test]
fn multi_machine_sm83_ppu_joypad_composition_agrees_across_all_four_legs() {
    let Ok(ext_root) = std::env::var("KAYO_EXTERNAL_SEMANTICS_DIR") else {
        return;
    };
    let path = std::path::PathBuf::from(ext_root).join("gameboy-mini/gameboy-mini.kayo");
    if !path.exists() {
        return;
    }
    let src = fs::read_to_string(&path).expect("read gameboy-mini.kayo");

    let expected = CanonicalOutcome::Finished {
        value: "tuple(tuple(bool(true), tuple(int(42), int(948))), tuple(bool(true), tuple(int(2), tuple(int(36), int(1)))))".to_owned(),
    };

    let legs = active_legs();
    for &leg in &legs {
        let got = evaluate_leg(leg, &src);
        assert_eq!(
            got, expected,
            "gameboy-mini.kayo disagreed on leg `{leg:?}`"
        );
    }
    eprintln!("  [COMPOSITION] SM83 + Joypad handle + PPU + temporal trace query -> {expected:?} (agreed across {legs:?})");
}

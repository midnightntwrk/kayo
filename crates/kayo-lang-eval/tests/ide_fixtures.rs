#![forbid(unsafe_code)]
//! Integration tests for the T0.1 IDE fixture suite (`toy_lang`, `toy_ir`, `toy_isa`) and
//! virtual embedded `kayo_ide` resolution.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use kayo_lang_core::lang::load_and_elaborate_with_overrides;
use kayo_lang_core::lang::lockfile::KayoLock;
use kayo_lang_core::lang::manifest::{IdeManifestSpec, KayoManifest, KayoWorkspace};
use kayo_lang_core::lang::module_sources::ModuleSources;
use kayo_lang_eval::lang::core_eval::{EvalOutcome, eval_program_all_tests};
use kayo_lang_eval::lang::project::load_project;

fn fixtures_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/ide")
}

fn semantics_kayo_ide_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-ide")
}

fn assert_all_tests_pass(core: &kayo_lang_core::lang::core_ir::CoreProgram, label: &str) {
    let outcomes = eval_program_all_tests(core);
    assert!(!outcomes.is_empty(), "{label} should declare at least one test");
    for (name, outcome) in outcomes {
        assert!(
            matches!(outcome, EvalOutcome::Finished(_)),
            "{label} test `{name}` failed: {outcome:?}"
        );
    }
}

#[test]
fn semantics_kayo_ide_package_elaborates_cleanly() {
    let project = load_project(&semantics_kayo_ide_dir()).expect("load semantics/kayo-ide");
    assert_eq!(project.manifest.name, "kayo-ide");
    assert_eq!(project.manifest.version, "0.1.0");
    let struct_names: Vec<&str> = project
        .core
        .structs
        .iter()
        .map(|s| s.name.as_str())
        .collect();
    for required in ["IdeRelated", "IdeDiag", "IdeSymbol", "IdeRef", "IdeHover"] {
        assert!(
            struct_names.contains(&required),
            "missing `{required}` in kayo-ide: {struct_names:?}"
        );
    }
}

#[test]
fn toy_lang_fixture_elaborates_and_evaluates_with_virtual_kayo_ide() {
    let dir = fixtures_root().join("toy_lang");
    let project = load_project(&dir).expect("load toy_lang");
    assert_eq!(
        project.manifest.ide,
        Some(IdeManifestSpec {
            grammar: Some("ToyLang".to_owned()),
            extensions: vec!["toy".to_owned()],
            diag: Some("ide_diag".to_owned()),
            symbols: Some("ide_symbols".to_owned()),
            refs: Some("ide_refs".to_owned()),
            hover: Some("ide_hover".to_owned()),
        })
    );
    assert!(
        project.program.modules.iter().any(|m| m.id == "kayo_ide::ide"),
        "expected embedded kayo_ide::ide module"
    );
    assert_eq!(
        project
            .program
            .decl_modules
            .package("kayo_ide")
            .map(|p| (p.name.as_str(), p.version.as_str())),
        Some(("kayo-ide", "0.1.0"))
    );
    assert!(project.core.grammars.iter().any(|g| g.name == "ToyLang"));
    let grammar = project
        .core
        .grammars
        .iter()
        .find(|g| g.name == "ToyLang")
        .expect("ToyLang grammar");
    let parsed = kayo_lang_core::lang::cst::parse_grammar_cst_resilient(
        grammar,
        "let x = 1;\nlet x = 2;\neval x + y;\n",
    );
    assert!(
        parsed.is_ok(),
        "ToyLang CST diagnostics: {:?}",
        parsed.diagnostics
    );
    assert_all_tests_pass(&project.core, "toy_lang");

    // Virtual `kayo-ide` must NEVER be inserted into `KayoWorkspace::packages`, so lockfile
    // generation never tries to read a virtual `kayo.toml` from disk.
    let ws = KayoWorkspace::load(project.manifest.clone()).expect("workspace load");
    assert!(!ws.packages.contains_key("kayo_ide"));
    let lock = KayoLock::from_workspace(&ws).expect("lockfile from workspace");
    assert!(!lock.packages.contains_key("kayo_ide"));

    // ModuleSources::covers must recognize the virtual `kayo_ide` alias.
    let entry = project.manifest.entry_path();
    let (_, sources) = ModuleSources::load(&entry).expect("module sources");
    assert!(sources.covers(&BTreeMap::new()));
}

#[test]
fn toy_ir_fixture_elaborates_without_kayo_ide_import() {
    let dir = fixtures_root().join("toy_ir");
    let project = load_project(&dir).expect("load toy_ir");
    assert_eq!(
        project.manifest.ide,
        Some(IdeManifestSpec {
            grammar: Some("ToyIr".to_owned()),
            extensions: vec!["tir".to_owned()],
            diag: Some("ir_diag".to_owned()),
            symbols: Some("ir_symbols".to_owned()),
            refs: Some("ir_refs".to_owned()),
            hover: Some("ir_hover".to_owned()),
        })
    );
    assert!(
        !project.program.modules.iter().any(|m| m.id == "kayo_ide::ide"),
        "toy_ir proves structural projection without importing kayo_ide"
    );
    assert!(project.core.grammars.iter().any(|g| g.name == "ToyIr"));
    let grammar = project
        .core
        .grammars
        .iter()
        .find(|g| g.name == "ToyIr")
        .expect("ToyIr grammar");
    let parsed = kayo_lang_core::lang::cst::parse_grammar_cst_resilient(
        grammar,
        "block entry {\n  %a = const 1;\n  %b = add %a, %missing;\n  ret %b;\n}\n",
    );
    assert!(
        parsed.is_ok(),
        "ToyIr CST diagnostics: {:?}",
        parsed.diagnostics
    );
    assert_all_tests_pass(&project.core, "toy_ir");
}

#[test]
fn toy_isa_fixture_elaborates_without_grammar() {
    let dir = fixtures_root().join("toy_isa");
    let project = load_project(&dir).expect("load toy_isa");
    assert_eq!(
        project.manifest.ide,
        Some(IdeManifestSpec {
            grammar: None,
            extensions: vec!["isa".to_owned()],
            diag: Some("isa_diag".to_owned()),
            symbols: Some("isa_symbols".to_owned()),
            refs: None,
            hover: None,
        })
    );
    assert!(project.core.grammars.is_empty(), "toy_isa must be grammarless");
    assert!(project.core.machines.iter().any(|m| m.name == "ToyCpu"));
    assert!(project.core.laws.len() >= 2);
    assert_all_tests_pass(&project.core, "toy_isa");
}

#[test]
fn single_file_virtual_kayo_ide_import_works_without_kayo_toml() {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-single-file-ide-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("create temp dir");

    // 1. Bare `import kayo_ide::ide;` without kayo.toml.
    let bare_path = tmp.join("bare.kayo");
    std::fs::write(
        &bare_path,
        "import kayo_ide::ide;\n\npub fn ok() -> U8 { 1 }\n",
    )
    .expect("write bare.kayo");
    let (bare_prog, _) = load_and_elaborate_with_overrides(&bare_path, &BTreeMap::new())
        .expect("elaborate bare import kayo_ide::ide;");
    assert!(bare_prog.modules.iter().any(|m| m.id == "kayo_ide::ide"));

    // 2. Selective `import kayo_ide::ide::{...};` without kayo.toml.
    let selective_path = tmp.join("selective.kayo");
    std::fs::write(
        &selective_path,
        "import kayo_ide::ide::{IdeDiag, IdeHover, IdeRef, IdeRelated, IdeSymbol};\n\n\
         pub fn mk_diag(x: Str) -> IdeDiag {\n\
             new IdeDiag {\n\
                 span: span_of(x),\n\
                 message: x,\n\
                 severity: \"error\",\n\
                 code: Option::None,\n\
                 hint: Option::None,\n\
                 uri: Option::None,\n\
                 related: [new IdeRelated { span: span_of(x), message: \"rel\", uri: Option::None }],\n\
             }\n\
         }\n\n\
         test t { mk_diag(\"boom\").severity == \"error\" }\n",
    )
    .expect("write selective.kayo");
    let (sel_prog, sel_core) =
        load_and_elaborate_with_overrides(&selective_path, &BTreeMap::new())
            .expect("elaborate selective kayo_ide import");
    assert!(sel_prog.modules.iter().any(|m| m.id == "kayo_ide::ide"));
    assert_all_tests_pass(&sel_core, "single_file_selective");

    // 3. Explicit `[dependencies] kayo-ide = { path = "..." }` also works cleanly.
    let dep_dir = tmp.join("explicit_dep");
    std::fs::create_dir_all(&dep_dir).expect("mkdir explicit_dep");
    let kayo_ide_path = semantics_kayo_ide_dir().display().to_string();
    std::fs::write(
        dep_dir.join("kayo.toml"),
        format!(
            "[package]\nname = \"explicit-ide-app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [dependencies]\nkayo-ide = {{ path = \"{kayo_ide_path}\" }}\n"
        ),
    )
    .expect("write explicit kayo.toml");
    std::fs::write(
        dep_dir.join("main.kayo"),
        "import kayo_ide::ide::{IdeHover};\n\n\
         pub fn h(s: Str) -> IdeHover {\n\
             new IdeHover { markdown: s, span: Option::Some(span_of(s)), uri: Option::None }\n\
         }\n",
    )
    .expect("write explicit main.kayo");
    let explicit = load_project(&dep_dir).expect("load project with explicit kayo-ide dep");
    let explicit_manifest = KayoManifest::load(&dep_dir).expect("manifest load");
    assert!(explicit_manifest.dependencies.contains_key("kayo-ide"));
    assert!(explicit.program.modules.iter().any(|m| m.id == "kayo_ide::ide"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn toy_lang_tools_fixture_is_pure_tools_with_zero_legacy_ide_section() {
    let dir = fixtures_root().join("toy_lang_tools");
    let project = load_project(&dir).expect("load toy_lang_tools world1");
    assert!(
        project.manifest.ide.is_none(),
        "toy_lang_tools must not declare legacy [ide]"
    );
    assert_eq!(project.manifest.grammars.len(), 1);
    assert_eq!(project.manifest.grammars[0].name, "ToyLang");
    assert_eq!(project.manifest.grammars[0].extensions, vec!["toy"]);
    assert!(project.manifest.tools.contains_key("ide"));
    assert!(
        !project.program.modules.iter().any(|m| m.id == "kayo_ide::ide"),
        "World-1 entry of toy_lang_tools must stay free of kayo_ide"
    );
    assert_all_tests_pass(&project.core, "toy_lang_tools");

    let handlers = kayo_lang_eval::lang::tool_registry::discover_project_tools(&dir, None)
        .expect("discover toy_lang_tools");
    let ide = kayo_lang_eval::lang::tool_registry::select_handler_for_effect(
        &handlers, "IdeCore", None,
    )
    .expect("select ToyLangToolsIde");
    assert_eq!(ide.info.handler, "ToyLangToolsIde");
    assert!(ide.implements_effect("IdeHoverProvider"));
}

#[test]
fn acme_audit_third_party_external_tool_fixture_discovers_and_calls() {
    let app_dir = fixtures_root().join("acme_audit/app");
    let world1 = load_project(&app_dir).expect("load acme_audit/app world1");
    assert!(
        !world1
            .program
            .modules
            .iter()
            .any(|m| m.id.starts_with("acme_audit")),
        "World-1 must not load dev-dependency acme-audit"
    );
    assert_all_tests_pass(&world1.core, "acme_audit_world1");

    let handlers = kayo_lang_eval::lang::tool_registry::discover_project_tools(&app_dir, None)
        .expect("discover acme_audit tools");
    let audit = kayo_lang_eval::lang::tool_registry::select_handler_for_effect(
        &handlers,
        "acme-audit::SecurityAudit",
        None,
    )
    .expect("select ToyAudit");
    assert_eq!(audit.info.tool, "audit");
    assert_eq!(audit.info.handler, "ToyAudit");
    assert!(audit.info.stateless);
    assert_eq!(audit.info.effects.len(), 1);
    assert_eq!(audit.info.effects[0].package, "acme-audit");
    assert_eq!(audit.info.effects[0].version, "0.1.0");
    assert_eq!(audit.info.effects[0].effect, "SecurityAudit");
    assert_eq!(audit.info.effects[0].contract_digest.len(), 64);
    assert_eq!(audit.info.effects[0].law_digest.len(), 64);

    let out = kayo_lang_eval::lang::tool_registry::call_tool_rule_json(
        &audit.core,
        &audit.info,
        "audit",
        &[serde_json::json!([
            ["a.kayo", "pub fn ok() -> U64 { 1 }"],
            ["b.kayo", "pub fn bad() -> Str { \"UNSAFE_BACKDOOR\" }"]
        ])],
        kayo_budget::NormativeLimits::DEFAULT,
    )
    .expect("call ToyAudit::audit");
    assert_eq!(
        out,
        serde_json::json!(["FAIL:b.kayo:forbidden UNSAFE_BACKDOOR"])
    );
}

#![forbid(unsafe_code)]
//! Parity integration tests verifying `semantics/kayo-lang/spec` (`ide::{diag,symbols,refs,hover}`)
//! wired through `CoreEvalIdeProvider` + `GenericDslEngine` against the built-in `WorkspaceEngine`.

use std::path::Path;
use std::sync::{Arc, OnceLock};

use kayo_lang_core::lang::ide::{
    GenericDslEngine, IdeDiagnostic, IdeRange, IdeSeverity, WorkspaceEngine,
};
use kayo_lang_core::lang::ide_contract::IdeSemanticProvider;
use kayo_lang_core::lang::manifest::{IdeManifestSpec, KayoManifest};
use kayo_lang_eval::lang::core_eval::{EvalOutcome, eval_program_all_tests};
use kayo_lang_eval::lang::ide_provider::{CoreEvalIdeProvider, ide_hooks_use_span_of};
use kayo_lang_eval::lang::project::load_project;
use kayo_lang_eval::lang::tool_registry::{
    DiscoveredToolHandler, discover_project_tools, select_handler_for_effect,
};

struct SpecIdeFixture {
    manifest: KayoManifest,
    handler: DiscoveredToolHandler,
    ide_spec: IdeManifestSpec,
}

fn kayo_spec_fixture() -> &'static SpecIdeFixture {
    static FIXTURE: OnceLock<SpecIdeFixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let spec_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec");
        let manifest = KayoManifest::load(&spec_dir).expect("load semantics/kayo-lang/spec/kayo.toml");
        let handlers = discover_project_tools(&spec_dir, Some("ide"))
            .expect("discover [tools] ide in semantics/kayo-lang/spec");
        let handler = select_handler_for_effect(&handlers, "IdeCore", None)
            .expect("select IdeCore handler KayoIde")
            .clone();
        let synth = |rule: &str| {
            handler
                .info
                .rules
                .iter()
                .find(|r| r.name == rule)
                .and_then(|r| r.synthetic_fn.clone())
                .unwrap_or_else(|| panic!("missing synthetic_fn for KayoIde::{rule}"))
        };
        let grammar_decl = manifest
            .grammars
            .first()
            .expect("semantics/kayo-lang/spec/kayo.toml must declare [[grammar]]");
        let ide_spec = IdeManifestSpec {
            grammar: Some(grammar_decl.name.clone()),
            extensions: grammar_decl.extensions.clone(),
            diag: Some(synth("diag")),
            symbols: Some(synth("symbols")),
            refs: Some(synth("refs")),
            hover: Some(synth("hover")),
        };
        SpecIdeFixture {
            manifest,
            handler,
            ide_spec,
        }
    })
}

fn build_generic_engine() -> GenericDslEngine {
    let fixture = kayo_spec_fixture();
    let grammar_name = fixture
        .ide_spec
        .grammar
        .as_deref()
        .expect("[[grammar]] must declare KayoLang");
    let grammar = fixture
        .handler
        .core
        .grammars
        .iter()
        .find(|g| g.name == grammar_name)
        .cloned()
        .expect("KayoLang grammar in tool CoreProgram");
    let provider = CoreEvalIdeProvider::new(
        Arc::clone(&fixture.handler.core),
        Some(fixture.ide_spec.clone()),
        fixture.manifest.name.clone(),
    );
    GenericDslEngine::with_providers(Some(grammar), Some(Arc::new(provider)), None)
}

fn assert_range_in_bounds(src: &str, range: IdeRange, label: &str) {
    let line_count = u32::try_from(src.lines().count().max(1)).expect("line count fits u32");
    assert!(
        range.start_line >= 1 && range.start_line <= line_count + 1,
        "{label}: start_line {} out of bounds (lines={line_count}): {range:?}",
        range.start_line
    );
    assert!(
        range.end_line >= range.start_line && range.end_line <= line_count + 1,
        "{label}: end_line {} out of bounds (lines={line_count}): {range:?}",
        range.end_line
    );
    assert!(range.start_col >= 1, "{label}: start_col must be >= 1");
    assert!(range.end_col >= 1, "{label}: end_col must be >= 1");
}

fn error_diags(diags: &[IdeDiagnostic]) -> Vec<&IdeDiagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == IdeSeverity::Error)
        .collect()
}

#[test]
fn kayo_spec_manifest_and_provider_capabilities() {
    let fixture = kayo_spec_fixture();
    assert!(
        fixture.manifest.ide.is_none(),
        "semantics/kayo-lang/spec/kayo.toml must be pure [tools] with no legacy [ide] section"
    );
    assert_eq!(fixture.manifest.grammars.len(), 1);
    assert_eq!(fixture.manifest.grammars[0].name, "KayoLang");
    assert_eq!(fixture.manifest.grammars[0].extensions, vec!["kayo"]);
    assert_eq!(
        fixture
            .manifest
            .tools
            .get("ide")
            .and_then(|p| p.to_str()),
        Some("ide_entry.kayo")
    );
    assert_eq!(fixture.handler.info.tool, "ide");
    assert_eq!(fixture.handler.info.handler, "KayoIde");
    assert!(fixture.handler.info.stateless);
    assert!(fixture.handler.implements_effect("IdeCore"));
    assert!(fixture.handler.implements_effect("IdeHoverProvider"));
    assert_eq!(fixture.ide_spec.grammar.as_deref(), Some("KayoLang"));
    assert_eq!(fixture.ide_spec.extensions, vec!["kayo"]);
    assert_eq!(
        fixture.ide_spec.diag.as_deref(),
        Some(kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name("KayoIde", "diag").as_str())
    );
    assert_eq!(
        fixture.ide_spec.symbols.as_deref(),
        Some(kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name("KayoIde", "symbols").as_str())
    );
    assert_eq!(
        fixture.ide_spec.refs.as_deref(),
        Some(kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name("KayoIde", "refs").as_str())
    );
    assert_eq!(
        fixture.ide_spec.hover.as_deref(),
        Some(kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name("KayoIde", "hover").as_str())
    );
    assert!(ide_hooks_use_span_of(
        &fixture.handler.core,
        &fixture.ide_spec
    ));

    let provider = CoreEvalIdeProvider::new(
        Arc::clone(&fixture.handler.core),
        Some(fixture.ide_spec.clone()),
        fixture.manifest.name.clone(),
    );
    let caps = provider.capabilities();
    assert!(caps.has_grammar);
    assert_eq!(caps.grammar_name.as_deref(), Some("KayoLang"));
    assert!(caps.has_diag);
    assert!(caps.has_symbols);
    assert!(caps.has_refs);
    assert!(caps.has_hover);

    let spec = load_project(&fixture.manifest.root_dir).expect("load semantics/kayo-lang/spec");
    let outcomes = eval_program_all_tests(&spec.core);
    assert!(
        !outcomes.is_empty(),
        "semantics/kayo-lang/spec should retain its World-1 tests"
    );
    for (name, outcome) in outcomes {
        assert!(
            matches!(outcome, EvalOutcome::Finished(_)),
            "existing World-1 spec test `{name}` regressed: {outcome:?}"
        );
    }
}

#[test]
fn parity_clean_multi_declaration_symbols_and_zero_errors() {
    let uri = "file:///clean_multi.kayo";
    let src = "\
const LIMIT: U64 = 100;

pub struct Point {
    x: U64,
    y: U64,
}

pub enum Color {
    Red,
    Blue,
}

pub fn add(a: U64, b: U64) -> U64 {
    a + b
}

pub fn origin_sum(p: Point) -> U64 {
    add(p.x, p.y)
}

test smoke_sum {
    origin_sum(new Point { x: 1, y: 2 }) == 3
}
";

    let mut ws = WorkspaceEngine::new();
    let ws_snap = ws.update_document(uri, src.to_owned());
    let ws_errors = error_diags(&ws_snap.diagnostics);
    assert!(
        ws_errors.is_empty(),
        "WorkspaceEngine unexpected errors: {ws_errors:?}"
    );

    let mut generic = build_generic_engine();
    let gen_diags = generic.update_document(uri, src.to_owned());
    let gen_errors = error_diags(&gen_diags);
    assert!(
        gen_errors.is_empty(),
        "GenericDslEngine unexpected errors: {gen_errors:?}"
    );

    let ws_syms: Vec<(&str, &str)> = ws_snap
        .symbols
        .iter()
        .map(|s| (s.name.as_str(), s.kind.as_str()))
        .collect();
    let gen_symbols = generic.document_symbols(uri);
    let gen_syms: Vec<(&str, &str)> = gen_symbols
        .iter()
        .map(|s| (s.name.as_str(), s.kind.as_str()))
        .collect();

    assert_eq!(
        gen_syms, ws_syms,
        "symbol names and kinds must match WorkspaceEngine"
    );
    for sym in &gen_symbols {
        assert_range_in_bounds(src, sym.range, &sym.name);
        assert_range_in_bounds(src, sym.selection_range, &sym.name);
    }
}

#[test]
fn parity_type_error_emits_in_bounds_error_diagnostic() {
    let uri = "file:///type_err.kayo";
    let src = "\
pub fn ok_fn(x: U64) -> U64 {
    x + 1
}

pub fn bad_fn(x: U64) -> Bool {
    x + 1
}
";

    let mut ws = WorkspaceEngine::new();
    let ws_snap = ws.update_document(uri, src.to_owned());
    let ws_errors = error_diags(&ws_snap.diagnostics);
    assert!(
        !ws_errors.is_empty(),
        "WorkspaceEngine should emit >= 1 error diagnostic"
    );
    for d in &ws_errors {
        assert_range_in_bounds(src, d.range, "WorkspaceEngine type error");
    }

    let mut generic = build_generic_engine();
    let gen_diags = generic.update_document(uri, src.to_owned());
    let gen_errors = error_diags(&gen_diags);
    assert!(
        !gen_errors.is_empty(),
        "GenericDslEngine should emit >= 1 error diagnostic, got: {gen_diags:?}"
    );
    for d in &gen_errors {
        assert_range_in_bounds(src, d.range, "GenericDslEngine type error");
        assert!(
            d.range.start_line >= 5,
            "error diagnostic should point inside bad_fn (lines 5..7), got: {d:?}"
        );
    }

    // Non-short-circuiting check: two separate erroneous functions both produce diagnostics.
    let multi_err_uri = "file:///multi_type_err.kayo";
    let multi_err_src = "\
pub fn bad_first(x: U64) -> Bool {
    x + 1
}

pub fn bad_second(y: Bool) -> U64 {
    y
}
";
    let multi_diags = generic.update_document(multi_err_uri, multi_err_src.to_owned());
    let multi_errors = error_diags(&multi_diags);
    assert!(
        multi_errors.len() >= 2,
        "non-short-circuiting diag should report both errors, got: {multi_errors:?}"
    );
    assert!(
        multi_errors.iter().any(|d| d.range.start_line <= 3),
        "expected diagnostic in bad_first: {multi_errors:?}"
    );
    assert!(
        multi_errors.iter().any(|d| d.range.start_line >= 5),
        "expected diagnostic in bad_second: {multi_errors:?}"
    );
}

#[test]
fn parity_goto_definition_and_hover_on_function_call() {
    let uri = "file:///calls.kayo";
    let src = "\
pub fn helper(a: U64, b: U64) -> U64 {
    a + b
}

pub fn caller(x: U64) -> U64 {
    helper(x, 1)
}
";
    // Line 6: `    helper(x, 1)` -> `helper` starts at col 5.
    let call_line = 6;
    let call_col = 6;

    let mut ws = WorkspaceEngine::new();
    ws.update_document(uri, src.to_owned());
    let ws_def = ws
        .goto_definition(uri, call_line, call_col)
        .expect("WorkspaceEngine goto_definition on helper call");
    let ws_hover = ws
        .hover(uri, call_line, call_col, false, None)
        .expect("WorkspaceEngine hover on helper call");

    let mut generic = build_generic_engine();
    let diags = generic.update_document(uri, src.to_owned());
    assert!(
        error_diags(&diags).is_empty(),
        "unexpected errors on clean calls snippet: {diags:?}"
    );

    let gen_def = generic
        .goto_definition(uri, call_line, call_col)
        .expect("GenericDslEngine goto_definition on helper call");
    assert_eq!(gen_def.uri, ws_def.uri);
    assert_eq!(gen_def.name, "helper");
    assert_eq!(gen_def.kind, "fn");
    assert_eq!(gen_def.range.start_line, ws_def.range.start_line);
    assert_eq!(gen_def.range.start_col, ws_def.range.start_col);

    let gen_hover = generic
        .hover(uri, call_line, call_col)
        .expect("GenericDslEngine hover on helper call");
    assert!(
        gen_hover.markdown.contains("fn helper"),
        "expected function signature in hover markdown, got: {}",
        gen_hover.markdown
    );
    assert!(
        gen_hover.markdown.contains("U64"),
        "expected parameter/return type in hover markdown, got: {}",
        gen_hover.markdown
    );
    assert!(
        ws_hover.markdown.contains("helper"),
        "WorkspaceEngine hover sanity check: {}",
        ws_hover.markdown
    );
    assert_eq!(gen_hover.range.start_line, call_line);
}

#[test]
fn multi_file_cross_document_reference_resolution() {
    let lib_uri = "file:///ws/lib.kayo";
    let main_uri = "file:///ws/main.kayo";
    let lib_src = "\
pub struct Vec2 {
    x: U64,
    y: U64,
}

pub fn norm_sq(v: Vec2) -> U64 {
    v.x * v.x + v.y * v.y
}
";
    let main_src = "\
import lib::{Vec2, norm_sq};

pub fn run(a: U64, b: U64) -> U64 {
    let p = new Vec2 { x: a, y: b };
    norm_sq(p)
}
";

    let mut generic = build_generic_engine();
    let lib_diags = generic.update_document(lib_uri, lib_src.to_owned());
    assert!(
        error_diags(&lib_diags).is_empty(),
        "lib.kayo unexpected errors: {lib_diags:?}"
    );
    let main_diags = generic.update_document(main_uri, main_src.to_owned());
    assert!(
        error_diags(&main_diags).is_empty(),
        "main.kayo unexpected errors: {main_diags:?}"
    );

    // Line 5 of main.kayo: `    norm_sq(p)` -> `norm_sq` is at col 5..12.
    let def_fn = generic
        .goto_definition(main_uri, 5, 7)
        .expect("cross-file goto_definition for norm_sq");
    assert_eq!(def_fn.uri, lib_uri);
    assert_eq!(def_fn.name, "norm_sq");
    assert_eq!(def_fn.kind, "fn");
    assert_eq!(def_fn.range.start_line, 6);

    // Line 4 of main.kayo: `    let p = new Vec2 { x: a, y: b };` -> `Vec2` is at col 17..21.
    let def_struct = generic
        .goto_definition(main_uri, 4, 18)
        .expect("cross-file goto_definition for Vec2");
    assert_eq!(def_struct.uri, lib_uri);
    assert_eq!(def_struct.name, "Vec2");
    assert_eq!(def_struct.kind, "struct");
    assert_eq!(def_struct.range.start_line, 1);

    // Hover on cross-file call `norm_sq` returns its signature from lib.kayo.
    let hov = generic
        .hover(main_uri, 5, 7)
        .expect("cross-file hover for norm_sq");
    assert!(
        hov.markdown.contains("fn norm_sq(v: Vec2) -> U64"),
        "expected cross-file signature in hover, got: {}",
        hov.markdown
    );

    // Workspace-wide references from lib.kayo find uses in main.kayo!
    let all_refs = generic.references(lib_uri, 6, 9, true);
    assert!(
        all_refs.iter().any(|loc| loc.uri == lib_uri && loc.range.start_line == 6),
        "references should include declaration in lib.kayo: {all_refs:?}"
    );
    assert!(
        all_refs.iter().any(|loc| loc.uri == main_uri && loc.range.start_line == 5),
        "references should include call site in main.kayo: {all_refs:?}"
    );
}

#[test]
fn host_side_resilient_cpct_feeding_on_broken_kayo_snippet() {
    let uri = "file:///broken.kayo";
    let broken_src = "\
pub fn healthy(x: U64) -> U64 {
    x + 1
}

pub fn broken(x: U64 -> {
    x +
}
";

    let mut ws = WorkspaceEngine::new();
    let ws_snap = ws.update_document(uri, broken_src.to_owned());
    let ws_errors = error_diags(&ws_snap.diagnostics);
    assert!(
        !ws_errors.is_empty(),
        "WorkspaceEngine should emit parse error on broken snippet"
    );

    let mut generic = build_generic_engine();
    let gen_diags = generic.update_document(uri, broken_src.to_owned());
    let gen_errors = error_diags(&gen_diags);
    assert!(
        !gen_errors.is_empty(),
        "GenericDslEngine should emit CPCT+ parse diagnostic without panicking"
    );
    assert!(
        gen_errors.iter().any(|d| d.code.as_deref() == Some("parse-error")
            || d.hint.as_deref().is_some_and(|h| h.contains("CPCT+"))),
        "expected CPCT+ parse diagnostic, got: {gen_errors:?}"
    );
    for d in &gen_errors {
        assert_range_in_bounds(broken_src, d.range, "CPCT+ broken snippet");
    }
}

#[test]
fn kayo_spec_tools_kayo_ide_handler_matches_ide_parity() {
    let spec_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec");
    let handlers = kayo_lang_eval::lang::tool_registry::discover_project_tools(&spec_dir, None)
        .expect("discover [tools] in semantics/kayo-lang/spec");
    let kayo_ide = kayo_lang_eval::lang::tool_registry::select_handler_for_effect(
        &handlers, "IdeCore", None,
    )
    .expect("select IdeCore handler KayoIde");
    assert_eq!(kayo_ide.info.tool, "ide");
    assert_eq!(kayo_ide.info.handler, "KayoIde");
    assert!(kayo_ide.info.stateless);
    assert!(kayo_ide.implements_effect("IdeHoverProvider"));

    let synth = |rule: &str| {
        kayo_ide
            .info
            .rules
            .iter()
            .find(|r| r.name == rule)
            .and_then(|r| r.synthetic_fn.clone())
            .unwrap_or_else(|| panic!("missing synthetic_fn for KayoIde::{rule}"))
    };
    let ide_spec = kayo_lang_core::lang::manifest::IdeManifestSpec {
        grammar: Some("KayoLang".to_owned()),
        extensions: vec!["kayo".to_owned()],
        diag: Some(synth("diag")),
        symbols: Some(synth("symbols")),
        refs: Some(synth("refs")),
        hover: Some(synth("hover")),
    };
    let grammar = kayo_ide
        .core
        .grammars
        .iter()
        .find(|g| g.name == "KayoLang")
        .cloned()
        .expect("KayoLang grammar in tool core");
    let provider = CoreEvalIdeProvider::new(
        Arc::clone(&kayo_ide.core),
        Some(ide_spec),
        "kayo-lang-spec".to_owned(),
    );
    let mut generic = GenericDslEngine::with_providers(Some(grammar), Some(Arc::new(provider)), None);

    let uri = "file:///tools_parity.kayo";
    let src = "\
pub fn helper(a: U64, b: U64) -> U64 {
    a + b
}

pub fn caller(x: U64) -> U64 {
    helper(x, 1)
}
";
    let diags = generic.update_document(uri, src.to_owned());
    assert!(error_diags(&diags).is_empty(), "unexpected errors: {diags:?}");
    let syms: Vec<(&str, &str)> = generic
        .document_symbols(uri)
        .into_iter()
        .map(|s| (Box::leak(s.name.into_boxed_str()) as &str, Box::leak(s.kind.into_boxed_str()) as &str))
        .collect();
    assert_eq!(syms, vec![("helper", "fn"), ("caller", "fn")]);
    let def = generic
        .goto_definition(uri, 6, 6)
        .expect("goto_definition via KayoIde");
    assert_eq!(def.name, "helper");
    let hov = generic.hover(uri, 6, 6).expect("hover via KayoIde");
    assert!(hov.markdown.contains("fn helper"), "{}", hov.markdown);
}

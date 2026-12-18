#![forbid(unsafe_code)]
//! `kayo-lang` semantics compiler, static checker, sealed Core-IR, sibling backends
//! (`NativeLayer`, `SymbolicLayer`, `LeanLayer`, `ToolingLayer`), Wasm Component builder,
//! anti-shortcut hill-climbing harness, and browser-safe JSON playground facade.

pub mod browser;
pub mod lang;

pub use browser::{
    BROWSER_DEFAULT_MAX_POLLS, BROWSER_DEFAULT_MAX_STEPS, BrowserCheckReport, BrowserRunReport,
    check_kayo_source_json, run_kayo_snippet_json, run_kayo_snippet_json_with_budget,
};
pub use lang::{
    CompiledSpec, DIAGNOSTIC_CATALOG, DiagnosticCategory, DiagnosticContext, DiagnosticDoc,
    DiagnosticLabel, DiagnosticPhase, EmitReport, LangError, Span, StructuredDiagnostic,
    all_diagnostics, build_spec_component_bytes, compile_path, compile_project_or_path,
    compile_spec, elaborate_spec, emit_editor_bundles_for_path, emit_spec_path_to_dir,
    emit_wit_for_path, eval_spec, lookup_diagnostic, render_lang_error, static_refusal_codes,
    suggest_similar_codes,
};

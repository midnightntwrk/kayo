#![forbid(unsafe_code)]
//! Unified facade over the acyclic `kayo-lang` crate stack (`kayo-lang-core`, `kayo-lang-eval`,
//! `kayo-lang-verify`, `kayo-lang-flow`) plus the browser-safe JSON playground facade.

pub use kayo_browser as browser;
/// Re-exported `kayo-lang` modules across core, eval, verify, and flow layers.
pub mod lang {
    pub use kayo_lang_flow::lang::*;
}

pub use browser::{
    BROWSER_DEFAULT_MAX_POLLS, BROWSER_DEFAULT_MAX_STEPS, BrowserCheckReport, BrowserRunReport,
    check_kayo_source_json, run_kayo_snippet_json, run_kayo_snippet_json_with_budget,
};
pub use lang::{
    CompiledSpec, DIAGNOSTIC_CATALOG, DiagnosticCategory, DiagnosticContext, DiagnosticDoc,
    DiagnosticLabel, DiagnosticPhase, EmitReport, LangError, Span, StructuredDiagnostic,
    all_diagnostics, build_spec_component_bytes, compile_path, compile_project_or_path,
    compile_spec, elaborate_project_or_path, elaborate_project_or_path_for_check, elaborate_spec,
    emit_editor_bundles_for_path, emit_spec_path_to_dir, emit_wit_for_path, eval_spec,
    lookup_diagnostic, lookup_diagnostic_family, render_lang_error, static_refusal_codes,
    suggest_similar_codes,
};

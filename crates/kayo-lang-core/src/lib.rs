#![forbid(unsafe_code)]
//! Pure, Z3-free, hook-free `kayo-lang` frontend, static checker, sealed Core-IR, CST/formatter,
//! IDE engine, pure SMT plan, value domain, and constant-evaluation kernel.

pub mod lang;

pub use lang::{
    DIAGNOSTIC_CATALOG, DiagnosticCategory, DiagnosticContext, DiagnosticDoc, DiagnosticLabel,
    DiagnosticPhase, LangError, Span, StructuredDiagnostic, all_diagnostics,
    elaborate_project_or_path, elaborate_project_or_path_for_check, elaborate_spec,
    lookup_diagnostic, lookup_diagnostic_family, render_lang_error, static_refusal_codes,
    suggest_similar_codes,
};

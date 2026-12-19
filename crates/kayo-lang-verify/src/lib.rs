#![forbid(unsafe_code)]
//! Sibling code-generation backends (`NativeLayer`, `SymbolicLayer`, `LeanLayer`, `ToolingLayer`),
//! Z3 prover, multi-leg comparison oracle, mutation engine, and `DepSet` CAS.

pub mod lang;

pub use lang::{
    CompiledSpec, EmitReport, build_spec_component_bytes, compile_path, compile_project_or_path,
    compile_spec, emit_editor_bundles_for_path, emit_spec_path_to_dir, emit_spec_source_to_dir,
    emit_wit_for_path,
};

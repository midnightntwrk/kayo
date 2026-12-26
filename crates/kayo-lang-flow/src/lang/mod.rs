#![forbid(unsafe_code)]
//! Flow orchestration, external vector/oracle drivers, Core-IR dump, and lighthouse audit engine
//! built atop [`kayo_lang_core`], [`kayo_lang_eval`], and [`kayo_lang_verify`].

pub use kayo_lang_core::lang::*;
pub use kayo_lang_eval::lang::{core_eval, eval_spec, ide, ide_contract, ide_provider, project};
pub use kayo_lang_fmt as fmt;
pub use kayo_smt_ir as smt_ir;
pub use kayo_lang_verify::lang::{
    CompiledSpec, EmitReport, backend, build_spec_component_bytes, cache, campaign, compare,
    compile_path, compile_project_or_path, compile_spec, depset, emit_editor_bundles_for_path,
    emit_spec_path_to_dir, emit_spec_source_to_dir, emit_wit_for_path, hillclimb, ide_native,
    ide_verify, ide_wasm, prove, write_backend_files,
};

pub mod audit;
pub mod core_dump;
pub mod flow;

struct Profile<'a> {
    label: &'a str,
    start: std::time::Instant,
}

impl<'a> Profile<'a> {
    fn start(label: &'a str) -> Self {
        Self {
            label,
            start: std::time::Instant::now(),
        }
    }
}

impl Drop for Profile<'_> {
    fn drop(&mut self) {
        if kayo_process::env_config::profile_enabled() {
            eprintln!(
                "profile {} {}",
                self.label,
                self.start.elapsed().as_micros()
            );
        }
    }
}

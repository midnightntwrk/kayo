#![forbid(unsafe_code)]
//! Independent-decoder vector adapters (`wasm`, `mir`, `evm`) ejected out of `kayo-lang-flow`.
//!
//! Each adapter decodes external test vectors using an independent toolchain (`wast`/`wasmparser`,
//! `rustc`, JSON state-test schema) strictly disjoint from the `.kayo` specification under test,
//! and fails closed when a required oracle feature (e.g. `wasmtime` via `wasm-hooks`) is absent.

pub mod evm_driver;
pub mod mir_driver;
mod wasm_component;
pub mod wasm_driver;

use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::flow::{
    PreparedVector, VectorDriver, register_vector_driver,
};
use kayo_lang_verify::lang::adapter_proto::{ActionPayload, AdapterEndpoint, AdapterServer};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::path::Path;
use std::sync::{Arc, Once};

fn from_json<T: DeserializeOwned>(value: &Value) -> Result<T, String> {
    T::deserialize(value).map_err(|e| e.to_string())
}

fn to_json(value: &impl Serialize) -> Result<Value, String> {
    serde_json::to_value(value).map_err(|e| e.to_string())
}

fn unknown_action(action: &ActionPayload) -> String {
    format!("unknown action `{}` with {} inputs", action.rule, action.inputs.len())
}

/// Creates the `kayo-adapter/1` endpoint of a built-in adapter (`"wasm"`, `"mir"`, `"evm"`).
#[must_use]
pub fn builtin_adapter_endpoint(name: &str) -> Option<Box<dyn AdapterEndpoint>> {
    Some(match name {
        "wasm" => Box::new(AdapterServer::new(wasm_driver::WasmStepAdapter)),
        "mir" => Box::new(AdapterServer::new(mir_driver::MirStepAdapter)),
        "evm" => Box::new(AdapterServer::new(evm_driver::EvmStepAdapter)),
        _ => return None,
    })
}

struct WasmAdapter;

impl VectorDriver for WasmAdapter {
    fn prepare_vectors(
        &self,
        id: &str,
        vec_path: &Path,
        oracle_kind: &str,
    ) -> Result<Vec<PreparedVector>, LangError> {
        wasm_driver::prepare_wast_vectors(id, vec_path, oracle_kind == "wasmtime")
    }

    fn project_outcome(&self, out: &CanonicalOutcome) -> String {
        wasm_driver::project_wasm_outcome(out)
    }
}

struct MirAdapter;

impl VectorDriver for MirAdapter {
    fn prepare_vectors(
        &self,
        id: &str,
        vec_path: &Path,
        oracle_kind: &str,
    ) -> Result<Vec<PreparedVector>, LangError> {
        mir_driver::prepare_mir_vectors(id, vec_path, oracle_kind == "rustc")
    }

    fn project_outcome(&self, out: &CanonicalOutcome) -> String {
        mir_driver::project_mir_outcome(out)
    }
}

struct EvmAdapter;

impl VectorDriver for EvmAdapter {
    fn prepare_vectors(
        &self,
        id: &str,
        vec_path: &Path,
        _oracle_kind: &str,
    ) -> Result<Vec<PreparedVector>, LangError> {
        evm_driver::prepare_evm_json_vectors(id, vec_path)
    }

    fn project_outcome(&self, out: &CanonicalOutcome) -> String {
        evm_driver::project_evm_outcome(out)
    }
}

/// Registers the built-in independent-decoder adapters (`"wasm"`, `"mir"`, `"evm"`) into
/// `kayo-lang-flow`'s [`VectorDriver`] registry (idempotent).
pub fn register_builtin_adapters() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        register_vector_driver("wasm", Arc::new(WasmAdapter));
        register_vector_driver("mir", Arc::new(MirAdapter));
        register_vector_driver("evm", Arc::new(EvmAdapter));
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_flow::lang::flow::lookup_vector_driver;
    use std::path::PathBuf;

    #[test]
    fn registers_all_three_independent_adapters() {
        register_builtin_adapters();
        for name in ["wasm", "mir", "evm"] {
            assert!(
                lookup_vector_driver(name).is_some(),
                "adapter `{name}` must be registered"
            );
            assert!(builtin_adapter_endpoint(name).is_some(), "{name}");
        }
        assert!(builtin_adapter_endpoint("command").is_none());
    }

    #[test]
    fn wasm_adapter_fails_closed_without_wasmtime_feature() {
        let dir = tempfile::tempdir().expect("tempdir");
        let wast = dir.path().join("id.wast");
        std::fs::write(
            &wast,
            "(module (func (export \"id\") (param i32) (result i32) local.get 0))\n(assert_return (invoke \"id\" (i32.const 7)) (i32.const 7))\n",
        )
        .expect("write wast");
        let res = wasm_driver::prepare_wast_vectors("id", &wast, true);
        if kayo_hooks::wasm_components_enabled() {
            let vecs = res.expect("wasmtime oracle enabled");
            assert_eq!(vecs.len(), 1);
            assert_eq!(vecs[0].oracle_outcome.as_deref(), Some("ok:[i32(7)]"));
        } else {
            let err = res.expect_err("must hard-fail when wasmtime feature is absent");
            assert!(
                err.to_string().contains("wasm-hooks"),
                "expected clear feature error, got: {err}"
            );
        }
    }

    #[test]
    fn external_evm_and_wasm_vectors_decode_independently() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let evm_vec = repo_root.join("semantics/evm/vectors/add_and_sstore.json");
        if evm_vec.is_file() {
            let vecs = evm_driver::prepare_evm_json_vectors("evm_canary", &evm_vec)
                .expect("decode external evm vector");
            assert!(!vecs.is_empty());
        }
        let wasm_vec = repo_root.join("semantics/wasm/vectors");
        if wasm_vec.is_dir()
            && let Some(first_wast) = std::fs::read_dir(&wasm_vec)
                .ok()
                .into_iter()
                .flatten()
                .flatten()
                .map(|e| e.path())
                .find(|p| p.extension().and_then(|s| s.to_str()) == Some("wast"))
        {
            let vecs = wasm_driver::prepare_wast_vectors("wasm_canary", &first_wast, false)
                .expect("decode external wasm vector");
            assert!(!vecs.is_empty());
        }
    }
}

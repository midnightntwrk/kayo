#![forbid(unsafe_code)]
//! Pluggable independent-decoder vector driver registry and external JSONL/WIT command adapter.
//!
//! Domain-specific vector decoders (`wasm`, `mir`, `evm`) live outside `kayo-lang-flow` in
//! independent adapter crates (or external WIT/JSONL subprocesses via `driver = "command"`) so
//! vector decoders remain strictly disjoint from the specifications under test.

use crate::lang::compare::CanonicalOutcome;
use crate::lang::flow::{PreparedVector, VectorProjection};
use crate::lang::span::LangError;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::io::{BufRead as _, BufReader, Write as _};
use std::path::Path;
use std::sync::{Arc, OnceLock, RwLock};

/// Independent vector decoder + outcome projector for a `FLOW.toml` `[spec] driver = "<name>"`.
pub trait VectorDriver: Send + Sync {
    /// Decodes `vec_path` into runnable [`PreparedVector`] entries for `id`.
    ///
    /// Implementations MUST fail closed when a required oracle feature (such as `wasmtime`) is
    /// requested via `oracle_kind` but unavailable in the current build.
    ///
    /// # Errors
    /// Returns [`LangError`] on I/O, vector decode, or unavailable-oracle errors.
    fn prepare_vectors(
        &self,
        id: &str,
        vec_path: &Path,
        oracle_kind: &str,
    ) -> Result<Vec<PreparedVector>, LangError>;

    /// Projects a canonical `kayo-lang` outcome into the driver's oracle comparison space.
    fn project_outcome(&self, out: &CanonicalOutcome) -> String;
}

static VECTOR_DRIVERS: OnceLock<RwLock<BTreeMap<&'static str, Arc<dyn VectorDriver>>>> =
    OnceLock::new();

fn registry() -> &'static RwLock<BTreeMap<&'static str, Arc<dyn VectorDriver>>> {
    VECTOR_DRIVERS.get_or_init(|| RwLock::new(BTreeMap::new()))
}

/// Registers an independent [`VectorDriver`] under `name` (e.g. `"wasm"`, `"mir"`, `"evm"`).
pub fn register_vector_driver(name: &'static str, driver: Arc<dyn VectorDriver>) {
    if let Ok(mut map) = registry().write() {
        map.insert(name, driver);
    }
}

/// Looks up a previously registered [`VectorDriver`] by `name`.
#[must_use]
pub fn lookup_vector_driver(name: &str) -> Option<Arc<dyn VectorDriver>> {
    registry()
        .read()
        .ok()
        .and_then(|map| map.get(name).cloned())
}

#[derive(Debug, Deserialize)]
struct CommandDriverResponse {
    vectors: Vec<CommandDriverVector>,
}

#[derive(Debug, Deserialize)]
struct CommandDriverVector {
    id: String,
    #[serde(default)]
    kayo_test_src: String,
    test_name: String,
    #[serde(default)]
    oracle_outcome: Option<String>,
    #[serde(default)]
    pinned_expect: Option<String>,
    #[serde(default)]
    projection: Option<String>,
}

/// Invokes an external JSONL/WIT vector-decoder command (`driver = "command"`, `driver_cmd = [...]`)
/// to decode `vec_path` disjoint from the spec under test.
///
/// Protocol:
/// - Writes one JSON line: `{"action":"prepare","id":...,"file":...,"oracle":...}\n`
/// - Reads one JSON line: `{"vectors":[{"id":...,"kayo_test_src":...,"test_name":...,"oracle_outcome":...}]}\n`
///
/// # Errors
/// Returns [`LangError`] on missing `driver_cmd`, spawn/I/O error, non-zero exit, or invalid JSON.
pub fn prepare_command_vectors(
    cmd: &[String],
    id: &str,
    vec_path: &Path,
    oracle_kind: &str,
) -> Result<Vec<PreparedVector>, LangError> {
    let (program, args) = cmd.split_first().ok_or_else(|| LangError::Backend {
        backend: "flow-adapter",
        detail: "driver = \"command\" requires non-empty `[spec] driver_cmd = [...]`".to_owned(),
    })?;
    let mut child =
        kayo_process::StreamingChild::spawn(&kayo_process::ProcessSpec::new(program).args(args))
            .map_err(|e| LangError::Backend {
                backend: "flow-adapter",
                detail: format!("spawn driver_cmd `{program}` failed: {e}"),
            })?;
    if let Some(mut stdin) = child.take_stdin() {
        let req = serde_json::json!({
            "action": "prepare",
            "id": id,
            "file": vec_path.display().to_string(),
            "oracle": oracle_kind,
        });
        let line = serde_json::to_string(&req).map_err(|e| LangError::Backend {
            backend: "flow-adapter",
            detail: e.to_string(),
        })?;
        writeln!(stdin, "{line}").map_err(|e| LangError::Backend {
            backend: "flow-adapter",
            detail: e.to_string(),
        })?;
    }
    let stdout = child.take_stdout().ok_or_else(|| LangError::Backend {
        backend: "flow-adapter",
        detail: format!("driver_cmd `{program}` missing stdout pipe"),
    })?;
    let mut reader = BufReader::new(stdout);
    let mut resp_line = String::new();
    reader
        .read_line(&mut resp_line)
        .map_err(|e| LangError::Backend {
            backend: "flow-adapter",
            detail: format!("read driver_cmd `{program}` stdout failed: {e}"),
        })?;
    let status = child.wait().map_err(|e| LangError::Backend {
        backend: "flow-adapter",
        detail: format!("wait driver_cmd `{program}` failed: {e}"),
    })?;
    if !status.success() {
        return Err(LangError::Backend {
            backend: "flow-adapter",
            detail: format!("driver_cmd `{program}` exited with {status}"),
        });
    }
    let parsed: CommandDriverResponse =
        serde_json::from_str(resp_line.trim()).map_err(|e| LangError::Backend {
            backend: "flow-adapter",
            detail: format!("invalid driver_cmd JSON response: {e}"),
        })?;
    Ok(parsed
        .vectors
        .into_iter()
        .map(|v| {
            let projection = match v.projection.as_deref() {
                Some("source") => VectorProjection::SourceOutcome,
                _ => VectorProjection::Raw,
            };
            PreparedVector {
                id: v.id,
                kayo_test_src: v.kayo_test_src,
                test_name: v.test_name,
                oracle_outcome: v.oracle_outcome,
                oracle_phase: None,
                pinned_expect: v.pinned_expect,
                projection,
            }
        })
        .collect())
}

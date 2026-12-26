#![forbid(unsafe_code)]
//! Pluggable independent-decoder vector driver registry.
//!
//! Domain-specific vector decoders live outside `kayo-lang-flow` in external crates so
//! vector decoders remain strictly disjoint from the specifications under test.

use crate::lang::compare::CanonicalOutcome;
use crate::lang::flow::PreparedVector;
use crate::lang::span::LangError;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, OnceLock, RwLock};

/// Independent vector decoder + outcome projector for a `hillclimb.toml` `[spec] driver = "<name>"`.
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

/// Registers an independent [`VectorDriver`] under `name`.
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

/// Driver names handled inside `kayo-lang-flow` without the [`VectorDriver`] registry.
pub const INLINE_VECTOR_DRIVERS: [&str; 2] = ["kayo-tests", "source"];

/// Fail-closed resolution of a non-inline `[spec] driver` name to its registered [`VectorDriver`].
///
/// # Errors
/// Returns [`LangError::Backend`] when `name` is not registered.
pub fn resolve_vector_driver(name: &str) -> Result<Arc<dyn VectorDriver>, LangError> {
    lookup_vector_driver(name).ok_or_else(|| LangError::Backend {
        backend: "flow",
        detail: unregistered_driver_detail(name),
    })
}

/// Fail-closed check that a `[spec] driver` name is inline or registered.
///
/// # Errors
/// Returns [`LangError::Backend`] when `name` is neither inline nor registered.
pub fn ensure_vector_driver_available(name: &str) -> Result<(), LangError> {
    if INLINE_VECTOR_DRIVERS.contains(&name) {
        return Ok(());
    }
    resolve_vector_driver(name).map(|_| ())
}

fn unregistered_driver_detail(name: &str) -> String {
    format!(
        "vector driver `{name}` is not registered (inline drivers: {}; or register a custom VectorDriver)",
        INLINE_VECTOR_DRIVERS.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::{
        INLINE_VECTOR_DRIVERS, ensure_vector_driver_available, resolve_vector_driver,
    };

    #[test]
    fn unregistered_vector_driver_fails_closed() {
        let Err(err) = resolve_vector_driver("custom-missing") else {
            panic!("unknown driver must fail");
        };
        assert!(
            err.to_string()
                .contains("vector driver `custom-missing` is not registered"),
            "got: {err}"
        );
        assert!(ensure_vector_driver_available("custom-missing").is_err());
        for name in INLINE_VECTOR_DRIVERS {
            assert!(ensure_vector_driver_available(name).is_ok());
        }
    }

    #[test]
    fn prepare_kayo_flow_rejects_unregistered_adapter_before_loading_vectors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let manifest = dir.path().join("FLOW.toml");
        std::fs::write(
            &manifest,
            "[spec]\nentry = \"missing.kayo\"\ndriver = \"custom-missing\"\n\n[[case]]\nid = \"v1\"\nfile = \"v1.json\"\n",
        )
        .expect("write FLOW.toml");
        let Err(err) = crate::lang::flow::prepare_kayo_flow(&manifest, None) else {
            panic!("unregistered adapter must fail closed");
        };
        assert!(
            err.to_string()
                .contains("vector driver `custom-missing` is not registered"),
            "got: {err}"
        );
    }
}

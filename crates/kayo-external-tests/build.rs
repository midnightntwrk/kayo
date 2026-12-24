//! Sets `external_semantics` when held-out specifications are available.

use std::path::Path;

fn main() {
    println!("cargo::rustc-check-cfg=cfg(external_semantics)");
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-env-changed=KAYO_EXTERNAL_SEMANTICS_DIR");
    let configured = kayo_process::env_config::external_semantics_dir();
    let available = configured.is_some();
    let root = configured.unwrap_or_else(|| {
        let sibling = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../semantics");
        println!("cargo::rerun-if-changed={}", sibling.display());
        sibling
    });
    if available || root.is_dir() {
        println!("cargo::rustc-cfg=external_semantics");
    }
    println!("cargo::rustc-env=EXTERNAL_SEMANTICS_ROOT={}", root.display());
}

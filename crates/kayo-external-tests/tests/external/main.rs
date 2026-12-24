//! Checks of Kayo against held-out specifications that are not part of this repository.

mod all_legs;
mod conformance;
mod lean_proofs;

use std::path::{Path, PathBuf};

fn external_spec(rel: &str) -> PathBuf {
    let path = Path::new(env!("EXTERNAL_SEMANTICS_ROOT")).join(rel);
    assert!(
        path.exists(),
        "held-out specification `{}` does not exist",
        path.display()
    );
    path
}

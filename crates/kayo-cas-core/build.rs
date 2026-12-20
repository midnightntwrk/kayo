//! Computes ONE deterministic workspace-wide `BLAKE3` build fingerprint over all `crates/*/src`,
//! embedded Lean prelude sources, `Cargo.toml`, `Cargo.lock`, target triple, profile, and `rustc -vV`.

use std::fs;
use std::path::{Path, PathBuf};

mod prelude_inputs;

const DOMAIN: &[u8] = b"kayo-cas-core:v1:workspace-build-fingerprint\0";

fn main() {
    let manifest_dir = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR set by Cargo"),
    );
    let workspace_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .unwrap_or(&manifest_dir)
        .to_path_buf();

    let crates_dir = workspace_root.join("crates");
    println!("cargo:rerun-if-changed={}", crates_dir.display());
    println!("cargo:rerun-if-env-changed=KAYO_GIT_REV");
    println!("cargo:rerun-if-env-changed=RUSTFLAGS");

    let mut files = Vec::new();
    for root_file in ["Cargo.toml", "Cargo.lock"] {
        let path = workspace_root.join(root_file);
        if path.is_file() {
            println!("cargo:rerun-if-changed={}", path.display());
            files.push((root_file.to_owned(), path));
        }
    }

    if let Ok(entries) = fs::read_dir(&crates_dir) {
        let mut crate_dirs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        crate_dirs.sort();
        for crate_dir in crate_dirs {
            let cargo_toml = crate_dir.join("Cargo.toml");
            if cargo_toml.is_file() {
                println!("cargo:rerun-if-changed={}", cargo_toml.display());
                if let Ok(rel) = cargo_toml.strip_prefix(&workspace_root) {
                    files.push((rel.to_string_lossy().replace('\\', "/"), cargo_toml));
                }
            }
            let src_dir = crate_dir.join("src");
            if src_dir.is_dir() {
                collect_src_files(&workspace_root, &src_dir, &mut files);
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned());
    #[expect(
        clippy::disallowed_types,
        reason = "leaf build script probes rustc -vV without depending on kayo-process"
    )]
    let rustc_vv = std::process::Command::new(&rustc)
        .arg("-vV")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .unwrap_or_default();
    let target = std::env::var("TARGET").unwrap_or_default();
    let profile = std::env::var("PROFILE").unwrap_or_default();

    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN);
    update_len_prefixed(&mut hasher, target.as_bytes());
    update_len_prefixed(&mut hasher, profile.as_bytes());
    update_len_prefixed(&mut hasher, rustc_vv.as_bytes());
    for (rel, path) in &files {
        update_len_prefixed(&mut hasher, rel.as_bytes());
        if let Ok(bytes) = fs::read(path) {
            update_len_prefixed(&mut hasher, &bytes);
        }
    }
    prelude_inputs::hash_prelude(&mut hasher, &workspace_root);
    let digest = hasher.finalize().to_hex().to_string();
    let rustc_single_line = rustc_vv.replace('\n', " | ");
    println!("cargo:rustc-env=KAYO_WORKSPACE_BUILD_FINGERPRINT={digest}");
    println!("cargo:rustc-env=KAYO_RUSTC_VERSION_VERBOSE={rustc_single_line}");
}

fn collect_src_files(workspace_root: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) {
    println!("cargo:rerun-if-changed={}", dir.display());
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_src_files(workspace_root, &path, out);
        } else if path.is_file() {
            println!("cargo:rerun-if-changed={}", path.display());
            if let Ok(rel) = path.strip_prefix(workspace_root) {
                out.push((rel.to_string_lossy().replace('\\', "/"), path));
            }
        }
    }
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

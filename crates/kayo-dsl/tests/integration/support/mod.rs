pub use kayo_lang_verify::lang::selftest_frontend as seeded;

use kayo_process::ProcessSpec;
use std::{
    path::{Path, PathBuf},
    sync::OnceLock,
};

pub const TIER_BC_CASES: [&str; 4] = [
    "guard-eval-and-backtracking",
    "guard-params-left-rec-and-depth",
    "guard-ebnf-order-and-skip-parity",
    "guard-tokens-word-boundary-and-scale",
];

pub fn cargo() -> ProcessSpec {
    ProcessSpec::new("cargo").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

pub fn cli() -> &'static Path {
    static CLI: OnceLock<PathBuf> = OnceLock::new();
    CLI.get_or_init(|| {
        let build = cargo()
            .args(["build", "-p", "kayo-cli", "--message-format=json"])
            .run()
            .expect("launch cargo");
        let stdout = build.stdout_lossy();
        assert!(build.success(), "{stdout}{}", build.stderr_lossy());
        stdout
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|message| message["target"]["name"] == "kayo")
            .find_map(|message| message["executable"].as_str().map(PathBuf::from))
            .expect("kayo executable")
    })
}

#[cfg(unix)]
#[test]
fn cargo_runs_the_pinned_rustc_in_every_directory() {
    use std::os::unix::fs::PermissionsExt as _;

    let plugin = tempfile::tempdir().expect("plugin directory");
    let script = plugin.path().join("cargo-foreign-rustc");
    std::fs::write(&script, "#!/bin/sh\ncd / && exec rustc --version\n").expect("write plugin");
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let path = kayo_process::env_config::path_env().expect("PATH");
    let path = std::env::join_paths(
        std::env::split_paths(&path).chain([plugin.path().to_path_buf()]),
    )
    .expect("join PATH");
    let out = cargo()
        .env_remove("RUSTUP_TOOLCHAIN")
        .env("PATH", path)
        .arg("foreign-rustc")
        .run()
        .expect("launch cargo");
    let version = out.stdout_lossy();
    assert!(out.success(), "{version}{}", out.stderr_lossy());
    let config: toml::Table = include_str!("../../../../../rust-toolchain.toml")
        .parse()
        .expect("rust-toolchain.toml");
    let pinned = config["toolchain"]["channel"].as_str().expect("channel");
    assert_eq!(version.split_whitespace().nth(1), Some(pinned), "{version}");
}

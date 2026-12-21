//! Process-wide resolution of external tool identities (`z3`, `rustc`).
//!
//! Each tool is resolved once per process into a canonical path plus version string, so every
//! spawn site and every cache key observe exactly the same binary.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

/// Environment variable overriding the `z3` executable path.
pub const ENV_Z3_BIN: &str = "KAYO_Z3_BIN";

/// Well-known `z3` install locations probed after `PATH`.
pub const Z3_FALLBACK_PATHS: &[&str] = &[
    "/run/current-system/sw/bin/z3",
    "/nix/var/nix/profiles/default/bin/z3",
    "/nix/var/nix/profiles/common-tools/bin/z3",
    "/usr/local/bin/z3",
    "/usr/bin/z3",
    "/opt/homebrew/bin/z3",
];

const PROBE_TIMEOUT: Duration = Duration::from_secs(15);

/// Canonical `z3` binary path and its `--version` line.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ResolvedZ3 {
    /// Canonicalized executable path (for example a Nix store path).
    pub path: PathBuf,
    /// First trimmed line of `<path> --version`.
    pub version: String,
}

impl ResolvedZ3 {
    /// Returns a human-readable cache label `"<version> @ <path>"`.
    #[must_use]
    pub fn cache_label(&self) -> String {
        format!("{} @ {}", self.version, self.path.display())
    }

    /// Returns the length-prefixed `path ‖ version` identity bytes folded into cache keys.
    #[must_use]
    pub fn identity_bytes(&self) -> Vec<u8> {
        let path = self.path.as_os_str().as_encoded_bytes();
        let mut out = Vec::with_capacity(16 + path.len() + self.version.len());
        out.extend_from_slice(&(path.len() as u64).to_le_bytes());
        out.extend_from_slice(path);
        out.extend_from_slice(&(self.version.len() as u64).to_le_bytes());
        out.extend_from_slice(self.version.as_bytes());
        out
    }
}

/// Canonical `rustc` binary path and its full `-vV` output.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ResolvedRustc {
    /// Canonicalized executable path.
    pub path: PathBuf,
    /// Full trimmed `rustc -vV` stdout.
    pub version_verbose: String,
}

/// Returns the process-wide resolved `z3`, or `None` when no working binary is found.
#[must_use]
pub fn resolved_z3() -> Option<&'static ResolvedZ3> {
    static RESOLVED: OnceLock<Option<ResolvedZ3>> = OnceLock::new();
    RESOLVED.get_or_init(resolve_z3_uncached).as_ref()
}

/// Returns the process-wide resolved `rustc`, or `None` when no working binary is found.
#[must_use]
pub fn resolved_rustc() -> Option<&'static ResolvedRustc> {
    static RESOLVED: OnceLock<Option<ResolvedRustc>> = OnceLock::new();
    RESOLVED.get_or_init(resolve_rustc_uncached).as_ref()
}

/// Locates a `z3` executable: `env_override` first, then each `path_env` entry, then `fallbacks`.
#[must_use]
pub fn discover_z3_with(
    env_override: Option<&OsStr>,
    path_env: Option<&OsStr>,
    fallbacks: &[&Path],
) -> Option<PathBuf> {
    if let Some(override_val) = env_override
        && !override_val.is_empty()
    {
        let candidate = PathBuf::from(override_val);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    let binary_name = if cfg!(windows) { "z3.exe" } else { "z3" };
    if let Some(found) = find_on_path(path_env, binary_name) {
        return Some(found);
    }
    fallbacks
        .iter()
        .find(|fallback| is_executable_file(fallback))
        .map(|fallback| fallback.to_path_buf())
}

fn find_on_path(path_env: Option<&OsStr>, binary_name: &str) -> Option<PathBuf> {
    std::env::split_paths(path_env?)
        .filter(|dir| !dir.as_os_str().is_empty())
        .map(|dir| dir.join(binary_name))
        .find(|candidate| is_executable_file(candidate))
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(metadata) = std::fs::metadata(path) else {
        return false;
    };
    if !metadata.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn probe_stdout(path: &Path, arg: &str) -> Option<String> {
    let out = crate::run(
        &crate::ProcessSpec::new(path)
            .arg(arg)
            .timeout(PROBE_TIMEOUT)
            .without_concurrency_limit(),
    )
    .ok()?;
    if !out.success() {
        return None;
    }
    String::from_utf8(out.stdout).ok()
}

fn safe_canonicalize_exe(found: PathBuf) -> PathBuf {
    let Ok(canon) = std::fs::canonicalize(&found) else {
        return found;
    };
    if canon.file_name() == found.file_name() {
        canon
    } else {
        // Preserve multicall proxy symlinks (for example `rustc -> rustup`) so argv[0] dispatches properly.
        found
    }
}

fn resolve_z3_uncached() -> Option<ResolvedZ3> {
    if cfg!(target_arch = "wasm32") {
        return None;
    }
    let env_override = std::env::var_os(ENV_Z3_BIN);
    let path_env = std::env::var_os("PATH");
    let home_fallback =
        std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".nix-profile/bin/z3"));
    let mut fallbacks: Vec<&Path> = Z3_FALLBACK_PATHS.iter().map(Path::new).collect();
    if let Some(home_path) = &home_fallback {
        fallbacks.push(home_path.as_path());
    }
    let found = discover_z3_with(env_override.as_deref(), path_env.as_deref(), &fallbacks)?;
    let path = safe_canonicalize_exe(found);
    let text = probe_stdout(&path, "--version")?;
    let version = text.lines().next()?.trim();
    (!version.is_empty()).then(|| ResolvedZ3 {
        path,
        version: version.to_owned(),
    })
}

fn resolve_rustc_uncached() -> Option<ResolvedRustc> {
    if cfg!(target_arch = "wasm32") {
        return None;
    }
    let binary_name = if cfg!(windows) { "rustc.exe" } else { "rustc" };
    let found = find_on_path(std::env::var_os("PATH").as_deref(), binary_name)?;
    let path = safe_canonicalize_exe(found);
    let text = probe_stdout(&path, "-vV")?;
    let version_verbose = text.trim();
    (!version_verbose.is_empty()).then(|| ResolvedRustc {
        path,
        version_verbose: version_verbose.to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{ResolvedZ3, discover_z3_with, resolved_rustc, resolved_z3};

    #[test]
    fn discover_z3_helper_prioritizes_env_then_path_then_fallbacks() {
        let current_exe = std::env::current_exe().expect("current test executable");
        let found_env = discover_z3_with(Some(current_exe.as_os_str()), None, &[]);
        assert_eq!(found_env.as_deref(), Some(current_exe.as_path()));

        let found_fallback = discover_z3_with(
            Some(std::ffi::OsStr::new("/definitely/missing/z3")),
            Some(std::ffi::OsStr::new("/definitely/missing/bin")),
            &[current_exe.as_path()],
        );
        assert_eq!(found_fallback.as_deref(), Some(current_exe.as_path()));

        let missing = discover_z3_with(
            None,
            Some(std::ffi::OsStr::new("/definitely/missing/bin")),
            &[Path::new("/definitely/missing/z3")],
        );
        assert_eq!(missing, None);
    }

    #[test]
    fn resolved_tools_are_process_singletons() {
        assert_eq!(
            resolved_z3().map(std::ptr::from_ref),
            resolved_z3().map(std::ptr::from_ref)
        );
        assert_eq!(
            resolved_rustc().map(std::ptr::from_ref),
            resolved_rustc().map(std::ptr::from_ref)
        );
    }

    #[test]
    fn z3_identity_bytes_are_length_prefixed() {
        let a = ResolvedZ3 {
            path: PathBuf::from("/a"),
            version: "bc".to_owned(),
        };
        let b = ResolvedZ3 {
            path: PathBuf::from("/ab"),
            version: "c".to_owned(),
        };
        assert_ne!(a.identity_bytes(), b.identity_bytes());
        assert_eq!(a.cache_label(), "bc @ /a");
    }
}

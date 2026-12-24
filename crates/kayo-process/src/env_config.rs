//! Typed accessors for the runtime environment variables read by Kayo crates.
//!
//! Clippy bans `std::env::var` and `std::env::var_os` elsewhere, so a variable that affects a cache
//! key is visible in this file.
//! Every accessor reads the process environment on each call.
#![expect(
    clippy::disallowed_methods,
    reason = "this module is the audited reader of environment variables"
)]

use std::ffi::OsString;
use std::path::PathBuf;

/// Environment variable overriding the `z3` executable path.
pub const ENV_Z3_BIN: &str = "KAYO_Z3_BIN";

/// Environment variable that explicitly opts into `lake check/comparator --inadvisably-no-sandbox`
/// for nested Linux sandbox environments where `bwrap` cannot create user namespaces.
pub const KAYO_LEAN_NO_SANDBOX_ENV: &str = "KAYO_LEAN_NO_SANDBOX";

/// Environment variable bounding how many kernel checkers replay one export at the same time.
///
/// The default is the available parallelism, at most one worker per pinned checker.
/// `1` leaves the whole replay to `lake check --paranoid`, which runs its checkers in sequence.
pub const KAYO_LEAN_KERNEL_JOBS_ENV: &str = "KAYO_LEAN_KERNEL_JOBS";

/// Environment variable overriding the default parallel worker thread count when `--workers` is
/// not explicitly specified on the command line.
pub const KAYO_WORKERS_ENV: &str = "KAYO_WORKERS";

fn var(name: &str) -> Option<String> {
    std::env::var(name).ok()
}

fn parsed<T: std::str::FromStr>(name: &str) -> Option<T> {
    var(name)?.parse().ok()
}

fn non_empty_path(name: &str) -> Option<PathBuf> {
    std::env::var_os(name)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

/// `PATH`: executable search path.
#[must_use]
pub fn path_env() -> Option<OsString> {
    std::env::var_os("PATH")
}

/// `HOME`, without the password database fallback of [`std::env::home_dir`].
#[must_use]
pub fn home_dir() -> Option<OsString> {
    std::env::var_os("HOME")
}

/// `XDG_CACHE_HOME`: base directory of per-user caches.
#[must_use]
pub fn xdg_cache_home() -> Option<OsString> {
    std::env::var_os("XDG_CACHE_HOME")
}

/// `KAYO_PROFILE`: whether timings are printed to stderr. Any value enables them.
#[must_use]
pub fn profile_enabled() -> bool {
    std::env::var_os("KAYO_PROFILE").is_some()
}

/// `KAYO_MAX_SUBPROCESSES`: positive bound on concurrent subprocesses.
#[must_use]
pub fn max_subprocesses() -> Option<usize> {
    parsed("KAYO_MAX_SUBPROCESSES").filter(|&max| max > 0)
}

/// [`KAYO_WORKERS_ENV`], unparsed so the caller can report an invalid value.
#[must_use]
pub fn workers() -> Option<String> {
    var(KAYO_WORKERS_ENV)
}

/// `KAYO_SELF_CHECK`: whether internal invariant checks run (`1`, `true` or `yes`).
#[must_use]
pub fn self_check() -> bool {
    var("KAYO_SELF_CHECK").is_some_and(|value| {
        let value = value.trim();
        value == "1" || value.eq_ignore_ascii_case("true") || value.eq_ignore_ascii_case("yes")
    })
}

/// `KAYO_FUZZ_SEED`: decimal or `0x`-prefixed hexadecimal fuzzing seed.
#[must_use]
pub fn fuzz_seed() -> Option<u64> {
    let value = var("KAYO_FUZZ_SEED")?;
    value
        .strip_prefix("0x")
        .map_or_else(|| value.parse(), |hex| u64::from_str_radix(hex, 16))
        .ok()
}

/// [`ENV_Z3_BIN`]: `z3` executable to use before searching `PATH`.
#[must_use]
pub fn z3_bin() -> Option<OsString> {
    std::env::var_os(ENV_Z3_BIN)
}

/// `KAYO_REQUIRE_Z3`: whether tests fail, rather than skip, when `z3` is missing (`1`).
#[must_use]
pub fn require_z3() -> bool {
    var("KAYO_REQUIRE_Z3").as_deref() == Some("1")
}

/// `KAYO_NATIVE_RUNNER_CACHE`: directory of compiled native runners.
#[must_use]
pub fn native_runner_cache() -> Option<OsString> {
    std::env::var_os("KAYO_NATIVE_RUNNER_CACHE")
}

/// `KAYO_KORE_LEAN_TIMEOUT_SECS`: timeout of one `kore-lean` run in seconds.
#[must_use]
pub fn kore_lean_timeout_secs() -> Option<u64> {
    parsed("KAYO_KORE_LEAN_TIMEOUT_SECS")
}

/// `KAYO_KORE_LEAN_JOBS`: number of concurrent `kore-lean` runs.
#[must_use]
pub fn kore_lean_jobs() -> Option<usize> {
    parsed("KAYO_KORE_LEAN_JOBS")
}

/// [`KAYO_LEAN_NO_SANDBOX_ENV`]: whether the Lean sandbox is disabled (`1` or `true`).
#[must_use]
pub fn lean_no_sandbox() -> bool {
    var(KAYO_LEAN_NO_SANDBOX_ENV)
        .is_some_and(|value| value == "1" || value.eq_ignore_ascii_case("true"))
}

/// [`KAYO_LEAN_KERNEL_JOBS_ENV`]: positive number of concurrent kernel checkers.
#[must_use]
pub fn lean_kernel_jobs() -> Option<usize> {
    parsed(KAYO_LEAN_KERNEL_JOBS_ENV).filter(|&jobs| jobs > 0)
}

/// `LEAN_NUM_THREADS`: Lean worker threads, forwarded to checkers unparsed.
#[must_use]
pub fn lean_num_threads() -> Option<OsString> {
    std::env::var_os("LEAN_NUM_THREADS")
}

/// `KAYO_LEAN_LAW_ALIASES`: TOML file mapping law names to Lean aliases.
#[must_use]
pub fn lean_law_aliases() -> Option<PathBuf> {
    std::env::var_os("KAYO_LEAN_LAW_ALIASES").map(PathBuf::from)
}

/// `COMPARATOR_BWRAP`: `bwrap` executable used by the Lean sandbox.
#[must_use]
pub fn comparator_bwrap() -> Option<OsString> {
    std::env::var_os("COMPARATOR_BWRAP")
}

/// `KAYO_EXTERNAL_SEMANTICS_DIR`: checkout of external semantics used by tests.
#[must_use]
pub fn external_semantics_dir() -> Option<PathBuf> {
    std::env::var_os("KAYO_EXTERNAL_SEMANTICS_DIR").map(PathBuf::from)
}

/// Non-empty values of `KAYO_REPO_ROOT` and `KAYO_HOME`, in search order.
#[must_use]
pub fn repo_roots() -> Vec<PathBuf> {
    ["KAYO_REPO_ROOT", "KAYO_HOME"]
        .into_iter()
        .filter_map(non_empty_path)
        .collect()
}

/// Non-empty path in `name`, the override variable that a caller of
/// [`crate::find_repo_resource_for`] chose for one resource.
#[must_use]
pub fn resource_override(name: &str) -> Option<PathBuf> {
    non_empty_path(name)
}

//! Compile once per sealed specification and run cases on persistent workers ([`pool`]).
//! A call is `[entry, arg, ...]` with arguments in the tagged encoding of [`codec`].
//! The envelope `["__limits", call_fuel, call_depth, machine_steps, entry, arg, ...]` evaluates
//! one call under explicit normative limits; a bare call uses [`NormativeLimits::DEFAULT`].

use super::backend::native::schemata::{AlternativeSet, MutantDelta, mutant_delta};
use super::backend::native::{
    emit_coverage_lib, emit_json_runner_lib, emit_runner_lib, native_types,
    pass_owned_args,
    types::{bare_ident, prefixed_ident},
};
use super::compare::{CanonicalOutcome, RefusalPhase, validate_native_lib};
use super::core_eval::NormativeLimits;
use super::core_ir::{
    BuiltinOp, CalleeTarget, CoreGrammar, CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr,
    FnDecl, IntWidth, LawBody, Pat, QueryDecl, TestDecl, WhereClause,
};
use super::coverage::RichCaseCoverage;
use super::slice::SliceProfile;
use super::span::LangError;
use super::val::{EvalFlow, Val};
use codec::DataTypes;
use hooks::Hooks;
use kayo_cas_core::v2::EdgeSet;
use kayo_process::ProcessSpec;
use pool::{Pool, Reply};
use serde_json::Value;
use std::borrow::Cow;
use std::collections::BTreeSet;
#[cfg(test)]
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

mod codec;
mod hooks;
mod pool;

pub(super) const RUNTIME: &str = include_str!("../../../kayo-native-rt/src/lib.rs");
pub(super) const FLOAT: &str = include_str!("../../../kayo-native-rt/src/float.rs");
pub(super) const U256: &str = include_str!("../../../kayo-native-rt/src/u256.rs");
const DRIVER: &str = include_str!("native_runner/driver.rs");
pub(super) const RUNTIME_FLAGS: &[&str] = &[
    "--edition=2024",
    "--crate-type=rlib",
    "--crate-name=kayo_native_rt",
    "-F",
    "unsafe-code",
    "-O",
    "-o",
];
const LIB_FLAGS: &[&str] = &["--crate-name=spec", "--crate-type=rlib", "-o"];
const DRIVER_FLAGS: &[&str] = &[
    "--crate-name=spec_runner",
    "--extern",
    "spec={dir}/libspec.rlib",
    "-o",
];
pub(super) const LINK_FLAGS: &[&str] = &[
    "--extern",
    "kayo_native_rt={dir}/libkayo_native_rt.rlib",
    "-L",
    "dependency={dir}",
];
const COMPILE_FLAGS: &[&[&str]] = &[
    RUNTIME_FLAGS,
    LINK_FLAGS,
    BATCH_OPT,
    PROFILE,
    LIB_FLAGS,
    DRIVER_FLAGS,
];
const SESSION_COMPILE_FLAGS: &[&[&str]] = &[
    RUNTIME_FLAGS,
    LINK_FLAGS,
    SESSION_OPT,
    PROFILE,
    LIB_FLAGS,
    DRIVER_FLAGS,
];

/// Optimization of coverage and mutant schemata runners, whose cost is dominated by rustc.
const BATCH_OPT: &[&str] = &["-C", "opt-level=1"];
/// Optimization of [`NativeJsonSession`] runners, which answer calls for as long as they live.
const SESSION_OPT: &[&str] = &["-C", "opt-level=2"];

pub(super) fn resolve_flags<'a>(
    flags: &'a [&str],
    dir: &'a Path,
) -> impl Iterator<Item = String> + 'a {
    flags
        .iter()
        .map(move |flag| flag.replace("{dir}", &dir.to_string_lossy()))
}

const PROFILE: &[&str] = &[
    "--edition=2024",
    "-C",
    "codegen-units=16",
    "-C",
    "overflow-checks=off",
    "-C",
    "debug-assertions=off",
    "-F",
    "unsafe-code",
];

pub(super) fn rustc_version() -> Option<&'static str> {
    kayo_process::tools::resolved_rustc().map(|rustc| rustc.version_verbose.as_str())
}

fn entry(core: &CoreProgram, f: &FnDecl) -> bool {
    let mut types = DataTypes::default();
    f.generic_params.is_empty() && f.params.iter().all(|p| types.add(core, &p.ty))
}

/// Whether Native cannot compile `g`: Tier B/C, or a token without an explicit DFA.
fn beyond_tier_a(g: &CoreGrammar) -> bool {
    g.scanner_machine().is_some()
        || g.is_data_dependent()
        || g.tokens
            .iter()
            .any(|tok| !g.token_dfas.contains_key(&tok.name))
}

fn fn_key(name: &str) -> DeclKey {
    (DeclNamespace::Value, name.to_owned())
}

/// Whether the declarations kept for `name` include a grammar Native cannot compile.
fn reaches_unsupported_grammar(core: &CoreProgram, name: &str) -> bool {
    const KEPT: EdgeSet = EdgeSet::from_bits_truncate(
        EdgeSet::DEFINED_MASK & !(EdgeSet::TEST.bits() | EdgeSet::IMPORT_ALL.bits()),
    );
    let mut unsupported = core.grammars.iter().filter(|g| beyond_tier_a(g)).peekable();
    if unsupported.peek().is_none() {
        return false;
    }
    let table = core
        .digest_table_cached()
        .map_or_else(|| Cow::Owned(core.digest_table()), Cow::Borrowed);
    let reached = table.reach(&[fn_key(name)], KEPT);
    unsupported.any(|g| reached.contains_key(&(DeclNamespace::Grammar, g.name.clone())))
}

/// The part of `core` that `tests` run. Grammars Native cannot compile are removed when no call
/// reaches them. `None` when some test is not a supported literal call of such a program.
fn runner_program<'a>(
    core: &'a CoreProgram,
    tests: &[&TestDecl],
) -> Result<Option<Cow<'a, CoreProgram>>, LangError> {
    if !core.grammars.iter().any(beyond_tier_a) {
        return Ok(Some(Cow::Borrowed(core)));
    }
    let mut roots = std::collections::BTreeSet::new();
    for test in tests {
        let (Some(_), Expr::Call { callee, .. }) = (request(core, test), &test.body) else {
            return Ok(None);
        };
        roots.insert(fn_key(callee));
    }
    let roots: Vec<_> = roots.into_iter().collect();
    let sliced = core.try_slice(&roots, SliceProfile::Native)?;
    Ok((!sliced.grammars.iter().any(beyond_tier_a)).then_some(Cow::Owned(sliced)))
}

fn request(core: &CoreProgram, test: &TestDecl) -> Option<Value> {
    let Expr::Call {
        builtin: None,
        target: CalleeTarget::Fn(name),
        callee,
        args,
        ..
    } = &test.body
    else {
        return None;
    };
    if !test.hook_binds.is_empty() || name != callee {
        return None;
    }
    let f = core.fns.iter().find(|f| &f.name == name)?;
    if f.params.len() != args.len() || !entry(core, f) || reaches_unsupported_grammar(core, name) {
        return None;
    }
    let mut call = vec![Value::String(name.clone())];
    for (arg, param) in args.iter().zip(&f.params) {
        call.push(codec::encode(&codec::literal(core, arg, &param.ty)?)?);
    }
    Some(Value::Array(call))
}

/// The literal call of `test` in a limits envelope. The envelope is always explicit, so an entry
/// function named `__limits` cannot be mistaken for one.
fn limited_request(core: &CoreProgram, test: &TestDecl, limits: NormativeLimits) -> Option<Value> {
    let Value::Array(call) = request(core, test)? else {
        return None;
    };
    let mut envelope = vec![
        Value::String("__limits".to_owned()),
        Value::String(limits.call_fuel.to_string()),
        Value::String(limits.call_depth.to_string()),
        Value::String(limits.machine_steps.to_string()),
    ];
    envelope.extend(call);
    Some(Value::Array(envelope))
}

fn limited_requests(
    core: &CoreProgram,
    tests: &[&TestDecl],
    limits: &[NormativeLimits],
) -> Option<Vec<Value>> {
    tests
        .iter()
        .zip(limits)
        .map(|(t, &limits)| limited_request(core, t, limits))
        .collect()
}

/// Whether a native worker accepts this test as a literal call.
#[must_use]
pub fn supports_native_request(core: &CoreProgram, test: &TestDecl) -> bool {
    request(core, test).is_some()
}

/// Whether [`NativeJsonSession`] can compile and invoke World-1 function `fn_name` in `core`.
pub(crate) fn supports_native_json_fn(core: &CoreProgram, fn_name: &str) -> bool {
    if rustc_version().is_none() {
        return false;
    }
    let Ok(program) = core.executable() else {
        return false;
    };
    let Some(f) = program.fns.iter().find(|f| f.name == fn_name) else {
        return false;
    };
    entry(program, f) && !reaches_unsupported_grammar(program, fn_name)
}

fn driver(core: &CoreProgram) -> String {
    driver_source(core, "fn response(call: &Arg) -> String { evaluate(call) }")
}

fn driver_source(core: &CoreProgram, response: &str) -> String {
    let types = native_types(core);
    let mut src = DRIVER.to_owned();
    src.push_str(response);
    let entries: Vec<_> = core.fns.iter().filter(|f| entry(core, f)).collect();
    let mut data = DataTypes::default();
    for param in entries.iter().flat_map(|f| &f.params) {
        data.add(core, &param.ty);
    }
    src.push('\n');
    data.emit(core, &mut src);
    src.push_str("fn bind_hooks(hooks: &mut spec::__KayoHooks) {\nlet _ = &hooks;\n");
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        let _ = writeln!(
            src,
            "hooks.{}.__ext_dispatch = spec::KayoExtHookSlot(Some(call_hook));",
            bare_ident(&h.name.to_ascii_lowercase())
        );
    }
    src.push_str("}\n");
    src.push_str("\nfn dispatch(name: &str, args: &[Arg], hooks: &spec::__KayoHooks) -> Option<Result<String, &'static str>> {\nuse spec::KayoCanon;\nmatch (name, args) {\n");
    for f in entries {
        let params: Vec<_> = (0..f.params.len()).map(|i| format!("a{i}")).collect();
        let mut args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        pass_owned_args(&types, &f.name, &mut args);
        args.push("hooks".into());
        if f.decreases.is_some() {
            args.push("None".into());
        }
        let _ = writeln!(
            src,
            "({:?}, [{}]) => Some(spec::{}({}).map(|v| v.kayo_canon())),",
            f.name,
            params.join(", "),
            prefixed_ident("__kayo_fn_", &f.name),
            args.join(", ")
        );
    }
    src.push_str("_ => None,\n}\n}\n");
    src
}

fn key(world: &str, version: &str, runtime: &str, lib: &str, driver: &str) -> String {
    key_with_flags(world, version, runtime, lib, driver, COMPILE_FLAGS)
}

fn key_with_flags(
    world: &str,
    version: &str,
    runtime: &str,
    lib: &str,
    driver: &str,
    flags: &[&[&str]],
) -> String {
    let mut hash = blake3::Hasher::new();
    for field in [
        "kayo-native-runner/2",
        world,
        version,
        runtime,
        FLOAT,
        U256,
        lib,
        driver,
    ]
    {
        kayo_cas_core::update_len_prefixed(&mut hash, field.as_bytes());
    }
    for group in flags {
        hash.update(&(group.len() as u64).to_le_bytes());
        for flag in *group {
            kayo_cas_core::update_len_prefixed(&mut hash, flag.as_bytes());
        }
    }
    hash.finalize().to_hex().to_string()
}

/// Subdirectory of the runner cache owned by [`evict`]. Nothing outside it is ever removed.
const CACHE_LAYOUT: &str = "lru-1";
/// Size the cache is reduced to after each publication.
const MAX_CACHE_BYTES: u64 = 4 << 30;
/// Entries used more recently than this are never evicted, because a batch may still start them.
const EVICTION_GRACE: Duration = Duration::from_secs(3600);

/// Directory of compiled runners. It can be deleted at any time that no runner is in use.
fn cache_dir() -> Result<PathBuf, String> {
    let base = kayo_process::env_config::native_runner_cache()
        .filter(|dir| !dir.is_empty())
        .map(PathBuf::from)
        .or_else(|| kayo_cas_core::fs::CacheRoot::user_default().map(|root| root.native_runners()));
    base.map(|root| root.join(CACHE_LAYOUT))
        .ok_or_else(|| "no native runner cache directory".to_owned())
}

fn tree_bytes(dir: &Path) -> u64 {
    fs::read_dir(dir).map_or(0, |entries| {
        entries
            .flatten()
            .map(|e| match e.metadata() {
                Ok(m) if m.is_dir() => tree_bytes(&e.path()),
                Ok(m) => m.len(),
                Err(_) => 0,
            })
            .sum()
    })
}

fn lock_path(root: &Path, key: &str) -> PathBuf {
    root.join(format!("{key}.lock"))
}

#[cfg(unix)]
fn is_file_at(file: &fs::File, path: &Path) -> std::io::Result<bool> {
    use std::os::unix::fs::MetadataExt as _;
    let held = file.metadata()?;
    match fs::metadata(path) {
        Ok(named) => Ok((held.dev(), held.ino()) == (named.dev(), named.ino())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

#[cfg(not(unix))]
fn is_file_at(_file: &fs::File, path: &Path) -> std::io::Result<bool> {
    path.try_exists()
}

/// Opens the lock file of `key` and locks it with `lock`. [`evict`] removes lock files, so a lock
/// on a removed file is dropped and the current file is locked instead.
fn lock_entry(
    root: &Path,
    key: &str,
    lock: fn(&fs::File) -> std::io::Result<()>,
) -> std::io::Result<fs::File> {
    let path = lock_path(root, key);
    loop {
        let file = fs::File::options().create(true).append(true).open(&path)?;
        lock(&file)?;
        if is_file_at(&file, &path)? {
            return Ok(file);
        }
    }
}

/// One cache entry as seen by [`cache_entries`], ordered by last use.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct CacheEntry {
    used: SystemTime,
    dir: PathBuf,
    lock: PathBuf,
}

impl CacheEntry {
    /// Removes the entry unless a process holds its lock or used it since it was listed.
    fn remove(&self) -> std::io::Result<bool> {
        let held = fs::File::options().create(true).append(true).open(&self.lock)?;
        if held.try_lock().is_err()
            || !is_file_at(&held, &self.lock)?
            || held.metadata()?.modified()? != self.used
        {
            return Ok(false);
        }
        fs::remove_dir_all(&self.dir)?;
        fs::remove_file(&self.lock)?;
        Ok(true)
    }
}

/// Entries of `root`, least recently used first. The modification time of an entry's lock file is
/// its last use.
fn cache_entries(root: &Path) -> std::io::Result<Vec<CacheEntry>> {
    let mut entries = Vec::new();
    for dir in fs::read_dir(root)?.flatten() {
        if !dir.file_type().is_ok_and(|t| t.is_dir()) {
            continue;
        }
        let Ok(key) = dir.file_name().into_string() else {
            continue;
        };
        let lock = lock_path(root, &key);
        let Ok(used) = fs::metadata(&lock)
            .or_else(|_| dir.metadata())
            .and_then(|m| m.modified())
        else {
            continue;
        };
        entries.push(CacheEntry {
            used,
            dir: dir.path(),
            lock,
        });
    }
    entries.sort();
    Ok(entries)
}

/// Removes the least recently used entries of `root` until the rest fit in `max_bytes`, keeping
/// entries that are locked or were used within `grace`.
fn evict(root: &Path, max_bytes: u64, grace: Duration) -> std::io::Result<()> {
    let entries = cache_entries(root)?;
    let sizes: Vec<_> = entries.iter().map(|entry| tree_bytes(&entry.dir)).collect();
    let mut total: u64 = sizes.iter().sum();
    let now = SystemTime::now();
    for (entry, bytes) in entries.iter().zip(sizes) {
        if total <= max_bytes || now.duration_since(entry.used).is_ok_and(|age| age < grace) {
            break;
        }
        if entry.remove()? {
            total -= bytes;
        }
    }
    Ok(())
}

/// Resolves the runner cache root: a non-empty `KAYO_NATIVE_RUNNER_CACHE` override, else
/// [`kayo_cas_core::fs::CacheRoot::native_runners`] (`$KAYO_CACHE_DIR/native-runners`,
/// `$XDG_CACHE_HOME/kayo/native-runners`, or `$HOME/.cache/kayo/native-runners`).
#[cfg(test)]
fn cache_dir_from(
    explicit: Option<OsString>,
    kayo_cache_dir: Option<OsString>,
    xdg_cache_home: Option<OsString>,
    home: Option<OsString>,
) -> Option<PathBuf> {
    explicit
        .filter(|dir| !dir.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            kayo_cas_core::fs::CacheRoot::from_env_with_override(
                kayo_cache_dir,
                xdg_cache_home,
                home,
            )
            .map(|root| root.native_runners())
        })
}

const RUNTIME_RLIB: &str = "libkayo_native_rt.rlib";

/// Cache directory name of the compiled `kayo_native_rt` rlib for `rustc -vV` output `version`.
fn runtime_key(version: &str) -> String {
    runtime_key_with(version, RUNTIME, FLOAT, U256, RUNTIME_FLAGS)
}

fn runtime_key_with(
    version: &str,
    runtime: &str,
    float: &str,
    u256: &str,
    flags: &[&str],
) -> String {
    let mut hash = blake3::Hasher::new();
    for field in ["kayo-native-rt/2", version, runtime, float, u256] {
        kayo_cas_core::update_len_prefixed(&mut hash, field.as_bytes());
    }
    hash.update(&(flags.len() as u64).to_le_bytes());
    for flag in flags {
        kayo_cas_core::update_len_prefixed(&mut hash, flag.as_bytes());
    }
    format!("{}-rt", hash.finalize().to_hex())
}

fn build_runtime(rustc: &Path, dir: &Path) -> Result<(), String> {
    let input = dir.join("lib.rs");
    fs::write(&input, RUNTIME).map_err(|e| e.to_string())?;
    fs::write(dir.join("float.rs"), FLOAT).map_err(|e| e.to_string())?;
    fs::write(dir.join("u256.rs"), U256).map_err(|e| e.to_string())?;
    let out = ProcessSpec::new(rustc)
        .args(RUNTIME_FLAGS)
        .arg(dir.join(RUNTIME_RLIB))
        .arg(&input)
        .run()
        .map_err(|e| e.to_string())?;
    if out.success() {
        Ok(())
    } else {
        Err(format!("rustc kayo_native_rt: {}", out.stderr_lossy()))
    }
}

/// Returns the persistent `kayo_native_rt` rlib under `root`, building and publishing it once
/// per `runtime_key(version)` across processes.
fn runtime_rlib_in(
    root: &Path,
    version: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    cached_locked_artifact(root, &runtime_key(version), RUNTIME_RLIB, build)
}

fn compile(dir: &Path, lib: &str, driver: &str) -> Result<(), String> {
    compile_with_runtime_root(&cache_dir()?, dir, lib, driver)
}

fn compile_session(dir: &Path, lib: &str, driver: &str) -> Result<(), String> {
    compile_with_flags(&cache_dir()?, dir, lib, driver, SESSION_OPT)
}

/// Builds `libspec.rlib` and the `runner` binary in `dir`, linking the persistent runtime rlib
/// cached under `runtime_root`.
fn compile_with_runtime_root(
    runtime_root: &Path,
    dir: &Path,
    lib: &str,
    driver: &str,
) -> Result<(), String> {
    compile_with_flags(runtime_root, dir, lib, driver, BATCH_OPT)
}

fn compile_with_flags(
    runtime_root: &Path,
    dir: &Path,
    lib: &str,
    driver: &str,
    opt: &[&str],
) -> Result<(), String> {
    let rustc = kayo_process::tools::resolved_rustc().ok_or("rustc not found")?;
    let runtime = runtime_rlib_in(runtime_root, &rustc.version_verbose, |build_dir| {
        build_runtime(&rustc.path, build_dir)
    })?;
    let runtime_dir = runtime
        .parent()
        .ok_or("native runtime rlib has no parent directory")?;
    for (name, src, output, flags) in [
        ("libspec.rs", lib, dir.join("libspec.rlib"), LIB_FLAGS),
        ("driver.rs", driver, dir.join("runner"), DRIVER_FLAGS),
    ] {
        let path = dir.join(name);
        fs::write(&path, src).map_err(|e| e.to_string())?;
        let out = ProcessSpec::new(&rustc.path)
            .timeout(std::time::Duration::from_secs(300))
            .args(resolve_flags(LINK_FLAGS, runtime_dir))
            .args(opt)
            .args(PROFILE)
            .args(resolve_flags(flags, dir))
            .arg(output)
            .arg(path)
            .run()
            .map_err(|e| e.to_string())?;
        if !out.success() {
            return Err(format!("rustc {name}: {}", out.stderr_lossy()));
        }
    }
    Ok(())
}

#[cfg(test)]
fn cached(
    root: &Path,
    key: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    cached_artifact(root, key, "runner", build)
}

/// Publishes `artifact` built by `build` into `root/key/` atomically: the build runs in a private
/// temporary directory under `root`, and the finished directory is renamed into place.
fn cached_artifact(
    root: &Path,
    key: &str,
    artifact: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let dest = root.join(key);
    let output = dest.join(artifact);
    if !output.is_file() {
        fs::create_dir_all(root).map_err(|e| e.to_string())?;
        let tmp = tempfile::tempdir_in(root).map_err(|e| e.to_string())?;
        let publish = tmp.path().join("publish");
        fs::create_dir(&publish).map_err(|e| e.to_string())?;
        build(tmp.path())?;
        fs::rename(tmp.path().join(artifact), publish.join(artifact))
            .map_err(|e| e.to_string())?;
        if let Err(e) = fs::rename(&publish, &dest)
            && !output.is_file()
        {
            return Err(format!("publish native {artifact}: {e}"));
        }
    }
    Ok(output)
}

fn run<T: Reply>(path: &Path, calls: &[Value]) -> Result<Vec<T>, String> {
    Pool::default().run(path, calls, None)
}

/// Evaluates literal calls on the workers of one runner, each under its own entry of `limits`.
/// `limits` must have one entry per test.
pub(super) fn evaluate(
    core: &CoreProgram,
    tests: &[&TestDecl],
    limits: &[NormativeLimits],
) -> Option<Vec<CanonicalOutcome>> {
    let program = match runner_program(core, tests) {
        Ok(program) => program?,
        Err(e) => {
            let message = format!("native program: {e}");
            return Some(vec![CanonicalOutcome::Error { message }; tests.len()]);
        }
    };
    let core = &*program;
    let mono = match super::backend::native::native_batch(core, tests) {
        Ok(mono) => mono,
        Err(e) => {
            let message = format!("native program: {e}");
            return Some(vec![CanonicalOutcome::Error { message }; tests.len()]);
        }
    };
    let mono_tests: Vec<&TestDecl>;
    let (core, tests) = match &mono {
        Some(program) => {
            mono_tests = program.tests.iter().collect();
            (program, mono_tests.as_slice())
        }
        None => (core, tests),
    };
    let calls = limited_requests(core, tests, limits)?;
    let root = cache_dir();
    evaluate_calls(
        &program,
        core,
        &calls,
        root.as_deref().map_err(String::as_str),
        &mut compile,
    )
}

/// Compiles a runner into its build directory from `(dir, lib, driver)`.
type Build<'a> = dyn FnMut(&Path, &str, &str) -> Result<(), String> + 'a;

/// Answers literal `calls` from the instrumented coverage runner, so the Native leg, the coverage
/// witness, and grammar parity probes of one program share a single compile. Uses the uninstrumented runner when the instrumented library is rejected or
/// cannot be built or run.
///
/// `core` is the closed form of `source`.
fn evaluate_calls(
    source: &CoreProgram,
    core: &CoreProgram,
    calls: &[Value],
    root: Result<&Path, &str>,
    build: &mut Build<'_>,
) -> Option<Vec<CanonicalOutcome>> {
    if let Ok(root) = root
        && let Some(outcomes) = shared_coverage_outcomes(source, core, calls, root, build)
    {
        return Some(outcomes);
    }
    let lib = emit_runner_lib(core);
    if let Err(outcome) = validate_native_lib(core, &lib) {
        return Some(vec![outcome; calls.len()]);
    }
    let driver = driver(core);
    let key = key(
        &core.semantic_digest,
        rustc_version().or_else(|| {
            eprintln!("rustc version unavailable, falling back to the baked Native driver");
            None
        })?,
        RUNTIME,
        &lib,
        &driver,
    );
    let result = root
        .map_err(str::to_owned)
        .and_then(|root| cached_locked(root, &key, |dir| build(dir, &lib, &driver)))
        .and_then(|path| run(&path, calls));
    Some(result.unwrap_or_else(|message| vec![CanonicalOutcome::Error { message }; calls.len()]))
}

fn shared_coverage_outcomes(
    source: &CoreProgram,
    core: &CoreProgram,
    calls: &[Value],
    root: &Path,
    build: &mut Build<'_>,
) -> Option<Vec<CanonicalOutcome>> {
    let (lib, slots) = emit_coverage_lib(source, core);
    validate_native_lib(core, &lib).ok()?;
    let driver = driver_source(core, COVERAGE_RESPONSE);
    let key = coverage_key(core, &lib, &driver, &slots.digest())?;
    match cached_locked(root, &key, |dir| build(dir, &lib, &driver))
        .and_then(|path| run::<Response>(&path, calls))
    {
        Ok(responses) => Some(responses.into_iter().map(|resp| resp.outcome).collect()),
        Err(message) => {
            eprintln!("shared coverage runner failed, using the uninstrumented runner: {message}");
            None
        }
    }
}

const COVERAGE_RESPONSE: &str = r#"
fn response(call: &Arg) -> String {
    let outcome = evaluate(call);
    let mut row = format!("{{\"outcome\":{outcome},\"hits\":[");
    for (i,(slot,count)) in spec::__cov::take().into_iter().enumerate() {
        if i != 0 { row.push(','); }
        write!(row, "[{slot},{count}]").unwrap();
    }
    row.push_str("],\"mcdc\":[");
    for (i,(gid,vec_bits)) in spec::__cov::take_mcdc().into_iter().enumerate() {
        if i != 0 { row.push(','); }
        write!(row, "[{gid},{vec_bits}]").unwrap();
    }
    row.push_str("]}");
    row
}
"#;

#[derive(serde::Deserialize)]
struct Response {
    outcome: CanonicalOutcome,
    hits: Vec<(usize, u32)>,
    #[serde(default)]
    mcdc: Vec<(usize, u64)>,
}

impl Reply for Response {
    fn failed(message: String) -> Self {
        Self {
            outcome: CanonicalOutcome::Error { message },
            hits: Vec::new(),
            mcdc: Vec::new(),
        }
    }

    fn settle_hooks(&mut self, hooks: Hooks<'_>, called: bool, failure: Option<EvalFlow>) {
        pool::settle_canonical_hooks(&mut self.outcome, hooks, called, failure);
    }
}

/// Result of one native JSON function or query invocation answered by a warm [`NativeJsonSession`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum NativeJsonOutcome {
    /// Evaluation finished and produced a raw RFC 8259 JSON value emitted by `KayoJson`.
    Finished {
        /// Decoded `KayoJson` return payload.
        value: Value,
    },
    /// Evaluation hit a runtime refusal.
    Refused {
        /// Canonical refusal code.
        code: String,
        /// Phase at which the refusal occurred.
        phase: RefusalPhase,
    },
    /// Evaluation hit a normative resource limit (fuel, depth, machine steps, etc.).
    Incomplete {
        /// Canonical exhaustion reason.
        reason: String,
    },
    /// Worker transport, decode, or process failure.
    Error {
        /// Diagnostic message describing the worker failure.
        message: String,
    },
}

impl Reply for NativeJsonOutcome {
    fn failed(message: String) -> Self {
        Self::Error { message }
    }

    fn settle_hooks(&mut self, hooks: Hooks<'_>, called: bool, failure: Option<EvalFlow>) {
        if !matches!(self, Self::Refused { code, .. } if code == pool::HOOK_UNBOUND) {
            return;
        }
        match failure {
            Some(EvalFlow::Refused(code)) => {
                *self = Self::Refused {
                    code,
                    phase: RefusalPhase::Runtime,
                };
            }
            Some(EvalFlow::Incomplete(reason)) => *self = Self::Incomplete { reason },
            Some(_) => {
                *self = Self::Error {
                    message: "hook call returned control flow instead of a value".to_owned(),
                };
            }
            None if !called && !hooks.runtimes.is_empty() => {
                *self = Self::Error {
                    message: "hook operation has a type native code cannot send to the host"
                        .to_owned(),
                };
            }
            None => {}
        }
    }
}

fn query_entry(core: &CoreProgram, q: &QueryDecl) -> bool {
    let mut types = DataTypes::default();
    q.params.iter().all(|p| types.add(core, &p.ty))
}

fn json_driver(core: &CoreProgram) -> (String, BTreeSet<String>, BTreeSet<String>) {
    let types = native_types(core);
    let mut src = DRIVER.to_owned();
    src.push_str("fn response(call: &Arg) -> String { evaluate_json(call) }");
    let fn_entries: Vec<_> = core.fns.iter().filter(|f| entry(core, f)).collect();
    let query_entries: Vec<_> = core
        .queries
        .iter()
        .filter(|q| query_entry(core, q))
        .collect();
    let mut data = DataTypes::default();
    for param in fn_entries
        .iter()
        .flat_map(|f| &f.params)
        .chain(query_entries.iter().flat_map(|q| &q.params))
    {
        data.add(core, &param.ty);
    }
    src.push('\n');
    data.emit(core, &mut src);
    src.push_str("fn bind_hooks(hooks: &mut spec::__KayoHooks) {\nlet _ = &hooks;\n");
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        let _ = writeln!(
            src,
            "hooks.{}.__ext_dispatch = spec::KayoExtHookSlot(Some(call_hook));",
            bare_ident(&h.name.to_ascii_lowercase())
        );
    }
    src.push_str("}\n");
    src.push_str("\nfn dispatch(name: &str, args: &[Arg], hooks: &spec::__KayoHooks) -> Option<Result<String, &'static str>> {\nuse spec::KayoJson;\nmatch (name, args) {\n");
    let mut fn_names = BTreeSet::new();
    let mut query_names = BTreeSet::new();
    for q in &query_entries {
        query_names.insert(q.name.clone());
        let params: Vec<_> = (0..q.params.len()).map(|i| format!("a{i}")).collect();
        let mut args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        args.push("hooks".into());
        let q_key = format!("query::{}", q.name);
        let _ = writeln!(
            src,
            "({q_key:?}, [{}]) => Some(spec::{}({}).map(|v| {{ let mut out = String::new(); v.kayo_json(&mut out); out }})),",
            params.join(", "),
            prefixed_ident("__kayo_query_", &q.name),
            args.join(", ")
        );
    }
    for f in &fn_entries {
        fn_names.insert(f.name.clone());
        let params: Vec<_> = (0..f.params.len()).map(|i| format!("a{i}")).collect();
        let mut args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        pass_owned_args(&types, &f.name, &mut args);
        args.push("hooks".into());
        if f.decreases.is_some() {
            args.push("None".into());
        }
        let f_key = format!("fn::{}", f.name);
        let _ = writeln!(
            src,
            "({f_key:?}, [{}]) => Some(spec::{}({}).map(|v| {{ let mut out = String::new(); v.kayo_json(&mut out); out }})),",
            params.join(", "),
            prefixed_ident("__kayo_fn_", &f.name),
            args.join(", ")
        );
    }
    src.push_str("_ => None,\n}\n}\n");
    (src, fn_names, query_names)
}

fn expr_has_span_of(expr: &Expr) -> bool {
    if matches!(
        expr,
        Expr::Call {
            target: CalleeTarget::Builtin(BuiltinOp::SpanOf),
            ..
        }
    ) {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_has_span_of(child) {
            found = true;
        }
    });
    found
}

fn rewrite_grammarless_span_of(expr: &mut Expr) {
    super::core_ir::for_each_child_mut(expr, &mut rewrite_grammarless_span_of);
    if let Expr::Call {
        target: CalleeTarget::Builtin(BuiltinOp::SpanOf),
        args,
        ..
    } = expr
    {
        let span_ty = CoreTy::Struct("Span".to_owned(), Vec::new());
        let zero_span = Expr::StructLit {
            name: "Span".to_owned(),
            base: None,
            fields: vec![
                ("start".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("end".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("line".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
                ("col".to_owned(), Expr::Int(0, CoreTy::Int(IntWidth::U64))),
            ],
            result_ty: span_ty.clone(),
        };
        let replacement = args.drain(..).next().map_or(zero_span.clone(), |arg| Expr::Let {
            pat: Pat::Wild,
            ty: None,
            value: Box::new(arg),
            body: Box::new(zero_span),
            result_ty: span_ty,
        });
        *expr = replacement;
    }
}

/// In a grammarless program with no `Cst` struct, `core_eval` never populates CST span side-tables,
/// so `span_of(arg)` always evaluates `arg` and returns `Span { start: 0, end: 0, line: 0, col: 0 }`.
fn lower_grammarless_span_of(core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, String> {
    if !core.grammars.is_empty() || core.structs.iter().any(|s| s.name == "Cst") {
        return Ok(Cow::Borrowed(core));
    }
    let mut has_span_of = false;
    core.for_each_expr(|e| {
        if !has_span_of && expr_has_span_of(e) {
            has_span_of = true;
        }
    });
    if !has_span_of {
        return Ok(Cow::Borrowed(core));
    }
    let resealed = core
        .try_reseal(|draft| {
            for c in &mut draft.consts {
                rewrite_grammarless_span_of(&mut c.value);
            }
            for f in &mut draft.fns {
                rewrite_grammarless_span_of(&mut f.body);
                if let Some(req) = &mut f.requires {
                    rewrite_grammarless_span_of(req);
                }
                if let Some(dec) = &mut f.decreases {
                    rewrite_grammarless_span_of(dec);
                }
            }
            for q in &mut draft.queries {
                rewrite_grammarless_span_of(&mut q.body);
            }
            for l in &mut draft.laws {
                match &mut l.body {
                    LawBody::Expr(e)
                    | LawBody::ForallVal { body: e, .. }
                    | LawBody::Steps { body: e, .. }
                    | LawBody::Runs { body: e, .. } => rewrite_grammarless_span_of(e),
                }
            }
            for m in &mut draft.machines {
                for r in &mut m.rules {
                    for d in &mut r.diffs {
                        if let Some(after) = &mut d.after {
                            rewrite_grammarless_span_of(after);
                        }
                    }
                    for wc in &mut r.where_clauses {
                        match wc {
                            WhereClause::Requires(e)
                            | WhereClause::Let(_, e)
                            | WhereClause::Emit(e) => rewrite_grammarless_span_of(e),
                        }
                    }
                    if let Some(st) = &mut r.state_trans {
                        rewrite_grammarless_span_of(&mut st.to);
                    }
                    if let Some(ret) = &mut r.ret_expr {
                        rewrite_grammarless_span_of(ret);
                    }
                }
            }
            for t in &mut draft.tests {
                rewrite_grammarless_span_of(&mut t.body);
            }
        })
        .map_err(|e| e.to_string())?;
    Ok(Cow::Owned(resealed))
}

/// Persistent compiled `-O2` runner session that invokes World-1 functions and World-2 queries
/// on warm worker processes and returns raw `KayoJson` payloads as [`serde_json::Value`].
pub struct NativeJsonSession {
    path: PathBuf,
    pool: Pool,
    fn_entries: BTreeSet<String>,
    query_entries: BTreeSet<String>,
}

impl std::fmt::Debug for NativeJsonSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeJsonSession")
            .field("path", &self.path)
            .field("fn_entries", &self.fn_entries.len())
            .field("query_entries", &self.query_entries.len())
            .finish_non_exhaustive()
    }
}

impl NativeJsonSession {
    /// Compiles (or reuses from the persistent runner cache) the JSON runner binary for `core`.
    ///
    /// # Errors
    /// Returns a diagnostic if `core` is not natively compilable, `rustc` is unavailable, or
    /// compilation fails.
    pub fn compile(core: &CoreProgram) -> Result<Self, String> {
        let program = core.executable().map_err(|e| e.to_string())?;
        let program = lower_grammarless_span_of(program)?;
        let program = program.as_ref();
        super::backend::check_tier_a_explicit_grammars(program, "native", "NativeBackend")
            .map_err(|e| e.to_string())?;
        let lib = emit_json_runner_lib(program);
        validate_native_lib(program, &lib).map_err(|e| format!("{e:?}"))?;
        let (driver, fn_entries, query_entries) = json_driver(program);
        let version = rustc_version().ok_or("rustc unavailable")?;
        let hash = key_with_flags(
            &program.semantic_digest,
            version,
            RUNTIME,
            &lib,
            &driver,
            SESSION_COMPILE_FLAGS,
        );
        let path = cached_locked(&cache_dir()?, &format!("{hash}-json"), |dir| {
            compile_session(dir, &lib, &driver)
        })?;
        Ok(Self {
            path,
            pool: Pool::default(),
            fn_entries,
            query_entries,
        })
    }

    /// Whether the compiled runner exposes World-1 function `name`.
    #[must_use]
    pub fn supports_fn(&self, name: &str) -> bool {
        self.fn_entries.contains(name)
    }

    /// Whether the compiled runner exposes World-2 query `name`.
    pub(crate) fn supports_query(&self, name: &str) -> bool {
        self.query_entries.contains(name)
    }

    /// Invokes a named World-1 function on a warm worker process (falling back to a World-2 query
    /// with the same name when no World-1 function matches).
    ///
    /// # Errors
    /// Returns a diagnostic if `name` is unsupported, an argument exceeds the native encoding
    /// depth limit, or worker communication fails.
    pub fn invoke_fn_json(
        &self,
        name: &str,
        args: &[Val],
        limits: NormativeLimits,
    ) -> Result<NativeJsonOutcome, String> {
        if self.fn_entries.contains(name) {
            self.invoke_dispatch_json(&format!("fn::{name}"), args, limits)
        } else if self.query_entries.contains(name) {
            self.invoke_dispatch_json(&format!("query::{name}"), args, limits)
        } else {
            Err(format!("unsupported native JSON entry `{name}`"))
        }
    }

    /// Invokes a named World-2 query on a warm worker process.
    pub(crate) fn invoke_query_json(
        &self,
        name: &str,
        args: &[Val],
        limits: NormativeLimits,
    ) -> Result<NativeJsonOutcome, String> {
        if !self.query_entries.contains(name) {
            return Err(format!("unsupported native JSON query `{name}`"));
        }
        self.invoke_dispatch_json(&format!("query::{name}"), args, limits)
    }

    fn invoke_dispatch_json(
        &self,
        dispatch_name: &str,
        args: &[Val],
        limits: NormativeLimits,
    ) -> Result<NativeJsonOutcome, String> {
        let mut envelope = Vec::with_capacity(5 + args.len());
        envelope.push(Value::String("__limits".to_owned()));
        envelope.push(Value::String(limits.call_fuel.to_string()));
        envelope.push(Value::String(limits.call_depth.to_string()));
        envelope.push(Value::String(limits.machine_steps.to_string()));
        envelope.push(Value::String(dispatch_name.to_owned()));
        for arg in args {
            let encoded =
                codec::encode(arg).ok_or_else(|| "argument exceeds native depth limit".to_owned())?;
            envelope.push(encoded);
        }
        let mut outcomes = self
            .pool
            .run::<NativeJsonOutcome>(&self.path, &[Value::Array(envelope)], None)?;
        outcomes
            .pop()
            .ok_or_else(|| "native JSON worker returned no outcome".to_owned())
    }
}

fn coverage_key(core: &CoreProgram, lib: &str, driver: &str, digest: &str) -> Option<String> {
    let base = key(
        &core.semantic_digest,
        rustc_version()?,
        RUNTIME,
        lib,
        driver,
    );
    let mut hash = blake3::Hasher::new();
    for field in ["coverage-v2", &base, digest] {
        kayo_cas_core::update_len_prefixed(&mut hash, field.as_bytes());
    }
    Some(format!("{}-cov", hash.finalize().to_hex()))
}

fn cached_locked(
    root: &Path,
    key: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    cached_locked_artifact(root, key, "runner", build)
}

fn cached_locked_artifact(
    root: &Path,
    key: &str,
    artifact: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let output = root.join(key).join(artifact);
    if output.is_file() {
        // A cache that cannot be locked, such as a read-only one, cannot be evicted either.
        let touched = lock_entry(root, key, fs::File::lock_shared)
            .and_then(|lock| lock.set_modified(SystemTime::now()));
        if touched.is_err() || output.is_file() {
            return Ok(output);
        }
    }
    fs::create_dir_all(root).map_err(|e| e.to_string())?;
    let lock = lock_entry(root, key, fs::File::lock).map_err(|e| e.to_string())?;
    let published = cached_artifact(root, key, artifact, build)?;
    let touched = lock.set_modified(SystemTime::now());
    drop(lock);
    if let Err(e) = touched.and_then(|()| evict(root, MAX_CACHE_BYTES, EVICTION_GRACE)) {
        eprintln!("native runner cache eviction failed: {e}");
    }
    Ok(published)
}

/// Runs a batch of literal calls with isolated World-1 counters, answering hook calls from
/// `wasm_hooks`. Returns `None` when some test is not a supported literal call. A case that
/// crashes its worker or exceeds the time limit has an `Error` outcome and empty coverage.
///
/// # Errors
/// Returns diagnostics for failed compilation, worker start or invalid coverage data.
pub fn evaluate_native_coverage(
    core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &std::collections::BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> Result<Option<Vec<(CanonicalOutcome, RichCaseCoverage)>>, String> {
    let limits = vec![NormativeLimits::DEFAULT; tests.len()];
    evaluate_native_coverage_with_limits(core, tests, wasm_hooks, &limits)
}

/// Like [`evaluate_native_coverage`], evaluating each test under its own entry of `limits`.
///
/// # Errors
/// Also returns a diagnostic unless `limits` has one entry per test.
pub fn evaluate_native_coverage_with_limits(
    core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &std::collections::BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
    limits: &[NormativeLimits],
) -> Result<Option<Vec<(CanonicalOutcome, RichCaseCoverage)>>, String> {
    if limits.len() != tests.len() {
        return Err(super::compare::limits_length_error(tests.len(), limits.len()));
    }
    let Some(program) = runner_program(core, tests).map_err(|e| e.to_string())? else {
        eprintln!("Native coverage unavailable: a case needs a Tier B/C grammar or is not a call");
        return Ok(None);
    };
    let core = &*program;
    let mono = super::backend::native::native_batch(core, tests).map_err(|e| e.to_string())?;
    let mono_tests: Vec<&TestDecl>;
    let (core, lowered_tests) = match &mono {
        Some(program) => {
            mono_tests = program.tests.iter().collect();
            (program, mono_tests.as_slice())
        }
        None => (core, tests),
    };
    let Some(calls) = limited_requests(core, lowered_tests, limits) else {
        return Ok(None);
    };
    if calls.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let (lib, slots) = emit_coverage_lib(&program, core);
    validate_native_lib(core, &lib).map_err(|e| format!("{e:?}"))?;
    let driver = driver_source(core, COVERAGE_RESPONSE);
    let key = coverage_key(core, &lib, &driver, &slots.digest()).ok_or("rustc unavailable")?;
    let path = cached_locked(&cache_dir()?, &key, |dir| compile(dir, &lib, &driver))?;
    let hooks = Hooks {
        core,
        runtimes: wasm_hooks,
    };
    let rows = Pool::default().run::<Response>(&path, &calls, Some(hooks))?;
    rows.into_iter()
        .zip(tests)
        .map(|(row, test)| {
            let outcome = super::compare::validate_leg_outcome(
                super::compare::CompareLeg::Native,
                row.outcome,
                Some(test),
            );
            if matches!(outcome, CanonicalOutcome::Error { .. }) {
                return Ok((outcome, RichCaseCoverage::default()));
            }
            let coverage = slots
                .decode(row.hits, row.mcdc)
                .ok_or("invalid native coverage slot")?;
            Ok((outcome, coverage))
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Some)
}

#[cfg(test)]
mod tests;

/// A content-addressed, test-only mutation runner. Index zero selects the baseline.
pub struct MutantSchemata {
    path: PathBuf,
    pool: Pool,
    ids: Vec<Option<usize>>,
}

/// Changed declarations of one mutant, detached from its program.
pub struct LoweredMutant(Option<MutantDelta>);

/// Streams mutants into one [`MutantSchemata`] binary, retaining only their changed declarations.
pub struct SchemataBuilder<'a> {
    base: &'a CoreProgram,
    mergeable: bool,
    alternatives: AlternativeSet,
}

fn native_error(detail: impl std::fmt::Display) -> LangError {
    LangError::Backend {
        backend: "native",
        detail: detail.to_string(),
    }
}

impl<'a> SchemataBuilder<'a> {
    /// Lowers `base` once for the whole campaign.
    ///
    /// # Errors
    /// Returns the native lowering error of `base`.
    pub fn new(base: &'a CoreProgram) -> Result<Self, LangError> {
        Ok(Self::from_lowered(base.executable()?))
    }

    fn from_lowered(base: &'a CoreProgram) -> Self {
        let mergeable = !base.grammars.iter().any(beyond_tier_a);
        Self {
            base,
            mergeable,
            alternatives: AlternativeSet::default(),
        }
    }

    /// Lowers one mutant and keeps only its changed declarations. Workers may call this
    /// concurrently and [`Self::push_lowered`] the results in a deterministic order.
    ///
    /// # Errors
    /// Returns the native lowering error of `mutant`.
    pub fn lower(&self, mutant: &CoreProgram) -> Result<LoweredMutant, LangError> {
        if !self.mergeable {
            return Ok(LoweredMutant(None));
        }
        Ok(LoweredMutant(mutant_delta(self.base, mutant.executable()?)))
    }

    /// Records a mutant lowered by [`Self::lower`] under `mutant_index`.
    pub fn push_lowered(&mut self, mutant_index: usize, mutant: LoweredMutant) {
        self.alternatives.push(mutant_index, mutant.0);
    }

    /// Lowers `mutant`, records its changed declarations, and drops its lowered program.
    ///
    /// # Errors
    /// Returns the native lowering error of `mutant`.
    pub fn push_mutant(
        &mut self,
        mutant_index: usize,
        mutant: &CoreProgram,
    ) -> Result<(), LangError> {
        let lowered = self.lower(mutant)?;
        self.push_lowered(mutant_index, lowered);
        Ok(())
    }

    /// Compiles the recorded alternatives; `None` when no mutant can share the binary.
    ///
    /// # Errors
    /// Returns native policy, compiler and cache diagnostics.
    pub fn finish(self) -> Result<Option<MutantSchemata>, LangError> {
        if self.alternatives.assigned() == 0 {
            return Ok(None);
        }
        let root = cache_dir().map_err(native_error)?;
        self.finish_in(&root, compile).map_err(native_error)
    }

    fn finish_in(
        self,
        root: &Path,
        build: impl FnOnce(&Path, &str, &str) -> Result<(), String>,
    ) -> Result<Option<MutantSchemata>, String> {
        let base = self.base;
        let Some((lib, ids)) = self.alternatives.emit(base) else {
            return Ok(None);
        };
        validate_native_lib(base, &lib).map_err(|e| format!("{e:?}"))?;
        let count = ids.iter().flatten().count();
        let response = format!(
            r"
fn response(request: &Arg) -> String {{
    let Arg::Array(items) = request else {{ return INVALID.into() }};
    let [Arg::Text(id), call] = items.as_slice() else {{ return INVALID.into() }};
    let Ok(id) = id.parse::<usize>() else {{ return INVALID.into() }};
    if id > {count} {{ return INVALID.into() }}
    spec::MUTANT_ID.set(id);
    evaluate(call)
}}
"
        );
        let driver = driver_source(base, &response);
        let hash = key(
            &base.semantic_digest,
            rustc_version().ok_or("rustc unavailable")?,
            RUNTIME,
            &lib,
            &driver,
        );
        let path = cached_locked(root, &format!("{hash}-schemata"), |dir| {
            build(dir, &lib, &driver)
        })?;
        Ok(Some(MutantSchemata {
            path,
            pool: Pool::default(),
            ids,
        }))
    }
}

impl MutantSchemata {
    /// Compile all mergeable alternatives together, leaving incompatible slots unassigned.
    ///
    /// # Errors
    /// Returns native policy, compiler and cache diagnostics.
    pub fn build(base: &CoreProgram, mutants: &[&CoreProgram]) -> Result<Option<Self>, LangError> {
        let mut builder = SchemataBuilder::new(base)?;
        for (index, mutant) in mutants.iter().enumerate() {
            builder.push_mutant(index, mutant)?;
        }
        builder.finish()
    }

    #[cfg(test)]
    fn build_in(
        base: &CoreProgram,
        mutants: &[&CoreProgram],
        root: &Path,
        build: impl FnOnce(&Path, &str, &str) -> Result<(), String>,
    ) -> Result<Option<Self>, String> {
        let mut builder = SchemataBuilder::from_lowered(base);
        for (index, mutant) in mutants.iter().enumerate() {
            builder
                .push_mutant(index, mutant)
                .map_err(|e| e.to_string())?;
        }
        builder.finish_in(root, build)
    }

    /// Dispatch ID for a zero-based index in the original campaign.
    #[must_use]
    pub fn id(&self, index: usize) -> Option<usize> {
        self.ids.get(index).copied().flatten()
    }

    /// Run one frontier of a campaign in parallel, each case under its own normative limits,
    /// preserving input order. Workers stay alive for the next frontier. A case that crashes or
    /// exceeds the time limit has an `Error` outcome.
    ///
    /// # Errors
    /// Returns a diagnostic for unsupported calls or when a worker cannot be started.
    pub fn batch(
        &self,
        base: &CoreProgram,
        tests: &[(usize, &TestDecl, NormativeLimits)],
    ) -> Result<Vec<CanonicalOutcome>, String> {
        let calls = tests
            .iter()
            .map(|&(id, t, limits)| {
                let call = limited_request(base, t, limits).ok_or("unsupported mutation vector")?;
                Ok(Value::Array(vec![Value::String(id.to_string()), call]))
            })
            .collect::<Result<Vec<_>, &str>>()?;
        let outcomes = self.pool.run(&self.path, &calls, None)?;
        Ok(outcomes
            .into_iter()
            .zip(tests)
            .map(|(outcome, (_, t, _))| {
                super::compare::validate_leg_outcome(
                    super::compare::CompareLeg::Native,
                    outcome,
                    Some(t),
                )
            })
            .collect())
    }
}

#[cfg(test)]
mod runtime_cache_tests {
    use super::{
        COVERAGE_RESPONSE, CanonicalOutcome, FLOAT, MutantSchemata, NormativeLimits, RUNTIME, U256,
        RUNTIME_FLAGS, RUNTIME_RLIB, key_with_flags,
        build_runtime, cache_dir, cache_dir_from, cache_entries, cached_locked, compile,
        compile_with_runtime_root, coverage_key, driver, driver_source, emit_coverage_lib,
        emit_runner_lib, evaluate_calls, evict, lock_entry, lock_path, request, run, runtime_key, runtime_key_with, runtime_rlib_in,
    };
    use crate::lang::elaborate_spec;
    use std::cell::Cell;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::{Duration, SystemTime};

    /// A cache with one entry `k` that was last used two hours ago.
    fn stale_entry() -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("root");
        cached_locked(root.path(), "k", |dir| {
            fs::write(dir.join("runner"), [0; 100]).map_err(|e| e.to_string())
        })
        .expect("publish");
        fs::File::options()
            .append(true)
            .open(lock_path(root.path(), "k"))
            .and_then(|f| f.set_modified(SystemTime::now() - Duration::from_secs(7200)))
            .expect("age");
        root
    }

    #[test]
    fn eviction_keeps_an_entry_used_after_it_was_listed() {
        let root = stale_entry();
        let listed = cache_entries(root.path()).expect("entries");
        assert_eq!(listed.len(), 1);
        let hit = cached_locked(root.path(), "k", |_| panic!("hit must not build")).expect("hit");
        assert!(!listed[0].remove().expect("touched entry"));
        assert!(hit.is_file());
    }

    #[test]
    fn eviction_skips_a_locked_entry() {
        let root = stale_entry();
        let lock = lock_entry(root.path(), "k", fs::File::lock_shared).expect("lock");
        evict(root.path(), 0, Duration::ZERO).expect("locked");
        assert!(root.path().join("k").join("runner").is_file());
        drop(lock);
        evict(root.path(), 0, Duration::ZERO).expect("unlocked");
        assert!(!root.path().join("k").exists());
        assert!(!lock_path(root.path(), "k").exists());
    }

    #[cfg(unix)]
    #[test]
    fn a_lock_on_a_removed_file_is_taken_again() {
        thread_local!(static REMOVE: std::cell::RefCell<Option<PathBuf>> = const { std::cell::RefCell::new(None) });
        let root = tempfile::tempdir().expect("root");
        let path = lock_path(root.path(), "k");
        REMOVE.set(Some(path.clone()));
        let _held = lock_entry(root.path(), "k", |file| {
            if let Some(path) = REMOVE.take() {
                fs::remove_file(path)?;
            }
            file.lock()
        })
        .expect("lock");
        let other = fs::File::options().append(true).open(&path).expect("lock file");
        assert!(other.try_lock().is_err(), "the current lock file is locked");
    }

    #[test]
    fn batch_and_session_runners_have_distinct_cache_keys() {
        assert_ne!(
            key_with_flags("w", "v", "rt", "lib", "driver", super::COMPILE_FLAGS),
            key_with_flags("w", "v", "rt", "lib", "driver", super::SESSION_COMPILE_FLAGS)
        );
    }

    #[test]
    fn schemata_runner_survives_deep_recursion() {
        let program = |delta: u32| {
            elaborate_spec(&format!(
                "enum Chain {{ Nil, Link(Int, Chain) }}
                 partial fn sum(n: Int, a: Str, b: List<Int>) -> Int {{ if n == 0 {{ {delta} }} else {{ n + sum(n - 1, a, List::concat(b, [])) }} }}
                 partial fn chain(n: Int, c: Chain) -> Chain {{ if n == 0 {{ c }} else {{ chain(n - 1, Chain::Link(n, c)) }} }}
                 partial fn len(c: Chain) -> Int {{ match c {{ Chain::Nil => {delta}, Chain::Link(_, rest) => 1 + len(rest) }} }}
                 fn built(n: Int) -> Int {{ len(chain(n, Chain::Nil)) }}
                 test deep {{ sum(100000, \"k\", [1, 2]) }}
                 test nested {{ built(1000) }}"
            ))
            .expect("deep program")
        };
        let base = program(0);
        let runner = MutantSchemata::build(&base, &[&program(1)])
            .expect("build")
            .expect("supported");
        let raised = NormativeLimits {
            call_depth: 1_000_000,
            call_fuel: 1_000_000,
            ..NormativeLimits::DEFAULT
        };
        let mutant = runner.id(0).expect("mutant");
        let [deep, nested] = base.tests.as_slice() else {
            panic!("two tests");
        };
        let calls = [
            (0, deep, raised),
            (mutant, deep, raised),
            (0, nested, raised),
            (mutant, nested, raised),
        ];
        let int = |n: u64| CanonicalOutcome::Finished {
            value: format!("int({n})"),
        };
        assert_eq!(
            runner.batch(&base, &calls).expect("run"),
            [int(5_000_050_000), int(5_000_050_001), int(1000), int(1001)]
        );
        assert_eq!(
            runner
                .batch(&base, &[(mutant, deep, NormativeLimits::DEFAULT)])
                .expect("run"),
            [CanonicalOutcome::Incomplete {
                reason: "call-depth-limit:512".to_owned()
            }]
        );
    }

    fn scratch() -> tempfile::TempDir {
        let root = cache_dir().expect("cache root");
        fs::create_dir_all(&root).expect("create root");
        tempfile::tempdir_in(root).expect("isolated cache")
    }

    #[test]
    fn cache_dir_prefers_override_then_absolute_xdg_cache_home_then_home() {
        let os = |value: &str| Some(OsString::from(value));
        let home = || os("/home/u");
        let home_cache = Some(PathBuf::from("/home/u/.cache/kayo/native-runners"));
        assert_eq!(
            cache_dir_from(os("/override"), os("/kayo-cache"), os("/xdg"), home()),
            Some(PathBuf::from("/override"))
        );
        assert_eq!(
            cache_dir_from(None, os("/kayo-cache"), os("/xdg"), home()),
            Some(PathBuf::from("/kayo-cache/native-runners"))
        );
        assert_eq!(
            cache_dir_from(None, os("relative/kayo"), os("/xdg"), home()),
            Some(PathBuf::from("/xdg/kayo/native-runners"))
        );
        assert_eq!(
            cache_dir_from(None, None, os("/xdg"), home()),
            Some(PathBuf::from("/xdg/kayo/native-runners"))
        );
        assert_eq!(
            cache_dir_from(os(""), os(""), os("/xdg"), home()),
            Some(PathBuf::from("/xdg/kayo/native-runners"))
        );
        for ignored in [None, os(""), os("relative/cache")] {
            assert_eq!(cache_dir_from(None, None, ignored, home()), home_cache);
        }
        assert_eq!(cache_dir_from(None, None, None, os("relative")), None);
        assert_eq!(cache_dir_from(None, None, os("relative"), None), None);
        assert_eq!(cache_dir_from(None, os("relative"), None, None), None);
        assert_eq!(cache_dir_from(None, None, None, None), None);
    }

    #[test]
    fn plain_requests_share_one_compile_with_the_coverage_runner() {
        let core = elaborate_spec("fn add(x: Int) -> Int { x + 1 } test t { add(41) }")
            .expect("spec");
        let calls = [request(&core, &core.tests[0]).expect("entry call")];
        let root = scratch();
        let builds = Cell::new(0_u32);
        let mut counting = |dir: &Path, lib: &str, driver: &str| {
            builds.set(builds.get() + 1);
            compile(dir, lib, driver)
        };
        let cold =
            evaluate_calls(&core, &core, &calls, Ok(root.path()), &mut counting).expect("cold runner");
        assert_eq!(
            cold,
            [CanonicalOutcome::Finished {
                value: "int(42)".into()
            }]
        );
        let (lib, slots) = emit_coverage_lib(&core, &core);
        let shared = coverage_key(
            &core,
            &lib,
            &driver_source(&core, COVERAGE_RESPONSE),
            &slots.digest(),
        )
        .expect("rustc");
        assert!(root.path().join(shared).join("runner").is_file());
        let mut forbidden = |_: &Path, _: &str, _: &str| -> Result<(), String> {
            panic!("warm shared runner invoked the compiler")
        };
        let warm =
            evaluate_calls(&core, &core, &calls, Ok(root.path()), &mut forbidden).expect("warm runner");
        assert_eq!(warm, cold);
        assert_eq!(builds.get(), 1);
    }

    #[test]
    fn runtime_key_binds_rustc_sources_and_every_flag() {
        let base = runtime_key("rustc 1");
        assert_eq!(base, runtime_key_with("rustc 1", RUNTIME, FLOAT, U256, RUNTIME_FLAGS));
        assert!(base.ends_with("-rt"));
        let mut variants = vec![
            runtime_key("rustc 2"),
            runtime_key_with("rustc 1", "rt2", FLOAT, U256, RUNTIME_FLAGS),
            runtime_key_with("rustc 1", RUNTIME, "float2", U256, RUNTIME_FLAGS),
            runtime_key_with("rustc 1", RUNTIME, FLOAT, "u256_2", RUNTIME_FLAGS),
        ];
        for i in 0..RUNTIME_FLAGS.len() {
            let mut flags = RUNTIME_FLAGS.to_vec();
            flags.remove(i);
            variants.push(runtime_key_with("rustc 1", RUNTIME, FLOAT, U256, &flags));
        }
        let mut extra = RUNTIME_FLAGS.to_vec();
        extra.insert(0, "-Cdebuginfo=2");
        variants.push(runtime_key_with("rustc 1", RUNTIME, FLOAT, U256, &extra));
        for variant in &variants {
            assert_ne!(&base, variant);
        }
    }

    #[test]
    fn persistent_runtime_rlib_hits_across_calls_and_invalidates_on_rustc_change() {
        let root = scratch();
        let builds = Cell::new(0_u32);
        let fake = |dir: &Path| {
            builds.set(builds.get() + 1);
            fs::write(dir.join(RUNTIME_RLIB), b"rlib").map_err(|e| e.to_string())
        };
        let first = runtime_rlib_in(root.path(), "rustc A", fake).expect("cold");
        let second = runtime_rlib_in(root.path(), "rustc A", |_: &Path| -> Result<(), String> {
            panic!("warm runtime cache invoked the compiler")
        })
        .expect("warm");
        assert_eq!(first, second);
        assert_eq!(builds.get(), 1);
        assert!(first.ends_with(RUNTIME_RLIB));
        assert_eq!(
            first.parent().and_then(Path::file_name),
            Some(OsStr::new(&runtime_key("rustc A")))
        );
        assert_eq!(fs::read(&first).expect("published rlib"), b"rlib");

        let other = runtime_rlib_in(root.path(), "rustc B", fake).expect("rustc change");
        assert_ne!(first, other);
        assert_eq!(builds.get(), 2);

        let failed = runtime_rlib_in(root.path(), "rustc C", |_: &Path| Err("boom".to_owned()));
        assert_eq!(failed, Err("boom".to_owned()));
        assert!(!root.path().join(runtime_key("rustc C")).exists());
    }

    #[test]
    fn runners_link_the_persistent_runtime_rlib_without_rebuilding_it() {
        let rustc = kayo_process::tools::resolved_rustc().expect("rustc");
        let root = scratch();
        let runtime = runtime_rlib_in(root.path(), &rustc.version_verbose, |dir| {
            build_runtime(&rustc.path, dir)
        })
        .expect("runtime rlib");
        let published = fs::metadata(&runtime)
            .and_then(|m| m.modified())
            .expect("runtime mtime");
        for delta in [1, 2] {
            let core = elaborate_spec(&format!(
                "fn add(x: Int) -> Int {{ x + {delta} }} test t {{ add(40) }}"
            ))
            .expect("spec");
            let build = tempfile::tempdir_in(root.path()).expect("build dir");
            compile_with_runtime_root(
                root.path(),
                build.path(),
                &emit_runner_lib(&core),
                &driver(&core),
            )
            .expect("compile runner");
            assert!(
                !build.path().join(RUNTIME_RLIB).exists(),
                "the runtime rlib is linked in place, not copied"
            );
            let call = request(&core, &core.tests[0]).expect("entry call");
            let rows = run::<CanonicalOutcome>(&build.path().join("runner"), &[call]).expect("run");
            assert_eq!(
                rows,
                [CanonicalOutcome::Finished {
                    value: format!("int({})", 40 + delta)
                }]
            );
        }
        assert_eq!(
            fs::metadata(&runtime)
                .and_then(|m| m.modified())
                .expect("runtime mtime"),
            published
        );
        let runtimes = fs::read_dir(root.path())
            .expect("cache root")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().ends_with("-rt"))
            .count();
        assert_eq!(runtimes, 1);
    }
}

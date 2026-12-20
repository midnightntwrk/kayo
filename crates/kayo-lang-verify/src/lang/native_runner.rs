//! Compile once per sealed specification. Each JSONL request is an array
//! `[entry, arg, ...]` or a batch of such arrays. Pairs and lists are arrays,
//! integers are decimal strings (including unbounded values).

use super::backend::native::{emit_coverage_lib, emit_runner_lib, types::rust_ident};
use super::compare::{CanonicalOutcome, native_rustc, validate_native_lib};
use super::core_ir::{CalleeTarget, CoreProgram, Expr, FnDecl, IntWidth, TestDecl, TypeExpr};
use super::coverage::RichCaseCoverage;
use kayo_process::ProcessSpec;
use serde_json::Value;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub(super) const RUNTIME: &str = include_str!("../../../kayo-native-rt/src/lib.rs");
pub(super) const FLOAT: &str = include_str!("../../../kayo-native-rt/src/float.rs");
const DRIVER: &str = include_str!("native_runner/driver.rs");
pub(super) const RUNTIME_FLAGS: &[&str] = &[
    "--edition=2024",
    "--crate-type=rlib",
    "--crate-name=kayo_native_rt",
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
const COMPILE_FLAGS: &[&[&str]] = &[RUNTIME_FLAGS, LINK_FLAGS, PROFILE, LIB_FLAGS, DRIVER_FLAGS];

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
    "opt-level=2",
    "-C",
    "codegen-units=16",
    "-C",
    "overflow-checks=off",
    "-C",
    "debug-assertions=off",
    "-D",
    "warnings",
    "-F",
    "unsafe-code",
];

pub(super) fn rustc_version() -> Option<&'static str> {
    static VERSION: OnceLock<Option<String>> = OnceLock::new();
    VERSION
        .get_or_init(|| {
            let out = ProcessSpec::new("rustc")
                .arg("-vV")
                .timeout(std::time::Duration::from_secs(15))
                .without_concurrency_limit()
                .run()
                .ok()?;
            out.success().then(|| out.stdout_lossy())
        })
        .as_deref()
}

fn supported(ty: &TypeExpr) -> bool {
    use TypeExpr as T;
    match ty {
        T::List(t) => supported(t),
        T::Tuple(a, b, _) => supported(a) && supported(b),
        T::Str | T::Bool | T::Int | T::U8 | T::U16 | T::U32 | T::U64 | T::I64 | T::U256 => true,
        _ => false,
    }
}

fn entry(f: &FnDecl) -> bool {
    f.type_params.is_empty() && f.params.iter().all(|p| supported(&p.ty))
}

fn literal(expr: &Expr, ty: &TypeExpr) -> Option<Value> {
    use TypeExpr as T;
    match (expr, ty) {
        (Expr::Str(s, _), T::Str) => Some(Value::String(s.clone())),
        (Expr::Bool(b, _), T::Bool) => Some(Value::Bool(*b)),
        (Expr::Int(n, _), T::U256) => Some(Value::String(
            super::u256::KayoU256::from_i128_mod(*n).to_string(),
        )),
        (Expr::Int(n, _), T::Int | T::U8 | T::U16 | T::U32 | T::U64 | T::I64) => Some(
            Value::String(super::val::mask_width(IntWidth::from_type(ty), *n).to_string()),
        ),
        (Expr::BigInt(n, _), T::Int | T::U256) => Some(Value::String(n.clone())),
        (Expr::List(xs, _), T::List(t)) => xs
            .iter()
            .map(|x| literal(x, t))
            .collect::<Option<_>>()
            .map(Value::Array),
        (Expr::Tuple(x, y, _), T::Tuple(a, b, _)) => {
            Some(Value::Array(vec![literal(x, a)?, literal(y, b)?]))
        }
        _ => None,
    }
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
    if !entry(f) || f.params.len() != args.len() {
        return None;
    }
    let mut call = vec![Value::String(name.clone())];
    for (arg, param) in args.iter().zip(&f.params) {
        call.push(literal(arg, &param.ty)?);
    }
    Some(Value::Array(call))
}

/// Whether the JSONL protocol accepts this test as a literal call.
#[must_use]
pub fn supports_native_request(core: &CoreProgram, test: &TestDecl) -> bool {
    request(core, test).is_some()
}

fn driver(core: &CoreProgram) -> String {
    driver_source(core, "fn response(call: &Arg) -> String { evaluate(call) }")
}

fn driver_source(core: &CoreProgram, response: &str) -> String {
    let mut src = DRIVER.to_owned();
    src.push_str(response);
    src.push_str("\nfn dispatch(name: &str, args: &[Arg]) -> Option<Result<String, &'static str>> {\nuse spec::KayoCanon;\nmatch (name, args) {\n");
    for f in core.fns.iter().filter(|f| entry(f)) {
        let params: Vec<_> = (0..f.params.len()).map(|i| format!("a{i}")).collect();
        let mut args: Vec<_> = params
            .iter()
            .map(|a| format!("Decode::decode({a})?"))
            .collect();
        args.push("&spec::__KayoHooks::__evaluation()".into());
        if f.decreases.is_some() {
            args.push("None".into());
        }
        let _ = writeln!(
            src,
            "({:?}, [{}]) => Some(spec::__kayo_fn_{}({}).map(|v| v.kayo_canon())),",
            f.name,
            params.join(", "),
            rust_ident(&f.name),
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
        "kayo-native-runner/1",
        world,
        version,
        runtime,
        FLOAT,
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

fn cache_dir() -> Result<PathBuf, String> {
    std::env::var_os("KAYO_NATIVE_RUNNER_CACHE")
        .map(PathBuf::from)
        .or_else(|| std::env::home_dir().map(|home| home.join(".cache/kayo/native-runners")))
        .ok_or_else(|| "no native runner cache directory".to_owned())
}

fn compile(dir: &Path, lib: &str, driver: &str) -> Result<(), String> {
    for (name, src, output, flags) in [
        ("libspec.rs", lib, dir.join("libspec.rlib"), LIB_FLAGS),
        ("driver.rs", driver, dir.join("runner"), DRIVER_FLAGS),
    ] {
        let path = dir.join(name);
        fs::write(&path, src).map_err(|e| e.to_string())?;
        let out = native_rustc(dir)?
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

fn cached(
    root: &Path,
    key: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let dest = root.join(key);
    let runner = dest.join("runner");
    if !runner.is_file() {
        fs::create_dir_all(root).map_err(|e| e.to_string())?;
        let tmp = tempfile::tempdir_in(root).map_err(|e| e.to_string())?;
        let publish = tmp.path().join("publish");
        fs::create_dir(&publish).map_err(|e| e.to_string())?;
        build(tmp.path())?;
        fs::rename(tmp.path().join("runner"), publish.join("runner")).map_err(|e| e.to_string())?;
        if let Err(e) = fs::rename(&publish, &dest)
            && !runner.is_file()
        {
            return Err(format!("publish native runner: {e}"));
        }
    }
    Ok(runner)
}

fn run<T: serde::de::DeserializeOwned>(path: &Path, calls: &[Value]) -> Result<Vec<T>, String> {
    let mut input = serde_json::to_vec(calls).map_err(|e| e.to_string())?;
    input.push(b'\n');
    let out = ProcessSpec::new(path)
        .stdin_bytes(input)
        .run()
        .map_err(|e| e.to_string())?;
    if !out.success() {
        return Err(format!(
            "native runner {}: {}",
            out.status,
            out.stderr_lossy()
        ));
    }
    let stdout = std::str::from_utf8(&out.stdout).map_err(|e| e.to_string())?;
    let results: Vec<_> = stdout
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()
        .map_err(|e| format!("native runner output: {e}"))?;
    if results.len() != calls.len() {
        return Err(format!(
            "native runner returned {} outcomes for {} calls",
            results.len(),
            calls.len()
        ));
    }
    Ok(results)
}

pub(super) fn evaluate(core: &CoreProgram, tests: &[&TestDecl]) -> Option<Vec<CanonicalOutcome>> {
    let calls = tests
        .iter()
        .map(|t| request(core, t))
        .collect::<Option<Vec<_>>>()?;
    let lib = emit_runner_lib(core);
    if let Err(outcome) = validate_native_lib(core, &lib) {
        return Some(vec![outcome; tests.len()]);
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
    let result = cache_dir()
        .and_then(|root| cached(&root, &key, |dir| compile(dir, &lib, &driver)))
        .and_then(|path| run(&path, &calls));
    Some(result.unwrap_or_else(|message| vec![CanonicalOutcome::Error { message }; tests.len()]))
}

const COVERAGE_RESPONSE: &str = r#"
fn response(call: &Arg) -> String {
    let outcome = evaluate(call);
    let mut row = format!("{{\"outcome\":{outcome},\"hits\":[");
    for (i,(slot,count)) in spec::__cov::take().into_iter().enumerate() {
        if i != 0 { row.push(','); }
        write!(row, "[{slot},{count}]").unwrap();
    }
    row.push_str("]}");
    row
}
"#;

#[derive(serde::Deserialize)]
struct Response {
    outcome: CanonicalOutcome,
    hits: Vec<(usize, u32)>,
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
    for field in ["coverage-v1", &base, digest] {
        kayo_cas_core::update_len_prefixed(&mut hash, field.as_bytes());
    }
    Some(format!("{}-cov", hash.finalize().to_hex()))
}

fn cached_locked(
    root: &Path,
    key: &str,
    build: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let runner = root.join(key).join("runner");
    if runner.is_file() {
        return Ok(runner);
    }
    fs::create_dir_all(root).map_err(|e| e.to_string())?;
    let lock = fs::File::options()
        .create(true)
        .append(true)
        .open(root.join(format!("{key}.lock")))
        .map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    cached(root, key, build)
}

/// Runs a batch of literal calls with isolated World-1 counters. Returns `None`
/// for unsupported inputs. Callers can fall back on any build or protocol error.
///
/// # Errors
/// Returns diagnostics for failed compilation, execution or invalid coverage data.
pub fn evaluate_native_coverage(
    core: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &std::collections::BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> Result<Option<Vec<(CanonicalOutcome, RichCaseCoverage)>>, String> {
    if !wasm_hooks.is_empty()
        || core
            .grammars
            .iter()
            .any(|g| g.scanner_machine().is_some() || g.is_data_dependent())
    {
        return Ok(None);
    }
    let Some(calls) = tests
        .iter()
        .map(|t| request(core, t))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    if calls.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let (lib, slots) = emit_coverage_lib(core);
    validate_native_lib(core, &lib).map_err(|e| format!("{e:?}"))?;
    let driver = driver_source(core, COVERAGE_RESPONSE);
    let key = coverage_key(core, &lib, &driver, &slots.digest()).ok_or("rustc unavailable")?;
    let path = cached_locked(&cache_dir()?, &key, |dir| compile(dir, &lib, &driver))?;
    let rows = run::<Response>(&path, &calls)?;
    rows.into_iter()
        .zip(tests)
        .map(|(row, test)| {
            let outcome = super::compare::validate_leg_outcome(
                super::compare::CompareLeg::Native,
                row.outcome,
                Some(test),
            );
            if let CanonicalOutcome::Error { message } = outcome {
                return Err(message);
            }
            let coverage = slots
                .decode(row.hits)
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
    ids: Vec<Option<usize>>,
}

impl MutantSchemata {
    /// Compile all mergeable alternatives together, leaving incompatible slots unassigned.
    ///
    /// # Errors
    /// Returns native policy, compiler and cache diagnostics.
    pub fn build(base: &CoreProgram, mutants: &[&CoreProgram]) -> Result<Option<Self>, String> {
        Self::build_in(base, mutants, &cache_dir()?, compile)
    }

    fn build_in(
        base: &CoreProgram,
        mutants: &[&CoreProgram],
        root: &Path,
        build: impl FnOnce(&Path, &str, &str) -> Result<(), String>,
    ) -> Result<Option<Self>, String> {
        if base
            .grammars
            .iter()
            .any(|g| g.scanner_machine().is_some() || g.is_data_dependent())
        {
            return Ok(None);
        }
        let Some((lib, ids)) = super::backend::native::schemata::emit(base, mutants) else {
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
        Ok(Some(Self { path, ids }))
    }

    /// Dispatch ID for a zero-based index in the original campaign.
    #[must_use]
    pub fn id(&self, index: usize) -> Option<usize> {
        self.ids.get(index).copied().flatten()
    }

    /// Run one frontier of a campaign in parallel, preserving input order.
    ///
    /// # Errors
    /// Returns a diagnostic for unsupported calls, invalid output or worker failures.
    pub fn batch(
        &self,
        base: &CoreProgram,
        tests: &[(usize, &TestDecl)],
    ) -> Result<Vec<CanonicalOutcome>, String> {
        let calls = tests
            .iter()
            .map(|(id, t)| {
                let call = request(base, t).ok_or("unsupported mutation vector")?;
                Ok(Value::Array(vec![Value::String(id.to_string()), call]))
            })
            .collect::<Result<Vec<_>, &str>>()?;
        let outputs = run::<CanonicalOutcome>(&self.path, &calls)?;
        outputs
            .into_iter()
            .zip(tests)
            .map(|(out, (_, t))| {
                match super::compare::validate_leg_outcome(
                    super::compare::CompareLeg::Native,
                    out,
                    Some(t),
                ) {
                    CanonicalOutcome::Error { message } => Err(message),
                    outcome => Ok(outcome),
                }
            })
            .collect()
    }
}

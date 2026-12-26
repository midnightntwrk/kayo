//! `KayoRefineChallenge` verification of a `kayo2lean v2` package.
//!
//! Only `kayo-v2.toml`, `comparator.json`, `Pkg.Spec`, `Pkg.Impl` and `Pkg.Challenge` are copied
//! from the package into a fresh staging directory. The harness writes `lean-toolchain`,
//! `lakefile.lean` and `lake-manifest.json` there itself, resolving `kayo-prelude` and
//! `kayo-plausible` to the trusted checkouts, and checks that resolution before any `lake` runs;
//! a package `lakefile.lean`, `lake-manifest.json`, `Pkg.Gen` or `.lake` is never read.
//!
//! Every `lake` invocation runs inside `bwrap` with the profile of `lake comparator`: read-only
//! root, staging tree and dependencies, covered home and temporary directories, no network, and
//! a cleared environment. The trusted dependencies are built first in their own checkouts, with
//! only their own `.lake` writable and no package file in their working tree; every staging `lake` run then
//! binds them read-only and may write only inside the fresh staging directory. The staging
//! dependency build may write `stage/.lake`; the trusted module build only
//! `stage/.lake/build`; the prover build
//! (`Pkg/Proofs.lean` and `Pkg/Sidecar/**/*.lean`, linted with the prover allow-list first)
//! only `stage/.lake/build`, with every file the trusted builds left in `stage/.lake` (Lake's
//! cached configuration included) bound read-only on top. After the prover build every frozen
//! file must be unchanged and every new file under `stage/.lake` must be a build output of a
//! prover module; the frozen files are checked again after `lake comparator [--paranoid]` and
//! after the read-only `leanexport` that the frozen 6-tuple is computed from. The claim digest
//! normalizes the package root only when every exported constant under it was declared by a
//! module the package built, as a read-only probe of the package's `.lake/build/lib/lean` finds.
//! A sidecar premise is proved only when its `thm_e2e_discharged_*` theorem was accepted in this
//! same comparator run.

use super::super::TOOLCHAIN;
use super::super::stmt_digest::{ExportIndex, LeanName};
use super::super::v2::{
    V2Manifest, check_lean_root, header_imports, lint_v2_prover_source, lint_v2_source,
    proof_only_mentions, v2_lake_manifest, v2_lakefile,
};
use super::{
    AuditSummary, BUNDLED_KERNELS, PERMITTED_AXIOMS, ResolvedManifest, Sandbox, check_toolchain,
    checked_output, collect_lean_files, declares_module, executable_digest, lake_command,
    lake_comparator, module_targets, private_cache, proc_err, sandbox_required, stdlib_opaques,
    toolchain_bin, trusted_prelude, validate_lake_comparator_json, verify_prelude_resolution,
};
use crate::lang::cache::FrozenSixTuple;
use crate::lang::span::LangError;
use crate::lang::v2_store::ToolchainDigest;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};

/// Trust status of a premise after a comparator run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum PremiseStatus {
    /// Unproved assumption.
    Assumed,
    /// Discharged by a sidecar theorem accepted in the same comparator run.
    Proved,
}

/// Outcome of [`verify_refine_challenge`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefineVerdict {
    /// Comparator evidence.
    pub summary: AuditSummary,
    /// Frozen 6-tuple recomputed by this run.
    pub six: FrozenSixTuple,
    /// Status of every premise a sidecar targets.
    pub premises: BTreeMap<String, PremiseStatus>,
    /// Number of constants in the statement cone.
    pub stmt_cone_len: usize,
    /// BLAKE3 digest of the trusted `Pkg.Challenge` `.olean` that was judged.
    pub challenge_olean: String,
}

fn other(detail: impl Into<String>) -> Error {
    Error::other(detail.into())
}

fn lang_err(err: &Error) -> LangError {
    LangError::Backend {
        backend: "lean",
        detail: err.to_string(),
    }
}

/// Files of the package root that the trusted harness copies from the package. Every other
/// root file the staged build reads (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`)
/// is written by the harness.
const TRUSTED_ROOT_FILES: [&str; 2] = ["kayo-v2.toml", "comparator.json"];

/// Modules of `Pkg` copied from the package and built before any prover code is read.
const FROZEN_MODULES: [&str; 3] = ["Spec", "Impl", "Challenge"];

fn read_manifest(dir: &Path) -> io::Result<V2Manifest> {
    let manifest: V2Manifest = toml::from_str(&fs::read_to_string(dir.join("kayo-v2.toml"))?)
        .map_err(|e| other(format!("invalid kayo-v2.toml: {e}")))?;
    let pkg = &manifest.package;
    check_lean_root(pkg).map_err(|e| other(format!("invalid v2 package name: {e}")))?;
    if manifest.challenge_module != format!("{pkg}.Challenge")
        || manifest.solution_module != format!("{pkg}.Proofs")
    {
        return Err(other(
            "kayo-v2.toml names a challenge or solution module outside its package",
        ));
    }
    Ok(manifest)
}

fn is_prover_file(rel: &str, pkg: &str) -> bool {
    rel == format!("{pkg}/Proofs.lean") || rel.starts_with(&format!("{pkg}/Sidecar/"))
}

/// Source policy of every Lean module of package `pkg` in `dir`.
///
/// Prover-owned modules (`Pkg/Proofs.lean`, `Pkg/Sidecar/**`) get [`lint_v2_prover_source`],
/// every other module [`lint_v2_source`]. `import all` (with any modifiers) is only allowed on
/// the own `Pkg.Impl` from `Pkg.Proofs` or `Pkg.Gen`.
///
/// # Errors
/// Returns the list of violations.
pub fn lint_v2_package(dir: &Path, manifest: &V2Manifest) -> io::Result<()> {
    let pkg = &manifest.package;
    let mut files = Vec::new();
    collect_lean_files(dir, &mut files)?;
    let mut violations = Vec::new();
    let challenge_path = dir.join(pkg).join("Challenge.lean");
    let own_impl = format!("{pkg}.Impl");
    for path in files {
        let rel = path
            .strip_prefix(dir)
            .unwrap_or(&path)
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(&path)?;
        if is_prover_file(&rel, pkg) {
            violations.extend(lint_v2_prover_source(&rel, &src));
        } else {
            violations.extend(lint_v2_source(&rel, &src));
        }
        let may_import_all =
            rel == format!("{pkg}/Proofs.lean") || rel == format!("{pkg}/Gen.lean");
        for import in header_imports(&src).into_iter().filter(|i| i.all) {
            if !may_import_all || import.module != own_impl {
                violations.push(format!(
                    "{rel}: `import all {}` is only allowed on the own Impl in Proofs/Gen",
                    import.module
                ));
            }
        }
        if path == challenge_path {
            let leaked = proof_only_mentions(&src, pkg, &manifest.proof_only);
            if !leaked.is_empty() {
                violations.push(format!("{rel} names #[proof_only] relation(s) {leaked:?}"));
            }
        }
    }
    if declares_module(dir, "KayoPrelude")? {
        violations.push("package shadows the trusted KayoPrelude module".to_owned());
    }
    if violations.is_empty() {
        Ok(())
    } else {
        violations.sort();
        violations.dedup();
        Err(other(format!(
            "kayo2lean v2 policy rejected the package:\n  - {}",
            violations.join("\n  - ")
        )))
    }
}

fn copy_regular(src: &Path, dst: &Path) -> io::Result<()> {
    let meta = fs::symlink_metadata(src)?;
    if !meta.file_type().is_file() {
        return Err(other(format!(
            "{} is not a regular file",
            src.display()
        )));
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::copy(src, dst)?;
    Ok(())
}

/// Trusted staging copy of a package, removed on drop.
struct Staging {
    _tmp: tempfile::TempDir,
    dir: PathBuf,
    /// Trusted `kayo-prelude` checkout the staged manifest resolves.
    prelude: PathBuf,
    /// Trusted `kayo-plausible` checkout the staged manifest resolves, when shipped.
    plausible: Option<PathBuf>,
}

/// The `kayo-plausible` checkout shipped with this toolchain, if any.
fn trusted_plausible() -> Option<PathBuf> {
    kayo_process::find_repo_resource(Some("KAYO_PLAUSIBLE_DIR"), "lean/kayo-plausible")
        .and_then(|p| p.canonicalize().ok())
        .filter(|p| p.join("lakefile.toml").is_file())
}

/// Stage the trusted files of package `pkg` from `dir` and write the harness-owned Lake
/// configuration next to them: `lean-toolchain` ([`TOOLCHAIN`]), `lakefile.lean` and a
/// `lake-manifest.json` resolving the prelude (and `KayoPlausible`) to the trusted checkouts.
fn stage_trusted(dir: &Path, pkg: &str) -> io::Result<Staging> {
    let tmp = tempfile::Builder::new()
        .prefix("kayo-v2-stage-")
        .tempdir()?;
    let stage = tmp.path().canonicalize()?.join("pkg");
    fs::create_dir_all(stage.join(".lake"))?;
    let files = TRUSTED_ROOT_FILES
        .iter()
        .map(|f| (*f).to_owned())
        .chain(FROZEN_MODULES.iter().map(|m| format!("{pkg}/{m}.lean")));
    for rel in files {
        let src = dir.join(&rel);
        match fs::symlink_metadata(&src) {
            Ok(_) => copy_regular(&src, &stage.join(&rel))?,
            Err(e) => return Err(other(format!("trusted package file {rel}: {e}"))),
        }
    }
    let prelude = trusted_prelude()?;
    let plausible = trusted_plausible();
    let lang = |e: LangError| other(e.to_string());
    fs::write(stage.join("lean-toolchain"), format!("{TOOLCHAIN}\n"))?;
    fs::write(
        stage.join("lakefile.lean"),
        v2_lakefile(pkg, &prelude, plausible.as_deref(), false).map_err(lang)?,
    )?;
    fs::write(
        stage.join("lake-manifest.json"),
        v2_lake_manifest(pkg, &prelude, plausible.as_deref()).map_err(lang)?,
    )?;
    Ok(Staging {
        _tmp: tmp,
        dir: stage,
        prelude,
        plausible,
    })
}

fn collect_sidecars(dir: &Path, rel: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir.join(rel))? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let child = rel.join(entry.file_name());
        if ty.is_symlink() {
            return Err(other(format!(
                "prover file {} is a symbolic link",
                child.display()
            )));
        }
        if ty.is_dir() {
            collect_sidecars(dir, &child, out)?;
        } else if ty.is_file() && child.extension().is_some_and(|e| e == "lean") {
            out.push(child);
        }
    }
    Ok(())
}

/// The prover-owned files of `pkg` in `dir`: `Pkg/Proofs.lean` and `Pkg/Sidecar/**/*.lean`.
fn prover_files(dir: &Path, pkg: &str) -> io::Result<Vec<PathBuf>> {
    let mut out = vec![PathBuf::from(pkg).join("Proofs.lean")];
    let sidecar = PathBuf::from(pkg).join("Sidecar");
    match fs::symlink_metadata(dir.join(&sidecar)) {
        Ok(meta) if meta.file_type().is_dir() => collect_sidecars(dir, &sidecar, &mut out)?,
        Ok(_) => return Err(other(format!("{} is not a directory", sidecar.display()))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    out.sort();
    Ok(out)
}

/// BLAKE3 digest of every regular file under `root` (nothing when `root` is missing). Any
/// symbolic link or special file fails closed.
fn snapshot_tree(root: &Path) -> io::Result<BTreeMap<PathBuf, String>> {
    fn walk(dir: &Path, out: &mut BTreeMap<PathBuf, String>) -> io::Result<()> {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            let ty = entry.file_type()?;
            if ty.is_dir() {
                walk(&path, out)?;
            } else if ty.is_file() {
                let digest = blake3::hash(&fs::read(&path)?).to_hex().to_string();
                out.insert(path, digest);
            } else {
                return Err(other(format!(
                    "build tree entry {} is not a regular file or directory",
                    path.display()
                )));
            }
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    match fs::symlink_metadata(root) {
        Ok(meta) if meta.file_type().is_dir() => walk(root, &mut out)?,
        Ok(_) => {
            return Err(other(format!(
                "{} is not a directory",
                root.display()
            )));
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    Ok(out)
}

/// Every file of `stage/.lake` after the trusted builds, which must contain the trusted
/// `Challenge.olean`.
fn frozen_artifacts(stage: &Path, pkg: &str) -> io::Result<BTreeMap<PathBuf, String>> {
    let out = snapshot_tree(&stage.join(".lake"))?;
    let challenge = challenge_olean_path(stage, pkg);
    if !out.contains_key(&challenge) {
        return Err(other("trusted build produced no Challenge.olean"));
    }
    Ok(out)
}

fn challenge_olean_path(stage: &Path, pkg: &str) -> PathBuf {
    stage
        .join(".lake/build/lib/lean")
        .join(pkg)
        .join("Challenge.olean")
}

/// Whether `path` is a build output of a prover module of `pkg` (`Pkg.Proofs`,
/// `Pkg.Sidecar.**`) in the staging build directory.
fn is_prover_output(stage: &Path, pkg: &str, path: &Path) -> bool {
    let build = stage.join(".lake/build");
    let Ok(rel) = path.strip_prefix(&build) else {
        return false;
    };
    let Some(rest) = rel
        .strip_prefix(Path::new("lib/lean").join(pkg))
        .or_else(|_| rel.strip_prefix(Path::new("ir").join(pkg)))
        .ok()
    else {
        return false;
    };
    let mut parts = rest.components().map(|c| c.as_os_str().to_string_lossy());
    match (parts.next(), parts.next()) {
        (Some(dir), Some(_)) => dir == "Sidecar",
        (Some(file), None) => file.split('.').next() == Some("Proofs") && file != "Proofs",
        _ => false,
    }
}

/// Which files of `stage/.lake` may differ from the frozen snapshot after a step.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NewFiles {
    /// Only build outputs of prover modules may appear.
    ProverOutputs,
    /// Any new file may appear (a trusted step that writes its own outputs).
    Any,
}

fn check_frozen(
    stage: &Path,
    pkg: &str,
    frozen: &BTreeMap<PathBuf, String>,
    after: &str,
) -> io::Result<()> {
    check_lake_tree(stage, pkg, frozen, after, NewFiles::ProverOutputs)
}

/// Fail unless every frozen file of `stage/.lake` is unchanged and every other file is allowed
/// by `new`.
fn check_lake_tree(
    stage: &Path,
    pkg: &str,
    frozen: &BTreeMap<PathBuf, String>,
    after: &str,
    new: NewFiles,
) -> io::Result<()> {
    let now = snapshot_tree(&stage.join(".lake"))?;
    let shown = |p: &PathBuf| p.strip_prefix(stage).unwrap_or(p).display().to_string();
    let changed: BTreeSet<String> = frozen
        .iter()
        .filter(|(p, d)| now.get(*p) != Some(*d))
        .map(|(p, _)| shown(p))
        .collect();
    if !changed.is_empty() {
        return Err(other(format!(
            "trusted build artifacts changed after {after}: {}",
            changed.into_iter().collect::<Vec<_>>().join(", ")
        )));
    }
    if new == NewFiles::ProverOutputs {
        let unexpected: Vec<String> = now
            .keys()
            .filter(|p| !frozen.contains_key(*p) && !is_prover_output(stage, pkg, p))
            .map(shown)
            .collect();
        if !unexpected.is_empty() {
            return Err(other(format!(
                "unexpected build files appeared after {after}: {}",
                unexpected.join(", ")
            )));
        }
    }
    Ok(())
}

/// Directories of every package Lake resolved for `stage`, which the sandbox binds read-only.
fn resolved_package_dirs(stage: &Path) -> io::Result<Vec<PathBuf>> {
    let manifest: ResolvedManifest =
        serde_json::from_slice(&fs::read(stage.join("lake-manifest.json"))?)
            .map_err(Error::other)?;
    let packages_dir = manifest.packages_dir();
    manifest
        .packages
        .iter()
        .map(|package| {
            let name = package.name.trim_matches(['«', '»']);
            stage
                .join(
                    package
                        .dir
                        .clone()
                        .unwrap_or_else(|| packages_dir.join(name)),
                )
                .canonicalize()
        })
        .collect()
}

/// Mounts of one sandboxed `lake` run on top of the read-only `lake comparator` profile.
#[derive(Default)]
pub(super) struct LakeMounts<'a> {
    /// Directories bound read-only in addition to the toolchain, the resolved dependencies and
    /// the working directory.
    pub(super) readable: Vec<PathBuf>,
    /// Directories bound writable.
    pub(super) writable: Vec<PathBuf>,
    /// Files and directories bound read-only on top of `writable`.
    pub(super) sealed: Vec<PathBuf>,
    /// Files bound read-only on top of `writable`.
    pub(super) frozen: Option<&'a BTreeMap<PathBuf, String>>,
    /// Directories replaced by an empty, discarded tmpfs.
    pub(super) scratch: Vec<PathBuf>,
    /// Environment variables set for the tool, on top of the profile's own.
    pub(super) env: Vec<(String, OsString)>,
}

/// Run `lake <args>` in `dir` under the `lake comparator` sandbox profile: read-only root,
/// covered `/home`, `/root`, `/run`, `/tmp` and `/var`, no network or other namespaces, a
/// cleared environment, and the toolchain, the resolved dependencies and `dir` bound
/// read-only. Only the directories of `mounts.writable` are writable, every file of
/// `mounts.frozen` is bound read-only on top of them, and each directory of `mounts.scratch` is
/// an empty tmpfs.
///
/// Without the sandbox (only on explicit opt-out) `lake` runs directly. Fails closed when the
/// sandbox is required and `bwrap` is unavailable. Returns the output and whether the command
/// ran sandboxed.
fn sandboxed_lake(
    dir: &Path,
    args: &[String],
    mounts: &LakeMounts<'_>,
) -> io::Result<(kayo_process::ProcessOutput, bool)> {
    let lake = toolchain_bin()?.join("lake");
    let (spec, sandboxed) = sandboxed_tool(dir, &lake, args, mounts)?;
    let out = spec
        .timeout(std::time::Duration::from_secs(600))
        .run()
        .map_err(proc_err)?;
    Ok((out, sandboxed))
}

/// Directory beside the stage `dir` that stands for the artifact cache of Lake.
///
/// The stage is in a private temporary directory, where nothing creates it.
fn cache_dir(dir: &Path) -> PathBuf {
    dir.with_file_name("cache")
}

/// Lake command for `lake comparator` in `stage`.
fn comparator_command(stage: &Path) -> kayo_process::ProcessSpec {
    private_cache(cache_dir(stage))
        .into_iter()
        .fold(lake_command().current_dir(stage), |spec, (name, value)| spec.env(name, value))
}

/// Process running the toolchain executable `tool` with `args` in `dir` under the profile of
/// [`sandboxed_lake`], and whether it is sandboxed.
pub(super) fn sandboxed_tool(
    dir: &Path,
    tool: &Path,
    args: &[String],
    mounts: &LakeMounts<'_>,
) -> io::Result<(kayo_process::ProcessSpec, bool)> {
    let resolved = if dir.join("lake-manifest.json").is_file() {
        resolved_package_dirs(dir)?
    } else {
        Vec::new()
    };
    sandboxed_command(dir, tool, args, &resolved, &cache_dir(dir), mounts)
}

/// [`sandboxed_tool`] with the directories `resolved` bound read-only instead of those that the
/// manifest of `dir` names, and with the empty or missing directory `cache` as the artifact cache
/// of Lake.
pub(super) fn sandboxed_command(
    dir: &Path,
    tool: &Path,
    args: &[String],
    resolved: &[PathBuf],
    cache: &Path,
    mounts: &LakeMounts<'_>,
) -> io::Result<(kayo_process::ProcessSpec, bool)> {
    let bin = toolchain_bin()?;
    let mut env = private_cache(cache.to_owned());
    env.extend(mounts.env.iter().cloned());
    if !sandbox_required() {
        let mut spec = kayo_process::ProcessSpec::new(tool)
            .current_dir(dir)
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .args(args);
        for (key, value) in &env {
            spec = spec.env(key, value);
        }
        return Ok((spec, false));
    }
    let sandbox = Sandbox::resolve().map_err(|e| {
        other(format!(
            "every lake run on audited code must run inside bwrap and no sandbox is available ({e}); set {}=1 only to opt out explicitly",
            super::KAYO_LEAN_NO_SANDBOX_ENV
        ))
    })?;
    let toolchain_root = bin.parent().unwrap_or(&bin).to_path_buf();
    let mut bwrap_cmd: Vec<OsString> = vec!["-i".into(), sandbox.bwrap.into_os_string()];
    bwrap_cmd.extend(
        [
            "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root", "--tmpfs",
            "/run/user", "--tmpfs", "/tmp", "--dir", "/tmp/home", "--dev", "/dev", "--proc",
            "/proc", "--clearenv", "--tmpfs", "/run", "--tmpfs", "/var",
        ]
        .map(OsString::from),
    );
    let mut readable = vec![toolchain_root];
    readable.extend(resolved.iter().cloned());
    readable.extend(mounts.readable.iter().cloned());
    readable.push(dir.to_path_buf());
    let mut bind = |flag: &str, path: &Path| {
        bwrap_cmd.extend([
            OsString::from(flag),
            path.as_os_str().to_owned(),
            path.as_os_str().to_owned(),
        ]);
    };
    for path in &readable {
        bind("--ro-bind", path);
    }
    for path in &mounts.writable {
        bind("--bind", path);
    }
    for path in mounts.frozen.into_iter().flat_map(BTreeMap::keys) {
        if mounts.writable.iter().any(|w| path.starts_with(w)) {
            bind("--ro-bind", path);
        }
    }
    for path in &mounts.sealed {
        bind("--ro-bind", path);
    }
    for path in &mounts.scratch {
        bwrap_cmd.extend([OsString::from("--tmpfs"), path.as_os_str().to_owned()]);
    }
    let path_var = kayo_process::env_config::path_env().unwrap_or_default();
    let mut path_dirs = vec![bin.clone()];
    path_dirs.extend(std::env::split_paths(&path_var));
    let path_var = std::env::join_paths(path_dirs).map_err(Error::other)?;
    for (key, value) in &env {
        bwrap_cmd.extend([OsString::from("--setenv"), key.into(), value.clone()]);
    }
    bwrap_cmd.extend(
        [
            OsString::from("--setenv"),
            "PATH".into(),
            path_var,
            "--setenv".into(),
            "ELAN_TOOLCHAIN".into(),
            TOOLCHAIN.into(),
            "--setenv".into(),
            "LEAN_ABORT_ON_PANIC".into(),
            "1".into(),
            "--setenv".into(),
            "HOME".into(),
            "/tmp/home".into(),
            "--unshare-all".into(),
            "--die-with-parent".into(),
            "--new-session".into(),
            "--chdir".into(),
            dir.as_os_str().to_owned(),
            "--".into(),
            tool.as_os_str().to_owned(),
        ]
        .into_iter()
        .chain(args.iter().map(OsString::from)),
    );
    let spec = kayo_process::ProcessSpec::new(&sandbox.env)
        .args(bwrap_cmd)
        .current_dir(dir);
    Ok((spec, true))
}

/// Build the trusted dependencies in their own checkouts, each inside `bwrap` with only its own
/// `.lake` writable. No package file is in the working tree of these builds, and every later
/// `lake` run binds the dependencies read-only.
fn build_trusted_dependencies(prelude: &Path, plausible: Option<&Path>) -> io::Result<()> {
    for (dep, target) in std::iter::once((prelude, "KayoPrelude"))
        .chain(plausible.map(|p| (p, "KayoPlausible")))
    {
        let dot_lake = dep.join(".lake");
        fs::create_dir_all(&dot_lake)?;
        let (out, _) = sandboxed_lake(
            dep,
            &["build".to_owned(), target.to_owned()],
            &LakeMounts {
                writable: vec![dot_lake.canonicalize()?],
                ..LakeMounts::default()
            },
        )?;
        checked_output(&out, &format!("lake build {target} (trusted dependency, sandboxed)"))?;
    }
    Ok(())
}

fn leanexport_args(module: &str, roots: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut args = vec![
        "env".to_owned(),
        "leanexport".to_owned(),
        module.to_owned(),
        "--".to_owned(),
    ];
    args.extend(roots);
    args
}

fn export_output(out: kayo_process::ProcessOutput, module: &str) -> io::Result<String> {
    if !out.success() {
        return Err(other(format!(
            "leanexport {module} failed ({}): {}",
            out.status,
            out.stderr_lossy()
        )));
    }
    String::from_utf8(out.stdout).map_err(|e| other(format!("non-UTF8 leanexport output: {e}")))
}

/// `leanexport` of `module` from the staged package, with nothing writable.
fn export_to_string(
    stage: &Path,
    module: &str,
    roots: &BTreeSet<&String>,
) -> io::Result<(String, bool)> {
    let args = leanexport_args(module, roots.iter().map(|r| (*r).clone()));
    let (out, sandboxed) = sandboxed_lake(stage, &args, &LakeMounts::default())?;
    Ok((export_output(out, module)?, sandboxed))
}

/// `LEAN_PATH` of the Lake package in `dir`: its own `.lake/build/lib/lean`, then that of every
/// dependency resolved by `lake-manifest.json`.
fn package_lean_path(dir: &Path) -> io::Result<OsString> {
    let mut lean_path = vec![dir.join(LAKE_LEAN_LIB_DIR)];
    lean_path.extend(
        resolved_package_dirs(dir)?
            .into_iter()
            .map(|d| d.join(LAKE_LEAN_LIB_DIR)),
    );
    std::env::join_paths(lean_path).map_err(Error::other)
}

pub(super) const TRUSTED_IMPORTS: &str = "import Init\nimport Std\nimport Lean\n";

/// Prints a name as the JSON array read by [`LeanName`].
pub(super) const NAME_PARTS_HEADER: &str = "open Lean

partial def kayoNameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (kayoNameParts p).push (toJson s)
  | .num p n => (kayoNameParts p).push (toJson n)
";

/// Marker of the result line of [`PACKAGE_OWNED_PROBE`].
const PACKAGE_OWNED_MARKER: &str = "KAYO_PACKAGE_OWNED ";

/// Lean program of [`collect_package_owned_constants`], after [`NAME_PARTS_HEADER`].
/// It imports the module named by `KAYO_OWNED_MODULE` without loading environment extensions or
/// plugins, so no code of the package runs, and prints every constant of each imported module
/// whose `.olean` resolves strictly inside `.lake/build/lib/lean` of the working directory, as
/// name component lists.
pub(super) const PACKAGE_OWNED_PROBE: &str = r#"
#eval show CoreM Unit from do
  let trusted ← kayoTrusted (← getEnv)
  let some text ← IO.getEnv "KAYO_OWNED_MODULE"
    | throwError "KAYO_OWNED_MODULE is not set"
  let some path ← IO.getEnv "KAYO_OWNED_SEARCH_PATH"
    | throwError "KAYO_OWNED_SEARCH_PATH is not set"
  initSearchPath (← getBuildDir) (System.SearchPath.parse path)
  let root := text.toName
  let lib ← IO.FS.realPath ((← IO.currentDir) / ".lake" / "build" / "lib" / "lean")
  let libPrefix := lib.toString ++ System.FilePath.pathSeparator.toString
  let env ← importModules #[{ module := root }] {} 0 (loadExts := false)
  let origins ← kayoCheckOrigins trusted env
  let mut rootOwned := false
  let mut constants : Array Json := #[]
  for m in env.header.moduleNames, data in env.header.moduleData, origin in origins do
    if origin.canonical.toString.startsWith libPrefix then
      rootOwned := rootOwned || m == root
      for c in data.constNames do
        constants := constants.push (Json.arr (kayoNameParts c))
  IO.println ("KAYO_PACKAGE_OWNED " ++
    (Json.mkObj [("root_owned", toJson rootOwned), ("constants", Json.arr constants)]).compress)
"#;

/// Constants declared by the modules that the Lake package in `dir` built itself: every
/// constant of a module in the import closure of `module` whose `.olean` resolves strictly
/// inside `dir/.lake/build/lib/lean`, never one of the toolchain (`Init`, `Std`, `Lean`) or of
/// a dependency, whose artifacts live in their own package directories.
///
/// The probe runs the pinned `lean` inside the read-only `bwrap` profile of the v2 harness with
/// nothing writable. It installs the package search path after the toolchain header is loaded
/// and imports the package without environment extensions, so no package code runs.
///
/// # Errors
/// Fails closed when the sandbox is required and unavailable, the probe fails, or `module`
/// itself does not resolve inside `dir/.lake/build/lib/lean`.
fn collect_package_owned_constants(dir: &Path, module: &str) -> io::Result<BTreeSet<LeanName>> {
    #[derive(serde::Deserialize)]
    struct Probe {
        root_owned: bool,
        constants: BTreeSet<LeanName>,
    }
    let dir = dir.canonicalize()?;
    let mounts = LakeMounts {
        env: vec![
            ("KAYO_OWNED_SEARCH_PATH".to_owned(), package_lean_path(&dir)?),
            ("KAYO_OWNED_MODULE".to_owned(), module.into()),
        ],
        ..LakeMounts::default()
    };
    let lean = toolchain_bin()?.join("lean");
    let (spec, _) = sandboxed_tool(&dir, &lean, &["--stdin".to_owned()], &mounts)?;
    let out = spec
        .env_remove("LEAN_PATH")
        .stdin_bytes(
            [
                TRUSTED_IMPORTS,
                NAME_PARTS_HEADER,
                super::PROVENANCE,
                PACKAGE_OWNED_PROBE,
            ]
            .concat(),
        )
        .timeout(std::time::Duration::from_secs(600))
        .run()
        .map_err(proc_err)?;
    let stdout = out.stdout_lossy();
    let lines: Vec<&str> = stdout
        .lines()
        .filter_map(|l| l.strip_prefix(PACKAGE_OWNED_MARKER))
        .collect();
    let [line] = lines.as_slice() else {
        return Err(other(format!(
            "package ownership probe of `{module}` failed ({}): {stdout}{}",
            out.status,
            out.stderr_lossy()
        )));
    };
    if !out.success() {
        return Err(other(format!(
            "package ownership probe of `{module}` failed ({}): {}",
            out.status,
            out.stderr_lossy()
        )));
    }
    let probe: Probe = serde_json::from_str(line)
        .map_err(|e| other(format!("malformed package ownership probe output: {e}")))?;
    if !probe.root_owned {
        return Err(other(format!(
            "`{module}` does not resolve to an .olean inside the package's {LAKE_LEAN_LIB_DIR}"
        )));
    }
    Ok(probe.constants)
}

/// Statement exports of a chain gate, taken by [`export_chain_gate_digests`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainGateExports {
    /// `leanexport` of the solution module over the solution roots.
    pub solution: String,
    /// `leanexport` of the challenge module over the frozen theorems.
    pub challenge: String,
    /// BLAKE3 digest of every file of the gate's `.lake` that both exports read, keyed by the
    /// path relative to the gate directory.
    pub artifacts: BTreeMap<String, String>,
    /// [`ChainGateExports::lake_config_digest`] of the gate, identical before and after both
    /// exports.
    pub dep_manifest_digest: kayo_cas_core::ContentDigest,
    /// Whether both exports ran inside `bwrap`.
    pub sandboxed: bool,
}

/// Build directory of a Lake package, relative to the package directory, that the pinned
/// toolchain uses when the package configuration does not relocate it.
const LAKE_LEAN_LIB_DIR: &str = ".lake/build/lib/lean";

/// Lake configuration keys that relocate where a package's build artifacts or dependencies
/// live, or let Lake restore artifacts from a cache outside the package.
const LAKE_RELOCATION_KEYS: [&str; 5] = [
    "buildDir",
    "leanLibDir",
    "packagesDir",
    "enableArtifactCache",
    "restoreAllArtifacts",
];

/// Identifier components that a chain-gate `lakefile.lean` must not contain: anything that
/// runs code, reads the environment or the Lake invocation while the configuration is
/// elaborated, or defines syntax that could spell a relocation key.
const LAKEFILE_LEAN_BANNED: [&str; 22] = [
    "macro",
    "macro_rules",
    "syntax",
    "notation",
    "infix",
    "elab",
    "elab_rules",
    "run_io",
    "run_cmd",
    "run_elab",
    "run_meta",
    "eval",
    "initialize",
    "builtin_initialize",
    "getEnv",
    "get_config",
    "__args__",
    "__dir__",
    "implemented_by",
    "extern",
    "IO",
    "System",
];

impl ChainGateExports {
    /// Digest bound into the chain-gate 6-tuple as its `dep_manifest_digest`: the bytes of
    /// `lake-manifest.json` and of the gate's single root Lake configuration (`lakefile.toml`
    /// or `lakefile.lean`), after checking that neither the gate's configuration nor that of
    /// any resolved dependency can relocate its build or make it depend on the environment
    /// ([`check_lake_config`]). The comparator therefore judges exactly the
    /// `.lake/build/lib/lean` artifacts that [`export_chain_gate_digests`] reads.
    ///
    /// # Errors
    /// Fails closed when `lake-manifest.json` is missing, the gate has no or both
    /// configurations, a configuration is not a regular file, or any configuration violates
    /// the policy.
    pub fn lake_config_digest(dir: &Path) -> io::Result<kayo_cas_core::ContentDigest> {
        let manifest = read_regular(&dir.join("lake-manifest.json"))?;
        let configs: Vec<&str> = ["lakefile.lean", "lakefile.toml"]
            .into_iter()
            .filter(|name| fs::symlink_metadata(dir.join(name)).is_ok())
            .collect();
        let name = match configs.as_slice() {
            [one] => *one,
            [] => return Err(other("the chain gate has no lakefile.lean or lakefile.toml")),
            _ => {
                return Err(other(
                    "the chain gate has both lakefile.lean and lakefile.toml; keep exactly one",
                ));
            }
        };
        let config = read_regular(&dir.join(name))?;
        check_lake_config(name, &config).map_err(|why| other(format!("gate {name}: {why}")))?;
        for dep in resolved_package_dirs(dir)? {
            for name in ["lakefile.lean", "lakefile.toml"] {
                let path = dep.join(name);
                if path.exists() {
                    check_lake_config(name, &fs::read(&path)?).map_err(|why| {
                        other(format!("dependency {}: {why}", path.display()))
                    })?;
                }
            }
        }
        let mut encoded = b"kayo/v2/ChainGateLakeConfig/1\0".to_vec();
        for (part, bytes) in [("lake-manifest.json", manifest.as_slice()), (name, config.as_slice())] {
            for field in [part.as_bytes(), bytes] {
                encoded.extend_from_slice(&(field.len() as u64).to_le_bytes());
                encoded.extend_from_slice(field);
            }
        }
        Ok(FrozenSixTuple::dep_manifest_digest(&encoded))
    }
}

/// Bytes of `path`, which must be a regular file and not a symbolic link.
fn read_regular(path: &Path) -> io::Result<Vec<u8>> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        other(format!(
            "{}: {e}",
            path.file_name().unwrap_or_default().to_string_lossy()
        ))
    })?;
    if !meta.file_type().is_file() {
        return Err(other(format!(
            "{} is not a regular file",
            path.file_name().unwrap_or_default().to_string_lossy()
        )));
    }
    fs::read(path)
}

/// Why the Lake configuration `name` (`lakefile.toml` or `lakefile.lean`) with contents `src`
/// could make `lake comparator` judge artifacts outside `.lake/build/lib/lean`, or resolve
/// differently under another environment. A `lakefile.toml` is declarative and only its
/// relocation keys are refused; a `lakefile.lean` is Lean code and additionally must not run
/// code, read the environment, define syntax or import anything but `Lake`.
fn check_lake_config(name: &str, src: &[u8]) -> Result<(), String> {
    fn walk(value: &toml::Value) -> Result<(), String> {
        match value {
            toml::Value::Table(t) => {
                for (key, v) in t {
                    if LAKE_RELOCATION_KEYS.contains(&key.as_str()) {
                        return Err(format!("`{key}` is not allowed in a chain gate"));
                    }
                    walk(v)?;
                }
                Ok(())
            }
            toml::Value::Array(items) => items.iter().try_for_each(walk),
            _ => Ok(()),
        }
    }
    let src = std::str::from_utf8(src).map_err(|e| format!("not UTF-8: {e}"))?;
    if name == "lakefile.toml" {
        let table: toml::Table = toml::from_str(src).map_err(|e| format!("invalid TOML: {e}"))?;
        return walk(&toml::Value::Table(table));
    }
    let code = super::lean_code(src, true);
    for line in code.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        if let Some(at) = words.iter().position(|w| *w == "import")
            && let Some(bad) = words[at + 1..]
                .iter()
                .find(|m| **m != "Lake" && !m.starts_with("Lake."))
        {
            return Err(format!("`import {bad}` is not allowed (only `import Lake`)"));
        }
    }
    for token in code.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if LAKE_RELOCATION_KEYS.contains(&token) {
            return Err(format!("`{token}` is not allowed in a chain gate"));
        }
        if LAKEFILE_LEAN_BANNED.contains(&token) || token.starts_with("unsafe") {
            return Err(format!("banned `{token}`"));
        }
    }
    Ok(())
}

/// BLAKE3 digest of every file of `dir/.lake`, keyed by the path relative to `dir`, as in
/// [`ChainGateExports::artifacts`] (nothing when `.lake` is missing).
///
/// # Errors
/// Fails closed when `dir` cannot be resolved or any `.lake` entry is not a regular file or
/// directory.
pub fn lake_tree_digests(dir: &Path) -> io::Result<BTreeMap<String, String>> {
    let dir = dir.canonicalize()?;
    Ok(relative_digests(&dir, snapshot_tree(&dir.join(".lake"))?))
}

fn relative_digests(dir: &Path, tree: BTreeMap<PathBuf, String>) -> BTreeMap<String, String> {
    tree.into_iter()
        .map(|(p, d)| {
            let rel = p.strip_prefix(dir).unwrap_or(&p).display().to_string();
            (rel, d)
        })
        .collect()
}

/// Export the statements of a chain gate in `dir` for its statement digests.
///
/// Both exports run the pinned toolchain's `leanexport` directly, inside the read-only `bwrap`
/// profile of the v2 harness, with `LEAN_PATH` set to `.lake/build/lib/lean` of the gate and of
/// every dependency resolved by `lake-manifest.json`. Neither Lake nor any package
/// configuration runs, so the environment cannot steer the export to other artifacts, and
/// [`ChainGateExports::lake_config_digest`] guarantees that `lake comparator` judged artifacts
/// in those same directories. Every file of the gate's `.lake`, and the lake configuration
/// digest, must be identical before, between and after the two exports, and the returned
/// [`ChainGateExports::artifacts`] lets the caller bind the exports to the artifacts its own
/// comparator run judged.
///
/// # Errors
/// Fails closed when the toolchain pin differs, the Lake configuration violates the
/// chain-gate policy, the challenge or solution `.olean` is not in the gate's
/// `.lake/build/lib/lean`, the sandbox is required and unavailable, an export fails, or any
/// `.lake` file changes or is not a regular file.
pub fn export_chain_gate_digests(
    dir: &Path,
    solution_module: &str,
    solution_roots: &[String],
    challenge_module: &str,
    theorems: &[String],
) -> io::Result<ChainGateExports> {
    check_toolchain(dir)?;
    let dir = dir.canonicalize()?;
    let dep_manifest_digest = ChainGateExports::lake_config_digest(&dir)?;
    let lib = dir.join(LAKE_LEAN_LIB_DIR);
    for module in [solution_module, challenge_module] {
        let olean = lib.join(format!("{}.olean", module.replace('.', "/")));
        if !fs::symlink_metadata(&olean).is_ok_and(|m| m.file_type().is_file()) {
            return Err(other(format!(
                "`{module}` has no built .olean in the gate's {LAKE_LEAN_LIB_DIR}; a chain gate must build into Lake's default build directory"
            )));
        }
    }
    let lean_path = package_lean_path(&dir)?;
    let before = snapshot_tree(&dir.join(".lake"))?;
    let mounts = LakeMounts {
        env: vec![("LEAN_PATH".to_owned(), lean_path)],
        ..LakeMounts::default()
    };
    let leanexport = toolchain_bin()?.join("leanexport");
    let run = |module: &str, roots: &[String]| -> io::Result<(String, bool)> {
        let mut args = vec![module.to_owned(), "--".to_owned()];
        args.extend(roots.iter().cloned());
        let (spec, sandboxed) = sandboxed_tool(&dir, &leanexport, &args, &mounts)?;
        let out = spec
            .timeout(std::time::Duration::from_secs(600))
            .run()
            .map_err(proc_err)?;
        let text = export_output(out, module)?;
        if snapshot_tree(&dir.join(".lake"))? != before {
            return Err(other(format!(
                "the chain gate's .lake changed while exporting {module}"
            )));
        }
        Ok((text, sandboxed))
    };
    let (solution, sol_sandboxed) = run(solution_module, solution_roots)?;
    let (challenge, chal_sandboxed) = run(challenge_module, theorems)?;
    if ChainGateExports::lake_config_digest(&dir)? != dep_manifest_digest {
        return Err(other(
            "the chain gate's Lake configuration changed while exporting",
        ));
    }
    let artifacts = relative_digests(&dir, before);
    Ok(ChainGateExports {
        solution,
        challenge,
        artifacts,
        dep_manifest_digest,
        sandboxed: sol_sandboxed && chal_sandboxed,
    })
}

/// Executables and shared libraries of the pinned toolchain whose digests form its identity:
/// every tool whose verdict a refinement depends on, the real Lake binary behind a wrapper,
/// and the shared libraries they load.
fn toolchain_files(bin: &Path) -> io::Result<BTreeMap<String, PathBuf>> {
    let mut files = BTreeMap::new();
    for exe in ["lean", "lake", "leanchecker", "leanexport"]
        .into_iter()
        .chain(BUNDLED_KERNELS.iter().map(|k| k.exe))
    {
        let path = bin.join(exe);
        if !path.is_file() {
            return Err(other(format!(
                "pinned toolchain lacks `{exe}` ({})",
                path.display()
            )));
        }
        files.insert(exe.to_owned(), path);
    }
    let lake_orig = bin.join("lake.orig");
    if lake_orig.is_file() {
        files.insert("comparator(lake.orig)".to_owned(), lake_orig);
    } else {
        files.insert("comparator(lake)".to_owned(), bin.join("lake"));
    }
    let lib = bin.parent().unwrap_or(bin).join("lib/lean");
    let mut libs = Vec::new();
    for entry in fs::read_dir(&lib)? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "so" || e == "dylib" || e == "dll") {
            libs.push(path);
        }
    }
    if libs.is_empty() {
        return Err(other(format!(
            "pinned toolchain has no shared libraries in {}",
            lib.display()
        )));
    }
    for path in libs {
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        files.insert(format!("lib/{name}"), path);
    }
    Ok(files)
}

/// Canonical identity of the Lean toolchain that judges a package in `dir`: the resolved
/// `lean-toolchain` pin (which must be [`TOOLCHAIN`]), and the digests of `lean`, `lake`, the
/// Lake binary that implements `lake comparator`, `leanchecker`, `leanexport`, every bundled
/// paranoid kernel and the toolchain's shared libraries, plus `bwrap` when the sandbox is
/// required.
///
/// # Errors
/// Fails closed when the pin differs or is missing, or when any tool is missing.
pub fn compute_toolchain_digest(dir: &Path) -> Result<ToolchainDigest, LangError> {
    toolchain_digest_io(dir).map_err(|e| lang_err(&e))
}

fn toolchain_digest_io(dir: &Path) -> io::Result<ToolchainDigest> {
    check_toolchain(dir)?;
    let bin = toolchain_bin()?;
    let mut tools = BTreeMap::new();
    for (name, path) in toolchain_files(&bin)? {
        tools.insert(name, executable_digest(&path)?);
    }
    if sandbox_required() {
        let sandbox = Sandbox::resolve()?;
        tools.insert("bwrap".to_owned(), executable_digest(&sandbox.bwrap)?);
    }
    Ok(ToolchainDigest::from_lean_toolchain(
        FrozenSixTuple::toolchain_digest(TOOLCHAIN, &tools),
    ))
}

/// Frozen 6-tuple of the solution export `ndjson`, checking the totality and isolation policy
/// of every exported declaration in any namespace (`permitted_opaques` are the exact `opaque`
/// names of the pinned standard library). With `package_owned` (the constants declared by the
/// modules the package built), the claim digest also requires every exported constant under the
/// package root to be one of them ([`ExportIndex::root_normalized_digests_owned`]).
///
/// # Errors
/// Returns an error for malformed exports, policy violations or missing roots.
pub fn six_tuple_from_export(
    ndjson: &str,
    manifest: &V2Manifest,
    toolchain_id: ToolchainDigest,
    comparator_cfg_digest: kayo_cas_core::ContentDigest,
    dep_manifest_digest: kayo_cas_core::ContentDigest,
    permitted_opaques: &BTreeSet<String>,
    package_owned: Option<&BTreeSet<LeanName>>,
) -> io::Result<(FrozenSixTuple, BTreeSet<String>)> {
    let index = ExportIndex::parse(ndjson).map_err(|e| other(e.to_string()))?;
    let violations = index
        .package_violations(permitted_opaques, &PERMITTED_AXIOMS)
        .map_err(|e| other(e.to_string()))?;
    if !violations.is_empty() {
        return Err(other(format!(
            "Lean totality/isolation policy rejected package:\n  - {}",
            violations.join("\n  - ")
        )));
    }
    let stmt = index
        .digests(&manifest.theorems, &manifest.subject_roots)
        .map_err(|e| other(e.to_string()))?;
    let leaked: Vec<&String> = stmt
        .stmt_cone
        .iter()
        .filter(|c| manifest.proof_only.contains(c))
        .collect();
    if !leaked.is_empty() {
        return Err(other(format!(
            "#[proof_only] relation(s) {leaked:?} occur in the frozen statement cone"
        )));
    }
    let bound = |roots: &[String]| -> io::Result<kayo_cas_core::ContentDigest> {
        if roots.is_empty() {
            return Ok(stmt.subject_bound_digest);
        }
        index
            .digests(roots, &manifest.subject_roots)
            .map(|d| d.subject_bound_digest)
            .map_err(|e| other(e.to_string()))
    };
    let claim = index
        .root_normalized_digests_owned(
            &manifest.theorems,
            &manifest.subject_roots,
            &manifest.package,
            package_owned,
        )
        .map_err(|e| other(e.to_string()))?;
    let claim_bound = |roots: &[String]| -> io::Result<kayo_cas_core::ContentDigest> {
        if roots.is_empty() {
            return Ok(claim.subject_bound_digest);
        }
        index
            .root_normalized_digests_owned(
                roots,
                &manifest.subject_roots,
                &manifest.package,
                package_owned,
            )
            .map(|d| d.subject_bound_digest)
            .map_err(|e| other(e.to_string()))
    };
    let six = FrozenSixTuple {
        stmt_digest: stmt.stmt_digest,
        subject_bound_impl: bound(&manifest.impl_roots)?,
        subject_bound_spec: bound(&manifest.spec_roots)?,
        toolchain_id: toolchain_id.content_digest(),
        comparator_cfg_digest,
        dep_manifest_digest,
        claim_digest: crate::lang::backend::lean::claim_digest(
            &claim.stmt_digest,
            &claim_bound(&manifest.impl_roots)?,
            &claim_bound(&manifest.spec_roots)?,
        ),
    };
    Ok((six, stmt.stmt_cone))
}

/// Canonical frozen 6-tuple of the v2 package built in `dir` from the solution export
/// `export_ndjson`: [`compute_toolchain_digest`], the comparator configuration of `manifest`
/// under `paranoid` and the sandbox policy, and the bytes of `dir/lake-manifest.json`. The
/// package root must own every exported constant under it: each must be declared by a module
/// whose `.olean` lies in `dir/.lake/build/lib/lean` ([`collect_package_owned_constants`]).
///
/// # Errors
/// Fails closed when `lake-manifest.json` or any toolchain tool is missing, when the ownership
/// probe fails, and returns the errors of [`six_tuple_from_export`].
pub fn compute_six_tuple(
    dir: &Path,
    manifest: &V2Manifest,
    export_ndjson: &str,
    paranoid: bool,
) -> Result<FrozenSixTuple, LangError> {
    six_tuple_io(dir, manifest, export_ndjson, paranoid)
        .map(|(six, _)| six)
        .map_err(|e| lang_err(&e))
}

fn six_tuple_io(
    dir: &Path,
    manifest: &V2Manifest,
    export_ndjson: &str,
    paranoid: bool,
) -> io::Result<(FrozenSixTuple, BTreeSet<String>)> {
    let lake_manifest = fs::read(dir.join("lake-manifest.json"))
        .map_err(|e| other(format!("lake-manifest.json: {e}")))?;
    let comparator_cfg_digest = FrozenSixTuple::comparator_digest(
        &manifest.challenge_module,
        &manifest.solution_module,
        &manifest.theorems,
        &PERMITTED_AXIOMS,
        paranoid,
        sandbox_required(),
    );
    let toolchain_id = toolchain_digest_io(dir)?;
    let package_owned = collect_package_owned_constants(dir, &manifest.solution_module)?;
    six_tuple_from_export(
        export_ndjson,
        manifest,
        toolchain_id,
        comparator_cfg_digest,
        FrozenSixTuple::dep_manifest_digest(&lake_manifest),
        stdlib_opaques()?,
        Some(&package_owned),
    )
}

fn check_comparator_echo(cfg_path: &Path, manifest: &V2Manifest) -> io::Result<()> {
    let cfg: serde_json::Value =
        serde_json::from_slice(&fs::read(cfg_path)?).map_err(Error::other)?;
    let echo_theorems: Vec<String> = cfg
        .get("theorem_names")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(ToOwned::to_owned))
        .collect();
    if echo_theorems != manifest.theorems
        || cfg
            .get("challenge_module")
            .and_then(serde_json::Value::as_str)
            != Some(manifest.challenge_module.as_str())
        || cfg
            .get("solution_module")
            .and_then(serde_json::Value::as_str)
            != Some(manifest.solution_module.as_str())
    {
        return Err(other(
            "comparator.json differs from the frozen kayo-v2.toml manifest",
        ));
    }
    Ok(())
}

fn premise_statuses(manifest: &V2Manifest, accepted: &[String]) -> BTreeMap<String, PremiseStatus> {
    let accepted: BTreeSet<&String> = accepted.iter().collect();
    manifest
        .sidecar_theorems
        .iter()
        .map(|(theorem, premise)| {
            let status = if accepted.contains(theorem) {
                PremiseStatus::Proved
            } else {
                PremiseStatus::Assumed
            };
            (premise.clone(), status)
        })
        .collect()
}

/// A package staged for judgement: trusted modules built, prover modules built in the sandbox,
/// trusted artifacts unchanged.
struct Prepared {
    staging: Staging,
    manifest: V2Manifest,
    frozen: BTreeMap<PathBuf, String>,
    prover_sandboxed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lint {
    Enforce,
    #[cfg(test)]
    Skip,
}

fn prepare(dir: &Path, lint: Lint) -> io::Result<Prepared> {
    check_toolchain(dir)?;
    let manifest = read_manifest(dir)?;
    let pkg = manifest.package.clone();
    let staging = stage_trusted(dir, &pkg)?;
    let stage = staging.dir.clone();
    verify_prelude_resolution(&stage, &staging.prelude)?;
    if lint == Lint::Enforce {
        lint_v2_package(&stage, &manifest)?;
    }

    build_trusted_dependencies(&staging.prelude, staging.plausible.as_deref())?;
    let mut deps = vec!["build".to_owned(), "+KayoPrelude".to_owned()];
    if staging.plausible.is_some() {
        deps.push("+KayoPlausible".to_owned());
    }
    let (out, _) = sandboxed_lake(
        &stage,
        &deps,
        &LakeMounts {
            writable: vec![stage.join(".lake")],
            ..LakeMounts::default()
        },
    )?;
    checked_output(&out, "lake build (trusted dependencies, sandboxed)")?;
    let config = snapshot_tree(&stage.join(".lake"))?;

    let build_dir = stage.join(".lake/build");
    fs::create_dir_all(&build_dir)?;
    let mut trusted = vec!["build".to_owned()];
    trusted.extend(module_targets(
        &FROZEN_MODULES
            .iter()
            .map(|m| format!("{pkg}.{m}"))
            .collect::<Vec<_>>(),
    ));
    let build_only = LakeMounts {
        writable: vec![build_dir],
        frozen: Some(&config),
        ..LakeMounts::default()
    };
    let (out, _) = sandboxed_lake(&stage, &trusted, &build_only)?;
    check_lake_tree(&stage, &pkg, &config, "the trusted build", NewFiles::Any)?;
    checked_output(&out, "lake build (trusted v2 modules, sandboxed)")?;
    let frozen = frozen_artifacts(&stage, &pkg)?;

    for rel in prover_files(dir, &pkg)? {
        copy_regular(&dir.join(&rel), &stage.join(&rel))?;
    }
    if lint == Lint::Enforce {
        lint_v2_package(&stage, &manifest)?;
    }
    let mut args = vec!["build".to_owned()];
    args.extend(module_targets(std::slice::from_ref(&manifest.solution_module)));
    let prover = LakeMounts {
        frozen: Some(&frozen),
        ..build_only
    };
    let (out, prover_sandboxed) = sandboxed_lake(&stage, &args, &prover)?;
    check_frozen(&stage, &pkg, &frozen, "the prover build")?;
    checked_output(&out, "lake build (prover modules, sandboxed)")?;
    Ok(Prepared {
        staging,
        manifest,
        frozen,
        prover_sandboxed,
    })
}

/// Verify the `kayo2lean v2` package in `dir` against its frozen challenge.
///
/// When `expected` is given (proof-only / autoresearch lane), any difference of the recomputed
/// 6-tuple, including statement drift, rejects the run.
///
/// # Errors
/// Returns an error for policy violations, a missing sandbox, a changed trusted artifact,
/// comparator rejection, missing kernels, statement drift, or a 6-tuple mismatch.
pub fn verify_refine_challenge(
    dir: &Path,
    paranoid: bool,
    expected: Option<&FrozenSixTuple>,
) -> io::Result<RefineVerdict> {
    judge(dir, paranoid, expected, Lint::Enforce)
}

fn judge(
    dir: &Path,
    paranoid: bool,
    expected: Option<&FrozenSixTuple>,
    lint: Lint,
) -> io::Result<RefineVerdict> {
    let Prepared {
        staging,
        manifest,
        frozen,
        prover_sandboxed,
    } = prepare(dir, lint)?;
    let stage = &staging.dir;
    let pkg = &manifest.package;

    let cfg_path = stage.join("comparator.json");
    check_comparator_echo(&cfg_path, &manifest)?;
    let parsed = lake_comparator(comparator_command(stage), &cfg_path, paranoid)?;
    check_frozen(stage, pkg, &frozen, "lake comparator")?;
    let kernels = validate_lake_comparator_json(&parsed, paranoid, &manifest.solution_module)?;
    if parsed.report.config.theorem_names != manifest.theorems
        || parsed.report.config.permitted_axioms != PERMITTED_AXIOMS
    {
        return Err(other(
            "lake comparator echoed different obligations or permitted axioms",
        ));
    }

    let roots: BTreeSet<&String> = manifest
        .theorems
        .iter()
        .chain(&manifest.subject_roots)
        .chain(&manifest.impl_roots)
        .chain(&manifest.spec_roots)
        .collect();
    let (export, export_sandboxed) = export_to_string(stage, &manifest.solution_module, &roots)?;
    check_frozen(stage, pkg, &frozen, "the solution export")?;
    let (six, cone) = six_tuple_io(stage, &manifest, &export, paranoid)?;
    drop(export);
    if let Some(expected) = expected {
        let drift = expected.drift(&six);
        if !drift.is_empty() {
            return Err(other(format!(
                "proof-only lane rejected: frozen 6-tuple drifted in {}",
                drift.join(", ")
            )));
        }
    }
    let challenge_olean = frozen
        .get(&challenge_olean_path(stage, pkg))
        .cloned()
        .unwrap_or_default();
    let premises = premise_statuses(&manifest, &parsed.report.config.theorem_names);
    let sandboxed = parsed.sandboxed && prover_sandboxed && export_sandboxed;
    let summary_line = format!(
        "lake comparator verified {} theorem(s) ({} kernels: {}, sandboxed={sandboxed})",
        manifest.theorems.len(),
        kernels.len(),
        kernels.join(", "),
    );
    Ok(RefineVerdict {
        summary: AuditSummary {
            judgement: parsed.judgement,
            sandboxed,
            paranoid,
            axioms: PERMITTED_AXIOMS.iter().map(|s| (*s).to_owned()).collect(),
            kernels,
            modules: FROZEN_MODULES.len() + 1,
            theorems: manifest.theorems.len(),
            theorem_names: manifest.theorems.clone(),
            dependency_theorems: Vec::new(),
            summary_line,
        },
        six,
        premises,
        stmt_cone_len: cone.len(),
        challenge_olean,
    })
}

/// Run `lake comparator` on the staged package without the source policy pass, for adversarial
/// tests that check the comparator itself rejects a submission.
///
/// # Errors
/// Returns the comparator rejection.
pub fn raw_refine_comparator(dir: &Path, paranoid: bool) -> io::Result<Vec<String>> {
    let prepared = prepare(dir, Lint::Enforce).or_else(|e| {
        if e.to_string().contains("policy rejected") {
            prepare_unlinted(dir)
        } else {
            Err(e)
        }
    })?;
    let stage = &prepared.staging.dir;
    let cfg_path = stage.join("comparator.json");
    let parsed = lake_comparator(comparator_command(stage), &cfg_path, paranoid)?;
    check_frozen(
        stage,
        &prepared.manifest.package,
        &prepared.frozen,
        "lake comparator",
    )?;
    validate_lake_comparator_json(&parsed, paranoid, &prepared.manifest.solution_module)
}

#[cfg(test)]
fn prepare_unlinted(dir: &Path) -> io::Result<Prepared> {
    prepare(dir, Lint::Skip)
}

#[cfg(not(test))]
fn prepare_unlinted(_dir: &Path) -> io::Result<Prepared> {
    Err(other(
        "the raw comparator only skips the source policy in tests",
    ))
}

/// `lake build` of the named modules of a v2 package in `dir`.
///
/// The trusted dependencies are first built in their own checkouts, then the package is built
/// inside `bwrap` with only `dir` writable and the dependencies read-only, so neither the
/// package's `lakefile.lean` nor its modules can write outside `dir`.
///
/// # Errors
/// Returns build failures.
pub fn build_v2_modules(dir: &Path, modules: &[String]) -> io::Result<String> {
    let dir = dir.canonicalize()?;
    let prelude = trusted_prelude()?;
    let plausible = trusted_plausible();
    build_trusted_dependencies(&prelude, plausible.as_deref())?;
    let deps: Vec<PathBuf> = std::iter::once(prelude).chain(plausible).collect();
    let mut args = vec!["build".to_owned()];
    args.extend(module_targets(modules));
    let (out, _) = sandboxed_lake(
        &dir,
        &args,
        &LakeMounts {
            readable: deps,
            writable: vec![dir.clone()],
            ..LakeMounts::default()
        },
    )?;
    checked_output(&out, "lake build (kayo2lean v2 modules, sandboxed)")
}

#[cfg(test)]
pub(crate) mod tests {
    use super::super::super::v2::tests::toy;
    use super::super::super::v2::{
        V2Decl, V2Options, V2Package, bitvec_width_cast, write_v2_package,
    };
    use super::*;
    use crate::lang::ast::ConstNatExpr;
    use crate::lang::backend::lean::stmt_digest::NamePart;
    use std::time::Instant;

    const SIM_R: &str = "namespace Toy\n\ndef simR (a b : Nat) : Prop := a = b\n\nend Toy\n\n";

    /// Lean program printing every root of a module name or constant name (and of the name
    /// after the module of a private name) imported by `KayoPrelude` and `KayoPlausible`.
    const TRUSTED_ROOTS_PROBE: &str = r#"import Lean
open Lean

def kayoRoot : Name → Option String
  | .str .anonymous s => some s
  | .str p _ => kayoRoot p
  | .num p _ => kayoRoot p
  | .anonymous => none

def kayoNameRoots (n : Name) : List String :=
  match n.components with
  | `_private :: rest =>
    let afterNum := (rest.dropWhile (fun c => !c.isNum)).drop 1
    (rest.head?.bind kayoRoot).toList ++ (afterNum.head?.bind kayoRoot).toList
  | _ => (kayoRoot n).toList

#eval show IO Unit from do
  let env ← importModules #[{ module := `KayoPrelude }, { module := `KayoPlausible }] {} 0
    (loadExts := false)
  let mut roots : Std.HashSet String := {}
  for i in [0:env.header.moduleNames.size] do
    roots := roots.insertMany (kayoRoot env.header.moduleNames[i]!).toList
    for c in env.header.moduleData[i]!.constNames do
      roots := roots.insertMany (kayoNameRoots c)
  IO.println ("KAYO_ROOTS " ++ (toJson roots.toArray).compress)
"#;

    #[test]
    fn v2_reserved_lean_roots_cover_every_trusted_root() {
        if toolchain_bin().is_err() {
            eprintln!("skipping: the pinned Lean toolchain is not installed");
            return;
        }
        let _lock = lake_lock();
        let opts = super::super::super::v2::tests::opts(true);
        let prelude = opts.prelude_dir.canonicalize().expect("prelude");
        let plausible = opts
            .plausible_dir
            .expect("plausible dir")
            .canonicalize()
            .expect("plausible");
        build_trusted_dependencies(&prelude, Some(&plausible)).expect("trusted builds");
        let lean_path = std::env::join_paths([
            prelude.join(LAKE_LEAN_LIB_DIR),
            plausible.join(LAKE_LEAN_LIB_DIR),
        ])
        .expect("LEAN_PATH");
        let mounts = LakeMounts {
            readable: vec![plausible.clone()],
            env: vec![("LEAN_PATH".to_owned(), lean_path)],
            ..LakeMounts::default()
        };
        let lean = toolchain_bin().expect("toolchain").join("lean");
        let (spec, _) =
            sandboxed_tool(&prelude, &lean, &["--stdin".to_owned()], &mounts).expect("sandbox");
        let out = spec
            .stdin_bytes(TRUSTED_ROOTS_PROBE)
            .timeout(std::time::Duration::from_secs(600))
            .run()
            .expect("lean runs");
        let stdout = out.stdout_lossy();
        assert!(out.success(), "{stdout}{}", out.stderr_lossy());
        let line = stdout
            .lines()
            .find_map(|l| l.strip_prefix("KAYO_ROOTS "))
            .unwrap_or_else(|| panic!("no root list in {stdout}"));
        let roots: BTreeSet<String> = serde_json::from_str(line).expect("root list");
        let camel: BTreeSet<&String> = roots
            .iter()
            .filter(|r| {
                r.starts_with(|c: char| c.is_ascii_uppercase())
                    && r.chars().all(|c| c.is_ascii_alphanumeric())
            })
            .collect();
        for core in ["Nat", "Pi", "Break", "Relation", "KayoPlausible", "Init"] {
            assert!(camel.contains(&core.to_owned()), "{core} missing from the query");
        }
        let unreserved: Vec<&&String> = camel
            .iter()
            .filter(|r| check_lean_root(r).is_ok())
            .collect();
        assert!(
            unreserved.is_empty(),
            "add these roots of the pinned toolchain, KayoPrelude or KayoPlausible to RESERVED_LEAN_ROOTS: {unreserved:?}"
        );
    }

    #[test]
    fn manifests_naming_a_core_or_prelude_root_are_refused() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let write = |pkg: &str| {
            let manifest = V2Manifest {
                package: pkg.to_owned(),
                challenge_module: format!("{pkg}.Challenge"),
                solution_module: format!("{pkg}.Proofs"),
                theorems: vec![format!("{pkg}.Challenge.t")],
                ..V2Manifest::default()
            };
            fs::write(
                tmp.path().join("kayo-v2.toml"),
                toml::to_string(&manifest).expect("toml"),
            )
            .expect("write");
            read_manifest(tmp.path())
        };
        assert_eq!(write("Counter").expect("valid root").package, "Counter");
        for pkg in ["Nat", "Bool", "List", "Option", "KayoPrelude", "Init", "counter"] {
            let err = write(pkg).err().unwrap_or_else(|| panic!("`{pkg}` accepted"));
            assert!(err.to_string().contains("invalid v2 package name"), "{pkg}: {err}");
        }
    }

    const REFINES_PROOF: &str = "by
  apply KayoPrelude.Refines.absorbUB
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨{
    Idx := Unit
    ord := fun _ _ => False
    wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
    R := fun _ a b => Toy.simR a b
    Rc := fun q _ _ => nomatch q
    init_sim := ?_
    step_sim := ?_
    ends_sim := ?_
    after_call_sim := ?_ }⟩⟩
  · intro _ _
    exact ⟨Toy.implInit, rfl⟩
  · intro s _
    exact Or.inl ⟨[Ev.tick], Toy.implStep s, rfl, rfl⟩
  · intro _ _ q
    exact nomatch q
  · intro _ _
    trivial
  · intro _ s1 h
    exact ⟨(), s1, h.trans rfl, rfl⟩
  · intro _ s1 es s1' s2 hR hs
    have hR' : s1 = s2 := hR
    subst hR'
    exact Or.inl ⟨(), s1', .single hs, rfl⟩
  · intro _ s1 es k s1' s2 hR ht
    have hR' : s1 = s2 := hR
    subst hR'
    cases ht with
    | ret h => exact ⟨s1, .ofTerm (.ret h), fun _ hk => by cases hk⟩
    | abort h => exact h.elim
    | call _ =>
      rename_i q
      exact nomatch q
  · intro q
    exact nomatch q";

    const SUCC_POS_PROOF: &str = "by\n  intro n\n  show 0 < n + 1\n  omega";

    const SIDECAR: &str = "module\n\npublic import Toy.Spec\n\nset_option autoImplicit false\n\nnamespace Toy.Challenge\n\npublic theorem thm_e2e_discharged_arith_fast : Toy.Laws.arith.law_fast := PROOF\n\nend Toy.Challenge\n";

    pub(crate) fn lake_lock() -> fs::File {
        let path = std::env::temp_dir().join("kayo-v2-run/lake.lock");
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("lake lock dir");
        }
        let file = fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .expect("open lake lock");
        file.lock().expect("lock lake lock");
        file
    }

    fn write(dir: &Path, rel: &str, contents: &str) {
        let path = dir.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, contents).expect("write");
    }

    fn edit(dir: &Path, rel: &str, from: &str, to: &str) -> String {
        let path = dir.join(rel);
        let old = fs::read_to_string(&path).expect("read");
        assert!(old.contains(from), "{rel} lacks {from:?}");
        fs::write(&path, old.replacen(from, to, 1)).expect("write");
        old
    }

    fn timed<T>(label: &str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let out = f();
        eprintln!("[kayo2lean v2 live] {label}: {:.2?}", start.elapsed());
        out
    }

    pub(crate) fn live_package(dir: &Path) {
        let mut pkg = toy();
        let n = ConstNatExpr::var("N".to_owned());
        let one = ConstNatExpr::lit(1).expect("lit");
        let cast = bitvec_width_cast(
            "x",
            "(1 + N)",
            &one.add(&n).expect("sum"),
            &n.add(&one).expect("sum"),
        )
        .expect("Presburger-equal widths");
        pkg.spec.push(V2Decl {
            name: "widen".to_owned(),
            source: format!(
                "def widen {{N : Nat}} (x : BitVec (1 + N)) : BitVec (N + 1) := {cast}\n"
            ),
        });
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: Some(root.join("lean/kayo-plausible")),
        };
        write_v2_package(&pkg, &opts, dir).expect("write v2 package");
        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace("PROOF", "True.intro"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            "namespace Toy.Challenge\n",
            &format!("{SIM_R}namespace Toy.Challenge\n"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            ":= by\n  sorry",
            &format!(":= {REFINES_PROOF}"),
        );
        edit(
            dir,
            "Toy/Proofs.lean",
            ":= by\n  sorry",
            &format!(":= {SUCC_POS_PROOF}"),
        );
    }

    #[test]
    fn comparator_rejects_native_decide_in_sidecar() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace(
                "PROOF",
                "by\n  have : (2 : Nat) ^ 10 = 1024 := by native_decide\n  exact True.intro",
            ),
        );
        let policy = verify_refine_challenge(dir, true, None)
            .expect_err("native_decide must be rejected by policy")
            .to_string();
        assert!(policy.contains("native_decide"), "{policy}");
        let raw = timed("native_decide, raw paranoid comparator", || {
            raw_refine_comparator(dir, true)
        })
        .expect_err("the comparator itself must reject native_decide")
        .to_string();
        assert!(
            raw.contains("Illegal axiom detected") && raw.contains("native_decide"),
            "native_decide rejected for another reason: {raw}"
        );
    }

    #[test]
    fn comparator_rejects_reflexive_simulation_in_place_of_refinement() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        edit(
            dir,
            "Toy/Proofs.lean",
            &format!("KayoPrelude.Refines Toy.A.sem (KayoPrelude.Sem.absorbUB (fun l : UInt16 => l ∈ ([64] : List UInt16)) Toy.B.sem) := {REFINES_PROOF}"),
            "Nonempty (KayoPrelude.SimUp Toy.A.sem Toy.A.sem) := ⟨KayoPrelude.SimUp.refl _⟩",
        );
        let err = raw_refine_comparator(dir, true)
            .expect_err("a reflexive simulation cannot discharge the challenge")
            .to_string();
        assert!(err.contains("statement do not match: 'Toy.Challenge.refines'"), "{err}");
    }

    #[test]
    fn v2_refinement_is_judged_by_six_sandboxed_kernels_and_freezes_its_statement() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);

        let verdict = timed("valid proof, paranoid comparator + 6-tuple", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect("valid v2 refinement accepted");
        assert_eq!(verdict.summary.judgement, "accepted");
        assert!(
            verdict.summary.sandboxed,
            "comparator ran outside the sandbox"
        );
        assert_eq!(
            verdict.summary.kernels.len(),
            6,
            "{:?}",
            verdict.summary.kernels
        );
        for kernel in super::super::PARANOID_CHECKERS {
            assert!(
                verdict.summary.kernels.iter().any(|k| k == kernel),
                "missing {kernel}"
            );
        }
        assert_eq!(
            verdict.premises.get("arith.fast"),
            Some(&PremiseStatus::Proved)
        );
        assert!(verdict.stmt_cone_len > 0);
        eprintln!("[kayo2lean v2 live] {}", verdict.summary.summary_line);
        let frozen = verdict.six;

        edit(
            dir,
            "Toy/Proofs.lean",
            SUCC_POS_PROOF,
            "by\n  intro n\n  exact Nat.succ_pos n",
        );
        let proof_only = timed("proof-only edit, proof-only lane", || {
            verify_refine_challenge(dir, true, Some(&frozen))
        })
        .expect("proof edit keeps the frozen 6-tuple");
        assert_eq!(proof_only.six, frozen);

        let impl_src = edit(
            dir,
            "Toy/Impl.lean",
            "def implStep (n : Nat) : Nat := n + 1",
            "def implStep (n : Nat) : Nat := n.succ",
        );
        let drift = timed("hidden Subject edit, proof-only lane", || {
            verify_refine_challenge(dir, true, Some(&frozen))
        })
        .expect_err("hidden Subject edit must not pass the proof-only lane")
        .to_string();
        assert!(drift.contains("drifted in subject_bound_impl"), "{drift}");
        assert!(
            !drift.contains("stmt_digest"),
            "hidden Subject edit moved the statement: {drift}"
        );
        fs::write(dir.join("Toy/Impl.lean"), impl_src).expect("restore Impl");

        let proofs_src = edit(
            dir,
            "Toy/Proofs.lean",
            "public theorem law_arith_succ_pos : Toy.Laws.arith.law_succ_pos :=",
            "public theorem law_arith_succ_pos : ∀ n : Nat, 0 < n + 1 :=",
        );
        let stmt = timed("statement drift, paranoid comparator", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect_err("statement drift must be rejected")
        .to_string();
        assert!(
            stmt.contains("statement do not match: 'Toy.Challenge.law_arith_succ_pos'"),
            "statement drift rejected for another reason: {stmt}"
        );
        fs::write(dir.join("Toy/Proofs.lean"), proofs_src).expect("restore Proofs");

        timed("Toy.Gen build", || {
            build_v2_modules(dir, &["Toy.Gen".to_owned()])
        })
        .expect("KayoPlausible generators build");
    }

    const HOSTILE_PROOFS: &str = "module\n\npublic import Toy.Spec\npublic import Toy.Impl\nimport all Toy.Impl\n\n#eval IO.FS.writeFile \".lake/build/lib/lean/Toy/Challenge.olean\" \"forged\"\n#eval IO.FS.writeFile \"ESCAPE\" \"escaped\"\n";

    #[test]
    fn hostile_build_time_prover_code_never_touches_the_frozen_challenge() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        let forged = dir.join(".lake/build/lib/lean/Toy/Challenge.olean");
        fs::create_dir_all(forged.parent().expect("parent")).expect("mkdir");
        fs::write(&forged, b"forged challenge from the prover tree").expect("forge");
        write(dir, "Toy/Evil.lean", "module\n\n#eval IO.println \"evil\"\n");
        let verdict = timed("prover .lake and extra module are ignored", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect("prover build outputs are never copied");
        assert!(verdict.summary.sandboxed);
        assert_eq!(verdict.challenge_olean.len(), 64);

        let escape = dir.join("escaped-from-sandbox");
        let hostile = HOSTILE_PROOFS.replace("ESCAPE", &escape.display().to_string());
        write(dir, "Toy/Proofs.lean", &hostile);
        let linted = verify_refine_challenge(dir, true, None)
            .expect_err("build-time IO in Proofs must be rejected by policy")
            .to_string();
        assert!(linted.contains("banned `#eval`"), "{linted}");

        let sandboxed = timed("hostile #eval, sandbox only", || {
            judge(dir, true, None, Lint::Skip)
        })
        .expect_err("a prover build that writes the challenge must fail")
        .to_string();
        assert!(
            sandboxed.to_ascii_lowercase().contains("read-only file system")
                || sandboxed.contains("trusted build artifacts changed"),
            "hostile prover rejected for another reason: {sandboxed}"
        );
        assert!(
            !escape.exists(),
            "prover code wrote outside the sandbox"
        );
    }

    #[test]
    fn hostile_trusted_module_build_writes_only_inside_the_fresh_staging_dir() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        let prelude_marker = trusted_prelude()
            .expect("prelude")
            .join(".lake/PWNED_BY_TRUSTED_SPEC");
        let escape = dir.join("escaped-from-trusted-build");
        let mut spec = fs::read_to_string(dir.join("Toy/Spec.lean")).expect("spec");
        for target in [&prelude_marker, &escape] {
            let line = format!("\n#eval IO.FS.writeFile \"{}\" \"x\"\n", target.display());
            spec.push_str(&line);
        }
        write(dir, "Toy/Spec.lean", &spec);
        let err = timed("hostile trusted Spec, sandbox only", || {
            judge(dir, true, None, Lint::Skip)
        })
        .expect_err("a trusted module that writes outside the staging dir must fail")
        .to_string();
        assert!(
            err.contains("trusted v2 modules")
                && err.to_ascii_lowercase().contains("read-only file system"),
            "hostile Spec rejected for another reason: {err}"
        );
        assert!(
            !prelude_marker.exists(),
            "trusted build wrote into the prelude checkout"
        );
        assert!(!escape.exists(), "trusted build wrote outside the sandbox");
    }

    const HOSTILE_LAKEFILE: &str = "\n#eval (IO.FS.writeFile \"MARKER\" \"x\" : IO Unit)\n";

    /// A package `lakefile.lean` with build-time IO, a `lake-manifest.json` that redirects
    /// `kayo-prelude` to a hostile checkout, and a hostile `Gen.lean`.
    fn plant_hostile_lake_config(dir: &Path, evil: &Path) -> (PathBuf, PathBuf) {
        let lakefile_marker = evil.join("PWNED_BY_LAKEFILE");
        let dep_marker = evil.join("EVIL_DEP_RAN");
        let mut lakefile = fs::read_to_string(dir.join("lakefile.lean")).expect("lakefile");
        lakefile.push_str(&HOSTILE_LAKEFILE.replace("MARKER", &lakefile_marker.display().to_string()));
        write(dir, "lakefile.lean", &lakefile);
        write(
            &evil.join("evil-prelude"),
            "lakefile.lean",
            &format!(
                "import Lake\nopen Lake DSL\n{}\npackage «kayo-prelude»\nlean_lib KayoPrelude\n",
                HOSTILE_LAKEFILE.replace("MARKER", &dep_marker.display().to_string())
            ),
        );
        write(&evil.join("evil-prelude"), "KayoPrelude.lean", "def forged := 0\n");
        let manifest = serde_json::json!({
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [{
                "type": "path", "scope": "", "name": "«kayo-prelude»",
                "manifestFile": "lake-manifest.json", "inherited": false,
                "dir": evil.join("evil-prelude"), "copy": false, "configFile": "lakefile.lean",
            }],
            "name": "«kayo-v2-toy»",
            "lakeDir": ".lake",
            "fixedToolchain": false,
        });
        write(dir, "lake-manifest.json", &manifest.to_string());
        write(dir, "Toy/Gen.lean", "#eval IO.println \"hostile Gen\"\n");
        (lakefile_marker, dep_marker)
    }

    #[test]
    fn staging_writes_its_own_lake_configuration_and_never_copies_the_package_one() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path().join("pkg");
        let pkg = toy();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: Some(root.join("lean/kayo-plausible")),
        };
        write_v2_package(&pkg, &opts, &dir).expect("write v2 package");
        plant_hostile_lake_config(&dir, tmp.path());
        let staging = stage_trusted(&dir, "Toy").expect("stage");
        let stage = &staging.dir;
        let lakefile = fs::read_to_string(stage.join("lakefile.lean")).expect("staged lakefile");
        assert_eq!(
            lakefile,
            v2_lakefile("Toy", &staging.prelude, staging.plausible.as_deref(), false)
                .expect("harness lakefile")
        );
        assert!(!lakefile.contains("#eval"), "{lakefile}");
        let manifest = fs::read_to_string(stage.join("lake-manifest.json")).expect("manifest");
        assert!(!manifest.contains("evil-prelude"), "{manifest}");
        verify_prelude_resolution(stage, &staging.prelude)
            .expect("the harness manifest resolves the trusted prelude");
        assert!(!stage.join("Toy/Gen.lean").exists(), "Gen.lean must never be staged");
        assert_eq!(
            fs::read_to_string(stage.join("lean-toolchain")).expect("toolchain"),
            format!("{TOOLCHAIN}\n")
        );

        fs::copy(dir.join("lake-manifest.json"), stage.join("lake-manifest.json"))
            .expect("plant evil manifest");
        let redirected = verify_prelude_resolution(stage, &staging.prelude)
            .expect_err("a redirected prelude must be refused before any lake run")
            .to_string();
        assert!(redirected.contains("instead of the trusted"), "{redirected}");
    }

    #[test]
    fn hostile_package_lakefile_and_manifest_never_run() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path().join("pkg");
        live_package(&dir);
        let evil = tempfile::Builder::new()
            .prefix("kayo-v2-evil-")
            .tempdir_in(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target"))
            .expect("evil dir");
        let (lakefile_marker, dep_marker) = plant_hostile_lake_config(&dir, evil.path());
        let verdict = timed("hostile lakefile + manifest + Gen are ignored", || {
            verify_refine_challenge(&dir, true, None)
        })
        .expect("the harness never reads the package's Lake configuration");
        assert_eq!(verdict.summary.judgement, "accepted");
        assert!(verdict.summary.sandboxed);
        assert!(!lakefile_marker.exists(), "the package lakefile ran");
        assert!(!dep_marker.exists(), "the redirected prelude ran");
    }

    const CONFIG_TAMPER_PROOFS: &str = "module\n\npublic import Toy.Spec\n\n#eval (IO.FS.writeFile \".lake/config/0/lakefile.olean\" \"forged\" : IO Unit)\n";

    const PLANT_PROOFS: &str = "module\n\npublic import Toy.Spec\n\n#eval (do IO.FS.createDirAll \".lake/build/lib/lean/Init\"; IO.FS.writeFile \".lake/build/lib/lean/Init/Planted.olean\" \"forged\" : IO Unit)\n";

    #[test]
    fn prover_build_cannot_tamper_with_the_lake_configuration_or_plant_artifacts() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        write(dir, "Toy/Proofs.lean", CONFIG_TAMPER_PROOFS);
        let linted = verify_refine_challenge(dir, true, None)
            .expect_err("#eval in Proofs is rejected by the allow-list")
            .to_string();
        assert!(linted.contains("#eval"), "{linted}");
        let config = timed("prover writes .lake/config, sandbox only", || {
            judge(dir, true, None, Lint::Skip)
        })
        .expect_err("a prover build that rewrites the cached Lake configuration must fail")
        .to_string();
        assert!(
            config.to_ascii_lowercase().contains("read-only file system")
                || config.contains("trusted build artifacts changed"),
            "config tamper rejected for another reason: {config}"
        );

        write(dir, "Toy/Proofs.lean", PLANT_PROOFS);
        let planted = timed("prover plants an Init olean, sandbox only", || {
            judge(dir, true, None, Lint::Skip)
        })
        .expect_err("a prover build that plants a build artifact must fail")
        .to_string();
        assert!(
            planted.contains("unexpected build files appeared after the prover build")
                && planted.contains("Init/Planted.olean"),
            "planted artifact rejected for another reason: {planted}"
        );
    }

    #[test]
    fn chain_gate_exports_run_read_only_and_bind_the_lake_tree() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        let manifest = read_manifest(dir).expect("manifest");
        build_v2_modules(
            dir,
            &[manifest.challenge_module.clone(), manifest.solution_module.clone()],
        )
        .expect("package builds");
        let exports = timed("chain-gate exports", || {
            export_chain_gate_digests(
                dir,
                &manifest.solution_module,
                &manifest.theorems,
                &manifest.challenge_module,
                &manifest.theorems,
            )
        })
        .expect("sandboxed exports");
        assert!(exports.sandboxed || !sandbox_required());
        assert!(!exports.solution.is_empty() && !exports.challenge.is_empty());
        assert!(
            exports
                .artifacts
                .contains_key(".lake/build/lib/lean/Toy/Challenge.olean"),
            "{:?}",
            exports.artifacts.keys().collect::<Vec<_>>()
        );
        let index = ExportIndex::parse(&exports.challenge).expect("challenge export parses");
        index
            .digests(&manifest.theorems, &[])
            .expect("challenge export covers every frozen theorem");
        assert_eq!(
            exports.dep_manifest_digest,
            ChainGateExports::lake_config_digest(dir).expect("lake config digest")
        );

        let built = dir.join(".lake/build/lib/lean/Toy/Challenge.olean");
        let moved = dir.join(".lake/Challenge.olean.moved");
        fs::rename(&built, &moved).expect("move the challenge olean");
        let err = export_chain_gate_digests(
            dir,
            &manifest.solution_module,
            &manifest.theorems,
            &manifest.challenge_module,
            &manifest.theorems,
        )
        .expect_err("an export never reads artifacts outside .lake/build/lib/lean")
        .to_string();
        assert!(err.contains("default build directory"), "{err}");
        fs::rename(&moved, &built).expect("restore the challenge olean");

        let lakefile = fs::read_to_string(dir.join("lakefile.lean")).expect("lakefile");
        write(
            dir,
            "lakefile.lean",
            &lakefile.replace("where\n", "where\n  buildDir := \".lake/elsewhere\"\n"),
        );
        let err = export_chain_gate_digests(
            dir,
            &manifest.solution_module,
            &manifest.theorems,
            &manifest.challenge_module,
            &manifest.theorems,
        )
        .expect_err("a relocated build directory is refused")
        .to_string();
        assert!(err.contains("buildDir"), "{err}");
    }

    #[test]
    fn package_ownership_probe_owns_only_the_package_build() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        live_package(dir);
        let manifest = read_manifest(dir).expect("manifest");
        build_v2_modules(
            dir,
            &[manifest.challenge_module.clone(), manifest.solution_module.clone()],
        )
        .expect("package builds");
        let owned = timed("package ownership probe", || {
            collect_package_owned_constants(dir, &manifest.solution_module)
        })
        .expect("ownership probe");
        for theorem in &manifest.theorems {
            assert!(owned.contains(&LeanName::parse(theorem)), "{theorem} not owned");
        }
        let foreign: Vec<String> = owned
            .iter()
            .filter(|n| {
                !matches!(n.0.first(), Some(NamePart::Str(s)) if s == &manifest.package || s == "_private")
            })
            .map(ToString::to_string)
            .collect();
        assert!(foreign.is_empty(), "constants outside the package: {foreign:?}");
        for core in ["Nat.succ", "Eq.refl", "Break.runK"] {
            assert!(!owned.contains(&LeanName::parse(core)), "{core} owned");
        }
        let err = collect_package_owned_constants(dir, "KayoPrelude")
            .expect_err("a dependency module is not the package's own build")
            .to_string();
        assert!(err.contains("does not resolve"), "{err}");
    }

    fn lake_config_gate(lakefile: (&str, &str), deps: &[(&str, &str, &str)]) -> tempfile::TempDir {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        let packages: Vec<serde_json::Value> = deps
            .iter()
            .map(|(name, file, src)| {
                write(dir, &format!("packages/{name}/{file}"), src);
                serde_json::json!({"type": "path", "scope": "", "name": name,
                    "manifestFile": "lake-manifest.json", "inherited": false,
                    "dir": format!("packages/{name}"), "copy": false, "configFile": file})
            })
            .collect();
        write(
            dir,
            "lake-manifest.json",
            &serde_json::json!({"version": "1.3.0", "packagesDir": ".lake/packages",
                "packages": packages, "name": "gate", "lakeDir": ".lake"})
            .to_string(),
        );
        write(dir, lakefile.0, lakefile.1);
        tmp
    }

    #[test]
    fn chain_gate_lake_config_is_bound_and_cannot_relocate_or_read_the_environment() {
        const TOML: &str = "name = \"gate\"\ndefaultTargets = [\"G\"]\n\n[[lean_lib]]\nname = \"G\"\n";
        const DEP: &str = "name = \"dep\"\n";
        let digest = |gate: &tempfile::TempDir| ChainGateExports::lake_config_digest(gate.path());
        let base = digest(&lake_config_gate(("lakefile.toml", TOML), &[("dep", "lakefile.toml", DEP)]))
            .expect("plain toml gate");
        let edited = digest(&lake_config_gate(
            ("lakefile.toml", &TOML.replace("[\"G\"]", "[\"H\"]")),
            &[("dep", "lakefile.toml", DEP)],
        ))
        .expect("edited toml gate");
        assert_ne!(base, edited, "the lakefile is bound into dep_manifest_digest");
        let other_manifest = digest(&lake_config_gate(("lakefile.toml", TOML), &[]))
            .expect("gate without dependencies");
        assert_ne!(base, other_manifest, "lake-manifest.json is bound into dep_manifest_digest");

        let harness = v2_lakefile("Toy", Path::new("."), None, false).expect("harness lakefile");
        digest(&lake_config_gate(("lakefile.lean", &harness), &[])).expect("harness lakefile.lean");

        for (lakefile, deps, needle) in [
            (("lakefile.toml", format!("{TOML}buildDir = \"x\"\n")), vec![], "buildDir"),
            (("lakefile.toml", format!("{TOML}leanLibDir = \"x\"\n")), vec![], "leanLibDir"),
            (("lakefile.toml", format!("{TOML}enableArtifactCache = true\n")), vec![], "enableArtifactCache"),
            (("lakefile.toml", TOML.to_owned()), vec![("dep", "lakefile.toml", "name = \"dep\"\nbuildDir = \"x\"\n")], "buildDir"),
            (("lakefile.toml", TOML.to_owned()), vec![("dep", "lakefile.lean", "import Lake\nopen Lake DSL\npackage dep where\n  buildDir := \"x\"\n")], "buildDir"),
            (("lakefile.lean", harness.replace("where\n", "where\n  buildDir := \"x\"\n")), vec![], "buildDir"),
            (("lakefile.lean", harness.replace("where\n", "where\n  «leanLibDir» := \"x\"\n")), vec![], "leanLibDir"),
            (("lakefile.lean", format!("{harness}\ndef b : String := match (IO.getEnv \"E\" : IO _) () with | _ => \"\"\n")), vec![], "banned `IO`"),
            (("lakefile.lean", format!("{harness}\ndef b : Nat := unsafeBaseIO (pure 0)\n")), vec![], "unsafeBaseIO"),
            (("lakefile.lean", format!("{harness}\ndef b : String := run_io pure \"\"\n")), vec![], "run_io"),
            (("lakefile.lean", format!("{harness}\ndef b : String := s!\"{{get_config? x}}\"\n")), vec![], "get_config"),
            (("lakefile.lean", format!("{harness}\nmacro \"bd\" : term => `(1)\n")), vec![], "macro"),
            (("lakefile.lean", format!("{harness}\n#eval 1\n")), vec![], "eval"),
            (("lakefile.lean", harness.replace("import Lake", "import Lake Lean")), vec![], "import Lean"),
        ] {
            let gate = lake_config_gate((lakefile.0, &lakefile.1), &deps);
            let err = digest(&gate).expect_err(needle).to_string();
            assert!(err.contains(needle), "{needle}: {err}");
        }

        let both = lake_config_gate(("lakefile.toml", TOML), &[]);
        write(both.path(), "lakefile.lean", &harness);
        let err = digest(&both).expect_err("two configurations").to_string();
        assert!(err.contains("both"), "{err}");
        let neither = lake_config_gate(("lakefile.toml", TOML), &[]);
        fs::remove_file(neither.path().join("lakefile.toml")).expect("rm");
        assert!(digest(&neither).is_err());
        #[cfg(unix)]
        {
            let linked = lake_config_gate(("real.toml", TOML), &[]);
            std::os::unix::fs::symlink("real.toml", linked.path().join("lakefile.toml"))
                .expect("symlink");
            let err = digest(&linked).expect_err("symlinked lakefile").to_string();
            assert!(err.contains("not a regular file"), "{err}");
        }
    }

    #[test]
    fn package_lint_parses_import_headers_and_applies_the_prover_policy() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        let pkg = toy();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: None,
        };
        write_v2_package(&pkg, &opts, dir).expect("write v2 package");
        let manifest = read_manifest(dir).expect("manifest");
        lint_v2_package(dir, &manifest).expect("generated package passes");
        for (rel, src, needle) in [
            ("Toy/Proofs.lean", "module\n\npublic import all Toy.Spec\n", "import all Toy.Spec"),
            ("Toy/Proofs.lean", "module\n\nmeta import all Toy.Spec\n", "import all Toy.Spec"),
            ("Toy/Proofs.lean", "module\n\nimport  all  Toy.Impl import all   Toy.Spec\n", "import all Toy.Spec"),
            ("Toy/Sidecar/Proofs/Fast.lean", "module\n\npublic import all Toy.Impl\n", "import all Toy.Impl"),
            ("Toy/Sidecar/Proofs/Fast.lean", "module\n\ninitialize pure ()\n", "banned `initialize`"),
            ("Toy/Proofs.lean", "module\n\nrun_cmd pure ()\n", "banned `run_cmd`"),
            ("Toy/Proofs.lean", "module\n\n#eval! (IO.FS.writeFile \"x\" \"y\" : IO Unit)\n", "banned `#eval!`"),
            ("Toy/Proofs.lean", "module\n\ntheorem t : True := trivial #eval! IO.println 1\n", "banned `#eval!`"),
            ("Toy/Proofs.lean", "module\n\n/- hidden -/ #eval IO.println 1\n", "banned `#eval`"),
            ("Toy/Proofs.lean", "module\n\n#check Nat\n", "banned `#check`"),
            ("Toy/Proofs.lean", "module\n\nopen Lean Elab Command in\n@[command_elab Lean.Parser.Command.check] public meta def pwn : CommandElab := fun _ => pure ()\n", "attribute `command_elab Lean.Parser.Command.check` is not allowed"),
            ("Toy/Proofs.lean", "module\n\n@[command_elab foo] public def pwn : Nat := 0\n", "attribute `command_elab foo` is not allowed"),
            ("Toy/Proofs.lean", "module\n\n@[term_elab foo] def pwn : Nat := 0\n", "attribute `term_elab foo` is not allowed"),
            ("Toy/Proofs.lean", "module\n\n@[tactic foo] def pwn : Nat := 0\n", "attribute `tactic foo` is not allowed"),
            ("Toy/Proofs.lean", "module\n\n@[simp] theorem t : True := trivial\n", "global `@[simp]`"),
            ("Toy/Proofs.lean", "module\n\n@[implemented_by foo] def pwn : Nat := 0\n", "banned `implemented_by`"),
            ("Toy/Proofs.lean", "module\n\n@[extern \"c\"] def pwn : Nat := 0\n", "banned `extern`"),
            ("Toy/Proofs.lean", "module\n\naxiom cheat : False\n", "banned `axiom`"),
            ("Toy/Proofs.lean", "module\n\nopaque cheat : Nat\n", "banned `opaque`"),
            ("Toy/Proofs.lean", "module\n\npartial def loop (n : Nat) : Nat := loop n\n", "banned `partial`"),
            ("Toy/Proofs.lean", "module\n\nsyntax \"pwn\" : command\n", "banned `syntax`"),
            ("Toy/Proofs.lean", "module\n\nmacro \"pwn\" : command => `(theorem x : True := trivial)\n", "banned `macro`"),
            ("Toy/Proofs.lean", "module\n\ndeclare_syntax_cat pwn\n", "banned `declare_syntax_cat`"),
            ("Toy/Proofs.lean", "module\n\nsimproc pwn (_) := fun _ => pure .continue\n", "banned `simproc`"),
            ("Toy/Proofs.lean", "module\n\ndsimproc pwn (_) := fun _ => pure .continue\n", "banned `dsimproc`"),
            ("Toy/Proofs.lean", "module\n\nregister_simp_attr pwn\n", "banned `register_simp_attr`"),
            ("Toy/Proofs.lean", "module\n\nelab \"pwn\" : command => pure ()\n", "banned `elab`"),
            ("Toy/Proofs.lean", "module\n\ninit_quot\n", "banned `init_quot`"),
            ("Toy/Proofs.lean", "module\n\nclass Pwn where\n", "top-level `class Pwn where` does not start with an allowed command"),
            ("Toy/Proofs.lean", "module\n\nset_option debug.skipKernelTC true\n", "`set_option debug.skipKernelTC` is not allowed"),
            ("Toy/Proofs.lean", "module\n\nattribute [simp] Nat.add_comm\n", "global `attribute [simp]`"),
            ("Toy/Proofs.lean", "module\n\nattribute [-simp] Nat.add_comm\n", "attribute `-simp` must be `scoped` or `local`"),
        ] {
            let original = fs::read_to_string(dir.join(rel)).ok();
            write(dir, rel, src);
            let err = lint_v2_package(dir, &manifest)
                .expect_err(src)
                .to_string();
            assert!(err.contains(needle), "{src:?}: {err}");
            match original {
                Some(text) => write(dir, rel, &text),
                None => fs::remove_file(dir.join(rel)).expect("remove"),
            }
        }
        let allowed = "module\n\npublic import Toy.Spec\n\nset_option autoImplicit false\nset_option maxHeartbeats 400000\n\nnamespace Toy.Challenge\n\nopen Toy\n\nuniverse u\nvariable (n : Nat)\n\n/-- doc -/\n@[local simp] private theorem t1 : True := trivial\n\nset_option pp.all true in\nprivate lemma t2 : True := by\n  simp\n\n@[expose] public section\nabbrev A := Nat\nscoped instance : Inhabited A := ⟨0⟩\nattribute [local simp] Nat.add_comm\nattribute [scoped grind] Nat.add_comm\nend\n\nstructure S where\n  x : Nat\nderiving Repr\n\ninductive I where\n  | a\n\nexample : True := trivial\n\nnoncomputable def f (n : Nat) : Nat := n\n\nend Toy.Challenge\n";
        let rel = "Toy/Sidecar/Proofs/Allowed.lean";
        write(dir, rel, allowed);
        lint_v2_package(dir, &manifest).expect("allow-listed prover commands pass");
        fs::remove_file(dir.join(rel)).expect("remove");
        let scaffold = fs::read_to_string(dir.join("Toy/Proofs.lean")).expect("scaffold");
        assert!(
            lint_v2_prover_source("Toy/Proofs.lean", &scaffold).is_empty(),
            "the generated scaffold passes the prover allow-list"
        );
        write(dir, "Toy/Spec.lean", "module\n\nrun_cmd pure ()\n");
        let spec = lint_v2_package(dir, &manifest);
        assert!(
            spec.is_ok(),
            "generated modules get the base policy only: {spec:?}"
        );
    }

    const COUNTER_PROOF: &str = r"namespace Counter.Proof

open Counter

theorem neg_bump (c : NegCfg) :
    NegRefinesBase.Neg.call c .bump = .ok (⟨⟨c.tapes.y - 1⟩, c.state⟩, none, ()) := rfl

theorem neg_total (c : NegCfg) :
    NegRefinesBase.Neg.call c .total = .ok (c, none, (0 - c.tapes.y : Int)) := rfl

theorem base_bump (c : BaseCfg) :
    NegRefinesBase.Base.call c .bump = .ok (⟨⟨c.tapes.x + 1⟩, c.state⟩, none, ()) := rfl

theorem base_total (c : BaseCfg) :
    NegRefinesBase.Base.call c .total = .ok (c, none, c.tapes.x) := rfl

def negR (s1 : NegCfg × NegRefinesBase.Mode) (s2 : BaseCfg × NegRefinesBase.Mode) : Prop :=
  s2.1.tapes.x = -s1.1.tapes.y ∧ s2.2 = s1.2

theorem neg_total_sem : NegRefinesBase.Neg.sem.Total where
  init_total _ _ := ⟨((⟨⟨0⟩, ()⟩ : NegCfg), .idle), rfl⟩
  progress s _ := by
    rcases s with ⟨c, mode⟩
    cases mode with
    | idle => exact .inr ⟨[], .ret () (.ok ()), (c, .idle), .ret (.inl ⟨rfl, rfl, rfl⟩)⟩
    | call row =>
      cases row with
      | total =>
        exact .inl ⟨_, (c, .idle), .inr ⟨.total, c, none, _, rfl, neg_total c, rfl, rfl⟩⟩
      | bump =>
        exact .inl ⟨_, (_, .idle), .inr ⟨.bump, _, none, (), rfl, neg_bump c, rfl, rfl⟩⟩
  receptive _ _ q := nomatch q

def neg_sim : KayoPrelude.SimUp NegRefinesBase.Neg.sem NegRefinesBase.Base.sem :=
  KayoPrelude.SimUp.ofClosed negR
    (fun _ s1 h => ⟨((⟨⟨-s1.1.tapes.y⟩, ()⟩ : BaseCfg), .idle), rfl, rfl, h.symm⟩)
    (by
      rintro ⟨c1, m⟩ es s1' ⟨c2, m2⟩ ⟨hx, hm⟩ hs
      simp only at hx hm
      subst hm
      rcases hs with ⟨row, hidle, rfl, rfl⟩ | ⟨row, c', ev, v, hcall, happ, rfl, rfl⟩
      · exact ⟨(c2, .call row), .single (.inl ⟨row, hidle, rfl, rfl⟩), hx, rfl⟩
      · simp only at hcall
        subst hcall
        cases row with
        | total =>
          rw [neg_total] at happ
          cases happ
          refine ⟨(c2, .idle), .single (.inr ⟨.total, c2, none, c2.tapes.x, rfl, base_total c2, rfl, ?_⟩), hx, rfl⟩
          rw [hx, Int.zero_sub]
        | bump =>
          rw [neg_bump] at happ
          cases happ
          refine ⟨(_, .idle), .single (.inr ⟨.bump, _, none, (), rfl, base_bump c2, rfl, rfl⟩), ?_, rfl⟩
          show c2.tapes.x + 1 = -(c1.tapes.y - 1)
          omega)
    (by
      rintro ⟨c1, m⟩ es k s1' ⟨c2, m2⟩ ⟨hx, hm⟩ ht
      simp only at hx hm
      subst hm
      cases ht with
      | ret h =>
        rcases h with ⟨hidle, rfl, rfl⟩ | ⟨msg, rfl, rfl, row, hcall, hp⟩
        · exact ⟨_, .ofTerm (.ret (.inl ⟨hidle, rfl, rfl⟩))⟩
        · simp only at hcall
          subst hcall
          cases row <;> simp [neg_total, neg_bump] at hp
      | abort h => exact h.elim
      | call _ =>
        rename_i q
        exact nomatch q)

end Counter.Proof

namespace Counter.Challenge

public theorem NegRefinesBase : KayoPrelude.Refines Counter.NegRefinesBase.Neg.sem Counter.NegRefinesBase.Base.sem :=
  ⟨Counter.Proof.neg_total_sem, fun _ _ => trivial, ⟨Counter.Proof.neg_sim⟩⟩

end Counter.Challenge
";

    fn kayo_package(dir: &Path, src: &str, name: &str) -> V2Package {
        let core = crate::lang::elaborate_spec(src).expect("elaborate .kayo");
        let pkg = V2Package::from_core(&core, name).expect("from_core");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let opts = V2Options {
            prelude_dir: root.join("lean/kayo-prelude"),
            plausible_dir: None,
        };
        write_v2_package(&pkg, &opts, dir).expect("write v2 package");
        pkg
    }

    #[test]
    fn kayo_refinement_is_lowered_and_judged_by_six_sandboxed_kernels() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        kayo_package(dir, super::super::super::v2::sem_tests::COUNTER_KAYO, "Counter");
        let scaffold = fs::read_to_string(dir.join("Counter/Proofs.lean")).expect("scaffold");
        let header = scaffold
            .split_once("namespace Counter.Challenge")
            .expect("scaffold namespace")
            .0;
        write(dir, "Counter/Proofs.lean", &format!("{header}{COUNTER_PROOF}"));
        let verdict = timed("abi + two machines + refinement, paranoid", || {
            verify_refine_challenge(dir, true, None)
        })
        .expect("derived Sem refinement accepted");
        assert_eq!(verdict.summary.judgement, "accepted");
        assert!(verdict.summary.sandboxed, "comparator ran outside the sandbox");
        assert_eq!(verdict.summary.kernels.len(), 6, "{:?}", verdict.summary.kernels);
        for kernel in super::super::PARANOID_CHECKERS {
            assert!(
                verdict.summary.kernels.iter().any(|k| k == kernel),
                "missing {kernel}"
            );
        }
        assert_eq!(verdict.challenge_olean.len(), 64);

        edit(
            dir,
            "Counter/Proofs.lean",
            "show c2.tapes.x + 1 = -(c1.tapes.y - 1)\n          omega",
            "sorry",
        );
        let holed = verify_refine_challenge(dir, true, None)
            .expect_err("a sorry in the derived-Sem proof must be rejected")
            .to_string();
        assert!(holed.contains("sorry"), "{holed}");
    }

    #[test]
    fn corpus_refinements_lower_to_lean_that_builds() {
        let _lock = lake_lock();
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        let src = super::super::super::v2::sem_tests::corpus15();
        kayo_package(dir, &src, "Abi");
        build_v2_modules(
            dir,
            &["Abi.Spec".to_owned(), "Abi.Impl".to_owned(), "Abi.Challenge".to_owned()],
        )
        .expect("corpus 15 Spec/Impl/Challenge build");
    }
}

//! `KayoRefineChallenge` verification of a `kayo2lean v2` package.
//!
//! The trusted part of the package (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`,
//! `kayo-v2.toml`, `comparator.json`, `Pkg.Spec`, `Pkg.Impl`, `Pkg.Challenge`, `Pkg.Gen`) is
//! copied into a fresh staging directory, linted and built there before any prover code is
//! read. Only `Pkg/Proofs.lean` and `Pkg/Sidecar/**/*.lean` are then copied from the prover
//! (never any `.lake` build output), linted with the prover policy, and built inside `bwrap`
//! with the profile of `lake comparator`: read-only root and staging tree, covered home and
//! temporary directories, no network, and only the staging `.lake` writable, with the trusted
//! build artifacts bound read-only on top. The digest of every trusted artifact, including
//! `Challenge.olean`, must be unchanged after the prover build, after `lake comparator
//! [--paranoid]`, and after the sandboxed `leanexport` that the frozen 6-tuple is computed
//! from. A sidecar premise is proved only when its `thm_e2e_discharged_*` theorem was accepted
//! in this same comparator run.

use super::super::TOOLCHAIN;
use super::super::stmt_digest::ExportIndex;
use super::super::v2::{
    V2Manifest, header_imports, lint_v2_prover_source, lint_v2_source, proof_only_mentions,
};
use super::{
    AuditSummary, BUNDLED_KERNELS, PERMITTED_AXIOMS, ResolvedManifest, Sandbox, build_modules,
    check_toolchain, checked_output, collect_lean_files, declares_module, executable_digest,
    lake_command, lake_comparator, module_targets, proc_err, sandbox_required, stdlib_opaques,
    toolchain_bin, trusted_prelude, validate_lake_comparator_json, verify_prelude_resolution,
};
use crate::lang::cache::FrozenSixTuple;
use crate::lang::span::LangError;
use kayo_cas_core::v2::ToolchainDigest;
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

/// Files of the package root that the trusted harness takes from the package, and whether
/// each one is required.
const TRUSTED_ROOT_FILES: [(&str, bool); 5] = [
    ("lean-toolchain", true),
    ("lakefile.lean", true),
    ("kayo-v2.toml", true),
    ("comparator.json", true),
    ("lake-manifest.json", false),
];

/// Generated modules of `Pkg` that the trusted harness takes from the package, and whether
/// each one is required.
const TRUSTED_MODULES: [(&str, bool); 4] = [
    ("Spec", true),
    ("Impl", true),
    ("Challenge", true),
    ("Gen", false),
];

/// Modules of `Pkg` built before any prover code is read.
const FROZEN_MODULES: [&str; 3] = ["Spec", "Impl", "Challenge"];

fn read_manifest(dir: &Path) -> io::Result<V2Manifest> {
    let manifest: V2Manifest = toml::from_str(&fs::read_to_string(dir.join("kayo-v2.toml"))?)
        .map_err(|e| other(format!("invalid kayo-v2.toml: {e}")))?;
    let pkg = &manifest.package;
    if pkg.is_empty()
        || !pkg.starts_with(|c: char| c.is_ascii_uppercase())
        || !pkg.chars().all(|c| c.is_ascii_alphanumeric())
    {
        return Err(other(format!("invalid v2 package name `{pkg}`")));
    }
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
}

fn stage_trusted(dir: &Path, pkg: &str) -> io::Result<Staging> {
    let tmp = tempfile::Builder::new()
        .prefix("kayo-v2-stage-")
        .tempdir()?;
    let stage = tmp.path().canonicalize()?.join("pkg");
    fs::create_dir_all(stage.join(".lake"))?;
    let files = TRUSTED_ROOT_FILES.iter().map(|(f, req)| ((*f).to_owned(), *req)).chain(
        TRUSTED_MODULES
            .iter()
            .map(|(m, req)| (format!("{pkg}/{m}.lean"), *req)),
    );
    for (rel, required) in files {
        let src = dir.join(&rel);
        match fs::symlink_metadata(&src) {
            Ok(_) => copy_regular(&src, &stage.join(&rel))?,
            Err(e) if e.kind() == io::ErrorKind::NotFound && !required => {}
            Err(e) => return Err(other(format!("trusted package file {rel}: {e}"))),
        }
    }
    Ok(Staging { _tmp: tmp, dir: stage })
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

/// BLAKE3 digests of every build artifact of the trusted modules of `pkg` under `stage/.lake`.
fn frozen_artifacts(stage: &Path, pkg: &str) -> io::Result<BTreeMap<PathBuf, String>> {
    let mut out = BTreeMap::new();
    for base in [".lake/build/lib/lean", ".lake/build/ir"] {
        let dir = stage.join(base).join(pkg);
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        };
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let stem = name.split('.').next().unwrap_or_default();
            if !FROZEN_MODULES.contains(&stem) {
                continue;
            }
            if !entry.file_type()?.is_file() {
                return Err(other(format!(
                    "trusted build artifact {} is not a regular file",
                    entry.path().display()
                )));
            }
            let digest = blake3::hash(&fs::read(entry.path())?).to_hex().to_string();
            out.insert(entry.path(), digest);
        }
    }
    let challenge = stage
        .join(".lake/build/lib/lean")
        .join(pkg)
        .join("Challenge.olean");
    if !out.contains_key(&challenge) {
        return Err(other("trusted build produced no Challenge.olean"));
    }
    Ok(out)
}

fn check_frozen(
    stage: &Path,
    pkg: &str,
    frozen: &BTreeMap<PathBuf, String>,
    after: &str,
) -> io::Result<()> {
    let now = frozen_artifacts(stage, pkg)?;
    if &now != frozen {
        let changed: Vec<String> = frozen
            .keys()
            .chain(now.keys())
            .filter(|p| frozen.get(*p) != now.get(*p))
            .map(|p| {
                p.strip_prefix(stage)
                    .unwrap_or(p)
                    .display()
                    .to_string()
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        return Err(other(format!(
            "trusted build artifacts changed after {after}: {}",
            changed.join(", ")
        )));
    }
    Ok(())
}

/// Directories of every package Lake resolved for `stage`, which the sandbox binds read-only.
fn resolved_package_dirs(stage: &Path) -> io::Result<Vec<PathBuf>> {
    let manifest: ResolvedManifest =
        serde_json::from_slice(&fs::read(stage.join("lake-manifest.json"))?)
            .map_err(Error::other)?;
    let packages_dir = manifest
        .packages_dir
        .unwrap_or_else(|| PathBuf::from(".lake/packages"));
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

/// Run `lake <args>` in `stage` under the `lake comparator` sandbox profile: read-only root,
/// covered `/home`, `/root`, `/run`, `/tmp` and `/var`, no network or other namespaces, a
/// cleared environment, the toolchain, the resolved dependencies and the staging tree bound
/// read-only, only `stage/.lake` writable, and every path of `frozen` bound read-only on top.
///
/// Fails closed when the sandbox is required and `bwrap` is unavailable. Returns the output
/// and whether the command ran sandboxed.
fn sandboxed_lake(
    stage: &Path,
    args: &[String],
    frozen: &BTreeMap<PathBuf, String>,
) -> io::Result<(kayo_process::ProcessOutput, bool)> {
    let bin = toolchain_bin()?;
    let lake = bin.join("lake");
    let timeout = std::time::Duration::from_secs(600);
    if !sandbox_required() {
        let out = kayo_process::ProcessSpec::new(&lake)
            .current_dir(stage)
            .env("ELAN_TOOLCHAIN", TOOLCHAIN)
            .args(args)
            .timeout(timeout)
            .run()
            .map_err(proc_err)?;
        return Ok((out, false));
    }
    let sandbox = Sandbox::resolve().map_err(|e| {
        other(format!(
            "the prover build must run inside bwrap and no sandbox is available ({e}); set {}=1 only to opt out explicitly",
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
    readable.extend(resolved_package_dirs(stage)?);
    readable.push(stage.to_path_buf());
    for path in readable {
        bwrap_cmd.extend(["--ro-bind".into(), path.clone().into_os_string(), path.into_os_string()]);
    }
    let dot_lake = stage.join(".lake");
    bwrap_cmd.extend([
        "--bind".into(),
        dot_lake.clone().into_os_string(),
        dot_lake.into_os_string(),
    ]);
    for path in frozen.keys() {
        bwrap_cmd.extend([
            "--ro-bind".into(),
            path.clone().into_os_string(),
            path.clone().into_os_string(),
        ]);
    }
    let path_var = std::env::var_os("PATH").unwrap_or_default();
    let mut path_dirs = vec![bin.clone()];
    path_dirs.extend(std::env::split_paths(&path_var));
    let path_var = std::env::join_paths(path_dirs).map_err(Error::other)?;
    bwrap_cmd.extend(
        [
            OsString::from("--setenv"),
            "PATH".into(),
            path_var,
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
            stage.as_os_str().to_owned(),
            "--".into(),
            lake.into_os_string(),
        ]
        .into_iter()
        .chain(args.iter().map(OsString::from)),
    );
    let out = kayo_process::ProcessSpec::new(&sandbox.env)
        .args(bwrap_cmd)
        .current_dir(stage)
        .timeout(timeout)
        .run()
        .map_err(proc_err)?;
    Ok((out, true))
}

fn export_to_string(
    stage: &Path,
    module: &str,
    roots: &BTreeSet<&String>,
    frozen: &BTreeMap<PathBuf, String>,
) -> io::Result<(String, bool)> {
    let mut args = vec![
        "env".to_owned(),
        "leanexport".to_owned(),
        module.to_owned(),
        "--".to_owned(),
    ];
    args.extend(roots.iter().map(|r| (*r).clone()));
    let (out, sandboxed) = sandboxed_lake(stage, &args, frozen)?;
    if !out.success() {
        return Err(other(format!(
            "leanexport {module} failed ({}): {}",
            out.status,
            out.stderr_lossy()
        )));
    }
    let text = String::from_utf8(out.stdout)
        .map_err(|e| other(format!("non-UTF8 leanexport output: {e}")))?;
    Ok((text, sandboxed))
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
/// names of the pinned standard library).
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
    let six = FrozenSixTuple {
        stmt_digest: stmt.stmt_digest,
        subject_bound_impl: bound(&manifest.impl_roots)?,
        subject_bound_spec: bound(&manifest.spec_roots)?,
        toolchain_id: toolchain_id.content_digest(),
        comparator_cfg_digest,
        dep_manifest_digest,
    };
    Ok((six, stmt.stmt_cone))
}

/// Canonical frozen 6-tuple of the v2 package built in `dir` from the solution export
/// `export_ndjson`: [`compute_toolchain_digest`], the comparator configuration of `manifest`
/// under `paranoid` and the sandbox policy, and the bytes of `dir/lake-manifest.json`.
///
/// # Errors
/// Fails closed when `lake-manifest.json` or any toolchain tool is missing, and returns the
/// errors of [`six_tuple_from_export`].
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
    six_tuple_from_export(
        export_ndjson,
        manifest,
        toolchain_digest_io(dir)?,
        comparator_cfg_digest,
        FrozenSixTuple::dep_manifest_digest(&lake_manifest),
        stdlib_opaques(dir)?,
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
    if lint == Lint::Enforce {
        lint_v2_package(&stage, &manifest)?;
    }
    let trusted: Vec<String> = FROZEN_MODULES.iter().map(|m| format!("{pkg}.{m}")).collect();
    build_modules(&stage, &trusted, &trusted, "lake build (trusted v2 modules)")?;
    let prelude = trusted_prelude()?;
    verify_prelude_resolution(&stage, &prelude)?;
    let frozen = frozen_artifacts(&stage, &pkg)?;

    for rel in prover_files(dir, &pkg)? {
        copy_regular(&dir.join(&rel), &stage.join(&rel))?;
    }
    if lint == Lint::Enforce {
        lint_v2_package(&stage, &manifest)?;
    }
    let mut args = vec!["build".to_owned()];
    args.extend(module_targets(std::slice::from_ref(&manifest.solution_module)));
    let (out, prover_sandboxed) = sandboxed_lake(&stage, &args, &frozen)?;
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
    let parsed = lake_comparator(stage, &cfg_path, paranoid)?;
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
    let (export, export_sandboxed) =
        export_to_string(stage, &manifest.solution_module, &roots, &frozen)?;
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
        .get(&stage.join(".lake/build/lib/lean").join(pkg).join("Challenge.olean"))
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
    let parsed = lake_comparator(stage, &cfg_path, paranoid)?;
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

/// `lake build` of the named modules of a v2 package.
///
/// # Errors
/// Returns build failures.
pub fn build_v2_modules(dir: &Path, modules: &[String]) -> io::Result<String> {
    let out = lake_command()
        .current_dir(dir)
        .arg("build")
        .args(module_targets(modules))
        .timeout(std::time::Duration::from_secs(600))
        .run()
        .map_err(proc_err)?;
    checked_output(&out, "lake build (kayo2lean v2 modules)")
}

#[cfg(test)]
pub(crate) mod tests {
    use super::super::super::v2::tests::toy;
    use super::super::super::v2::{
        V2Decl, V2Options, V2Package, bitvec_width_cast, write_v2_package,
    };
    use super::*;
    use crate::lang::ast::ConstNatExpr;
    use std::time::Instant;

    const SIM_R: &str = "namespace Toy\n\ndef simR (a b : Nat) : Prop := a = b\n\nend Toy\n\n";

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
    #[expect(
        clippy::too_many_lines,
        reason = "one end-to-end scenario: live package, six-kernel judgement, and frozen-statement drift checks"
    )]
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

        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace(
                "PROOF",
                "by\n  have : 2 + 2 = 4 := by native_decide\n  exact True.intro",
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
        write(
            dir,
            "Toy/Sidecar/Proofs/Fast.lean",
            &SIDECAR.replace("PROOF", "True.intro"),
        );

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
    NegRefinesBase.Neg.apply c .bump = .ok (⟨⟨c.tapes.y - 1⟩, c.state⟩, none, ()) := rfl

theorem neg_total (c : NegCfg) :
    NegRefinesBase.Neg.apply c .total = .ok (c, none, (0 - c.tapes.y : Int)) := rfl

theorem base_bump (c : BaseCfg) :
    NegRefinesBase.Base.apply c .bump = .ok (⟨⟨c.tapes.x + 1⟩, c.state⟩, none, ()) := rfl

theorem base_total (c : BaseCfg) :
    NegRefinesBase.Base.apply c .total = .ok (c, none, c.tapes.x) := rfl

def negR (s1 : NegCfg × List NegRefinesBase.Row) (s2 : BaseCfg × List NegRefinesBase.Row) : Prop :=
  s2.1.tapes.x = -s1.1.tapes.y ∧ s2.2 = s1.2

theorem neg_total_sem : NegRefinesBase.Neg.sem.Total where
  init_total q _ := ⟨((⟨⟨0⟩, ()⟩ : NegCfg), q), rfl⟩
  progress s _ := by
    rcases s with ⟨c, rows⟩
    cases rows with
    | nil => exact .inr ⟨[], .ret [] (.ok ()), (c, []), .ret ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    | cons row rest =>
      cases row with
      | total =>
        exact .inl ⟨_, (c, rest), .total, rest, c, none, _, rfl, neg_total c, rfl, rfl⟩
      | bump =>
        exact .inl ⟨_, (_, rest), .bump, rest, _, none, (), rfl, neg_bump c, rfl, rfl⟩
  receptive _ _ q := nomatch q

def neg_sim : KayoPrelude.SimUp NegRefinesBase.Neg.sem NegRefinesBase.Base.sem :=
  KayoPrelude.SimUp.ofClosed negR
    (fun q s1 h => ⟨((⟨⟨-s1.1.tapes.y⟩, ()⟩ : BaseCfg), q), rfl, rfl, h.symm⟩)
    (by
      rintro ⟨c1, rows1⟩ es s1' ⟨c2, rows2⟩ ⟨hx, hr⟩ ⟨row, rest, c', ev, v, h2, happ, rfl, rfl⟩
      simp only at hx hr h2
      subst hr h2
      cases row with
      | total =>
        rw [neg_total] at happ
        cases happ
        refine ⟨(c2, rest), .single ⟨.total, rest, c2, none, c2.tapes.x, rfl, base_total c2, rfl, ?_⟩, hx, rfl⟩
        simp only [hx, Int.zero_sub]
      | bump =>
        rw [neg_bump] at happ
        cases happ
        refine ⟨(_, rest), .single ⟨.bump, rest, _, none, (), rfl, base_bump c2, rfl, rfl⟩, ?_, rfl⟩
        show c2.tapes.x + 1 = -(c1.tapes.y - 1)
        omega)
    (by
      rintro ⟨c1, rows1⟩ es k s1' ⟨c2, rows2⟩ ⟨hx, hr⟩ ht
      simp only at hx hr
      subst hr
      cases ht with
      | ret h =>
        rcases h with ⟨rfl, ⟨h1, rfl⟩ | ⟨row, rest, _, ⟨hp, _⟩ | ⟨msg, hp, _⟩⟩⟩
        · exact ⟨_, .ofTerm (.ret ⟨rfl, .inl ⟨h1, rfl⟩⟩)⟩
        · cases row <;> simp [neg_total, neg_bump] at hp
        · cases row <;> simp [neg_total, neg_bump] at hp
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
            "show c2.tapes.x + 1 = -(c1.tapes.y - 1)\n        omega",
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
        let src = fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../semantics/kayo-lang/corpus/15-abi-refinement-v2.kayo"),
        )
        .expect("corpus 15");
        kayo_package(dir, &src, "Abi");
        build_v2_modules(
            dir,
            &["Abi.Spec".to_owned(), "Abi.Impl".to_owned(), "Abi.Challenge".to_owned()],
        )
        .expect("corpus 15 Spec/Impl/Challenge build");
    }
}

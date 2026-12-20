//! Source inputs shared by Lean policy scans and Lake package fingerprints.

use super::{TOOLCHAIN, checked_output, proc_err};
use kayo_cas_core::update_len_prefixed;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};

#[derive(Deserialize)]
struct Lakefile {
    #[serde(rename = "srcDir", default)]
    src_dir: PathBuf,
    #[serde(rename = "lean_lib", default)]
    libraries: Vec<Library>,
    #[serde(default)]
    require: Vec<Requirement>,
}

#[derive(Deserialize)]
struct Library {
    #[serde(rename = "srcDir", default)]
    src_dir: PathBuf,
}

#[derive(Deserialize)]
struct Requirement {
    path: Option<PathBuf>,
    source: Option<Source>,
}

#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "lowercase")]
enum Source {
    Path { dir: PathBuf },
    Git,
}

#[derive(Deserialize)]
struct Manifest {
    #[serde(default)]
    packages: Vec<Source>,
}

#[derive(Default)]
struct PackageInputs {
    deps: BTreeSet<PathBuf>,
    tools_roots: BTreeSet<PathBuf>,
}

impl PackageInputs {
    fn add_toml(&mut self, root: &Path, src: &str) -> io::Result<()> {
        let config: Lakefile = toml::from_str(src).map_err(Error::other)?;
        for req in config.require {
            if let Some(path) = req.path {
                self.deps.insert(path);
            }
            if let Some(Source::Path { dir }) = req.source {
                self.deps.insert(dir);
            }
        }
        let package = root.join(config.src_dir);
        let libraries = config
            .libraries
            .into_iter()
            .map(|lib| package.join(lib.src_dir));
        let tools = root.join("tools");
        for dir in std::iter::once(package.clone()).chain(libraries) {
            if dir.try_exists()? {
                let resolved = dir.canonicalize()?;
                if dir.starts_with(&tools) || resolved.starts_with(&tools) {
                    self.tools_roots.insert(resolved);
                }
            }
        }
        Ok(())
    }

    fn load(dir: &Path) -> io::Result<Self> {
        let root = dir.canonicalize()?;
        let mut inputs = Self::default();
        let toml = root.join("lakefile.toml");
        if toml.try_exists()? {
            inputs
                .add_toml(&root, &fs::read_to_string(&toml)?)
                .map_err(|e| at(&toml, &e))?;
        }
        if root.join("lakefile.lean").try_exists()? {
            inputs.add_toml(&root, &lean_config(&root)?)?;
        }
        Ok(inputs)
    }
}

fn lean_config(root: &Path) -> io::Result<String> {
    // A Lake path is a Lean term. Ask the pinned Lake to elaborate the local
    // configuration without resolving packages or updating the manifest.
    let tmp = tempfile::tempdir()?;
    let config = tmp.path().join("lakefile.toml");
    let out = kayo_process::ProcessSpec::new("lake")
        .current_dir(root)
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .args(["-R", "-f", "lakefile.lean", "translate-config", "toml"])
        .arg(&config)
        .timeout(std::time::Duration::from_secs(60))
        .run()
        .map_err(proc_err)?;
    checked_output(&out, "lake translate-config")?;
    fs::read_to_string(config)
}

pub(super) fn tools_roots(dir: &Path) -> io::Result<BTreeSet<PathBuf>> {
    if !dir.join("tools").try_exists()? {
        return Ok(BTreeSet::new());
    }
    Ok(PackageInputs::load(dir)?.tools_roots)
}

pub(super) fn collect_inputs(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    collect_tree(dir, tools_roots(dir)?.is_empty(), out)
}

fn collect_tree(dir: &Path, skip_tools: bool, out: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".lake" || name == ".git" || (skip_tools && name == "tools") {
            continue;
        }
        let path = entry.path();
        let ty = entry.file_type().map_err(|e| at(&path, &e))?;
        let target = if ty.is_symlink() {
            fs::metadata(&path).map_err(|e| at(&path, &e))?.file_type()
        } else {
            ty
        };
        if target.is_dir() {
            if ty.is_symlink() {
                return Err(Error::other(format!(
                    "unsupported linked Lean directory {}",
                    path.display()
                )));
            }
            collect_tree(&path, false, out)?;
        } else if path.extension().is_some_and(|e| e == "lean" || e == "toml")
            || name == "lean-toolchain"
            || name == "lake-manifest.json"
        {
            if !target.is_file() {
                return Err(Error::other(format!(
                    "expected a regular Lean input at {}",
                    path.display()
                )));
            }
            out.push(path);
        }
    }
    Ok(())
}

/// Fingerprint the package and all declared local dependencies, including cycles.
///
/// # Errors
/// Returns an error for unreadable inputs or unresolved Lake configurations.
pub fn package_digest(dir: &Path) -> io::Result<kayo_kore::ContentDigest> {
    let mut visited = BTreeMap::new();
    let mut pending = vec![dir.to_owned()];
    let mut h = blake3::Hasher::new();
    while let Some(path) = pending.pop() {
        let root = path.canonicalize().map_err(|e| at(&path, &e))?;
        // Encode graph edges by traversal index, independent of checkout location.
        let index = visited.len() as u64;
        let id = *visited.entry(root.clone()).or_insert(index);
        h.update(&id.to_le_bytes());
        if id != index {
            continue;
        }
        let mut files = Vec::new();
        let PackageInputs {
            mut deps,
            tools_roots,
        } = PackageInputs::load(&root).map_err(|e| at(&root, &e))?;
        collect_tree(&root, tools_roots.is_empty(), &mut files).map_err(|e| at(&root, &e))?;
        files.sort();
        h.update(&(files.len() as u64).to_le_bytes());
        for file in files {
            let rel = file.strip_prefix(&root).map_err(Error::other)?;
            let bytes = fs::read(&file).map_err(|e| at(&file, &e))?;
            update_len_prefixed(&mut h, rel.as_os_str().as_encoded_bytes());
            update_len_prefixed(&mut h, &bytes);
            if rel == Path::new("lake-manifest.json") {
                let manifest: Manifest =
                    serde_json::from_slice(&bytes).map_err(|e| at(&file, &Error::other(e)))?;
                for package in manifest.packages {
                    if let Source::Path { dir } = package {
                        deps.insert(dir);
                    }
                }
            }
        }
        h.update(&(deps.len() as u64).to_le_bytes());
        for dep in deps {
            if dep.as_os_str().is_empty() {
                return Err(Error::other(format!(
                    "empty Lake dependency path in {}",
                    root.display()
                )));
            }
            update_len_prefixed(&mut h, dep.as_os_str().as_encoded_bytes());
            pending.push(root.join(dep));
        }
    }
    Ok(kayo_kore::ContentDigest::from_bytes(
        *h.finalize().as_bytes(),
    ))
}

fn at(path: &Path, error: &Error) -> Error {
    Error::new(error.kind(), format!("{}: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_root_tools_are_excluded_from_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::create_dir(root.join("tools"))?;
        fs::create_dir_all(root.join("Proofs/tools"))?;
        fs::write(root.join("lakefile.toml"), "srcDir='Proofs/tools'")?;
        let extra = root.join("Proofs/tools/Extra.lean");
        fs::write(&extra, "def x := 1")?;
        let before = package_digest(root)?;
        fs::write(root.join("tools/Extra.lean"), "def x := 2")?;
        assert_eq!(before, package_digest(root)?);
        fs::write(extra, "def x := 3")?;
        assert_ne!(before, package_digest(root)?);
        Ok(())
    }

    #[test]
    fn dependency_tools_source_roots_invalidate_package_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let dep = tmp.path().join("dep");
        fs::create_dir(&root)?;
        fs::create_dir_all(dep.join("tools"))?;
        fs::write(
            root.join("lakefile.toml"),
            "[[require]]\nname='dep'\npath='../dep'",
        )?;
        let source = dep.join("tools/Proof.lean");
        for (file, config) in [
            (
                "lakefile.toml",
                "name='dep'\nsrcDir='tools'\n[[lean_lib]]\nname='Proof'",
            ),
            (
                "lakefile.toml",
                "name='dep'\n[[lean_lib]]\nname='Proof'\nsrcDir='./tools'",
            ),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage dep\nlean_lib Proof where\n  srcDir := \"tools\"\n",
            ),
        ] {
            fs::write(dep.join(file), config)?;
            fs::write(&source, "def proof := 1")?;
            let mut modules = Vec::new();
            super::super::collect_modules(&dep, "", &mut modules)?;
            assert_eq!(modules, ["Proof"]);
            let warm = package_digest(&root)?;
            assert_eq!(warm, package_digest(&root)?);
            fs::write(&source, "def proof := 2")?;
            assert_ne!(warm, package_digest(&root)?);
            fs::remove_file(dep.join(file))?;
        }
        Ok(())
    }

    #[test]
    fn transitive_lake_sources_invalidate_an_unchanged_manifest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let middle = tmp.path().join("middle");
        let helper = tmp.path().join("helper");
        let leaf = tmp.path().join("leaf");
        for dir in [&root, &middle, &helper, &leaf] {
            fs::create_dir(dir)?;
        }
        fs::write(
            root.join("lakefile.toml"),
            "[[require]]\nname='middle'\npath='../middle'",
        )?;
        fs::write(root.join("lake-manifest.json"), r#"{"packages":[]}"#)?;
        fs::write(
            middle.join("lakefile.lean"),
            r#"import Lake
open Lake DSL
package middle
-- require absent from "../absent"
require helper from
  ".." / "helper"
"#,
        )?;
        fs::write(
            helper.join("lake-manifest.json"),
            r#"{"packages":[
            {"type":"git","name":"remote"},
            {"type":"path","name":"leaf","dir":"../leaf"}
        ]}"#,
        )?;
        fs::write(
            leaf.join("lakefile.toml"),
            "[[require]]\nname='root'\nsource={type='path', dir='../root/.'}",
        )?;
        let proof = helper.join("Proof.lean");
        fs::write(&proof, "def n := 1")?;
        let initial = package_digest(&root)?;
        assert_eq!(initial, package_digest(&root)?);
        fs::write(&proof, "def n := 2")?;
        let changed = package_digest(&root)?;
        assert_ne!(initial, changed);
        fs::create_dir(leaf.join("target"))?;
        fs::write(leaf.join("target/Proof.lean"), "def m := 3")?;
        assert_ne!(changed, package_digest(&root)?);
        fs::remove_dir_all(&leaf)?;
        let err = package_digest(&root).expect_err("missing transitive dependency");
        assert!(err.to_string().contains("leaf"), "{err}");
        Ok(())
    }

    #[test]
    fn invalid_dependency_or_source_never_yields_a_partial_digest() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let manifest = dir.join("lake-manifest.json");
        fs::write(&manifest, r#"{"packages":[{"type":"path"}]}"#)?;
        assert!(package_digest(dir).is_err());
        fs::write(&manifest, r#"{"packages":[{"type":"path","dir":"dep"}]}"#)?;
        assert!(package_digest(dir).is_err());
        fs::write(dir.join("dep"), "")?;
        assert!(package_digest(dir).is_err());
        fs::remove_file(dir.join("dep"))?;
        fs::create_dir(dir.join("dep"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dep = dir.join("dep");
            fs::set_permissions(&dep, fs::Permissions::from_mode(0o000))?;
            if fs::read_dir(&dep).is_err() {
                assert_eq!(
                    package_digest(dir)
                        .expect_err("unreadable dependency")
                        .kind(),
                    io::ErrorKind::PermissionDenied
                );
            }
            fs::set_permissions(&dep, fs::Permissions::from_mode(0o700))?;
            std::os::unix::fs::symlink("missing", dir.join("dep/Broken.lean"))?;
            assert!(package_digest(dir).is_err());
        }
        Ok(())
    }

    #[test]
    fn policy_and_digest_include_target_and_hidden_sources() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let empty = package_digest(dir)?;
        for ignored in [".lake", ".git", "tools"] {
            fs::create_dir(dir.join(ignored))?;
            fs::write(dir.join(ignored).join("Ignore.lean"), "namespace Lean")?;
        }
        assert_eq!(empty, package_digest(dir)?);
        super::super::scan_implemented_by(dir)?;
        for included in ["target", ".hidden"] {
            let child = dir.join(included);
            fs::create_dir(&child)?;
            fs::write(child.join("Policy.lean"), "namespace Lean")?;
            assert_ne!(empty, package_digest(dir)?);
            assert!(super::super::scan_implemented_by(dir).is_err());
            fs::remove_dir_all(child)?;
        }
        Ok(())
    }
}

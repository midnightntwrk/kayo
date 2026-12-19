//! Pinned Lake builds, kernel audits and content-addressed freeze receipts.
use super::TOOLCHAIN;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId, update_len_prefixed,
};
use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};
use std::io::{self, Error};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const LEAN_RECEIPT_NAMESPACE: &str = "lean-freeze-receipt";
const LEAN_RECEIPT_SCHEMA: u16 = 2;
const DOMAIN_LEAN_RECEIPT: &[u8] = b"kayo-cli:v1:lean-freeze-receipt\0";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct LeanFreezeReceipt {
    freeze_sha: ContentDigest,
    module_hashes: BTreeMap<String, ContentDigest>,
    audit_script_sha: ContentDigest,
    closure: ContentDigest,
    verified_ok: bool,
}

fn hash_package(
    dir: &Path,
    seen: &mut BTreeSet<PathBuf>,
    hash: &mut blake3::Hasher,
) -> io::Result<()> {
    let root = dir.canonicalize()?;
    if !seen.insert(root.clone()) {
        return Ok(());
    }
    update_len_prefixed(hash, root.as_os_str().as_encoded_bytes());
    let mut paths = BTreeSet::new();
    let mut modules = vec![];
    collect_modules(&root, "", &mut modules)?;
    modules.sort();
    for file in modules
        .into_iter()
        .map(|m| format!("{}.lean", m.replace('.', "/")))
        .chain(
            [
                "lean-toolchain",
                "lakefile.lean",
                "lakefile.toml",
                "lake-manifest.json",
            ]
            .map(String::from),
        )
    {
        let path = root.join(&file);
        if !path.try_exists()? {
            continue;
        }
        let src = fs::read_to_string(path)?;
        update_len_prefixed(hash, file.as_bytes());
        update_len_prefixed(hash, src.as_bytes());
        match file.as_str() {
            "lake-manifest.json" => {
                let lock: serde_json::Value = serde_json::from_str(&src)?;
                for pkg in lock["packages"]
                    .as_array()
                    .ok_or_else(|| Error::other("missing Lake packages"))?
                {
                    if pkg["type"] == "path" {
                        let dir = pkg["dir"]
                            .as_str()
                            .ok_or_else(|| Error::other("missing Lake path"))?;
                        paths.insert(root.join(dir));
                    }
                }
            }
            "lakefile.toml" => {
                let config: toml::Value = toml::from_str(&src).map_err(Error::other)?;
                for pkg in config
                    .get("require")
                    .and_then(toml::Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    if let Some(dir) = pkg.get("path").and_then(toml::Value::as_str) {
                        paths.insert(root.join(dir));
                    }
                }
            }
            "lakefile.lean" => {
                let flat = src
                    .lines()
                    .map(|line| line.split("--").next().unwrap_or_default())
                    .collect::<Vec<_>>()
                    .join(" ");
                for req in flat.split("require ").skip(1) {
                    let Some((_, tail)) = req.split_once("from ") else {
                        continue;
                    };
                    if let Some(literal) = tail.trim_start().strip_prefix('"') {
                        let (dir, _) = literal
                            .split_once('"')
                            .ok_or_else(|| Error::other("invalid Lake path"))?;
                        paths.insert(root.join(dir));
                    } else if !tail.trim_start().starts_with("git ") {
                        return Err(Error::other("cannot verify computed Lake dependency path"));
                    }
                }
            }
            _ => {}
        }
    }
    for path in paths {
        hash_package(&path, seen, hash)?;
    }
    Ok(())
}

fn compute_lean_receipt_inputs(
    dir: &Path,
    freeze_path: &Path,
    modules: &[String],
    binding: &str,
) -> Result<(ContentDigest, LeanFreezeReceipt, usize), io::Error> {
    let freeze = fs::read_to_string(freeze_path)?;
    let freeze_sha = ContentDigest::from_bytes(*blake3::hash(freeze.as_bytes()).as_bytes());
    let audit_script_sha =
        ContentDigest::from_bytes(*blake3::hash(include_bytes!("Audit.lean")).as_bytes());
    let toolchain_bytes = fs::read(dir.join("lean-toolchain")).unwrap_or_default();
    let lakefile_bytes = fs::read(dir.join("lakefile.lean")).unwrap_or_default();

    let mut module_hashes = BTreeMap::new();
    for module in modules {
        let rel_path = format!("{}.lean", module.replace('.', "/"));
        let bytes = fs::read(dir.join(&rel_path))?;
        let digest = ContentDigest::from_bytes(*blake3::hash(&bytes).as_bytes());
        module_hashes.insert(module.clone(), digest);
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_LEAN_RECEIPT);
    update_len_prefixed(&mut hasher, binding.as_bytes());
    hash_package(dir, &mut BTreeSet::new(), &mut hasher)?;
    hasher.update(freeze_sha.as_bytes());
    hasher.update(audit_script_sha.as_bytes());
    update_len_prefixed(&mut hasher, &toolchain_bytes);
    update_len_prefixed(&mut hasher, &lakefile_bytes);
    for file in ["lakefile.toml", "lake-manifest.json"] {
        update_len_prefixed(&mut hasher, &fs::read(dir.join(file)).unwrap_or_default());
    }
    let mod_count = u64::try_from(module_hashes.len()).unwrap_or(u64::MAX);
    hasher.update(&mod_count.to_le_bytes());
    for (name, digest) in &module_hashes {
        update_len_prefixed(&mut hasher, name.as_bytes());
        hasher.update(digest.as_bytes());
    }
    let payload_digest = ContentDigest::from_bytes(*hasher.finalize().as_bytes());
    Ok((
        payload_digest,
        LeanFreezeReceipt {
            freeze_sha,
            module_hashes,
            audit_script_sha,
            closure: payload_digest,
            verified_ok: true,
        },
        freeze.lines().skip(3).count(),
    ))
}

fn try_lean_receipt_hit(
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    payload_digest: ContentDigest,
    expected: &LeanFreezeReceipt,
) -> bool {
    let key = CacheKey::new(
        LEAN_RECEIPT_NAMESPACE,
        LEAN_RECEIPT_SCHEMA,
        toolchain.clone(),
        payload_digest,
    );
    let Ok(Some(blob_digest)) = cache.get_ref(LEAN_RECEIPT_NAMESPACE, &key) else {
        return false;
    };
    let Ok(Some(blob)) = cache.get_blob(&blob_digest) else {
        return false;
    };
    if blob.kind != CacheArtifactKind::LeanReceipt || blob.schema != LEAN_RECEIPT_SCHEMA {
        return false;
    }
    serde_json::from_slice::<LeanFreezeReceipt>(&blob.payload)
        .is_ok_and(|stored| stored.verified_ok && stored == *expected)
}

fn store_lean_receipt(
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    payload_digest: ContentDigest,
    receipt: &LeanFreezeReceipt,
) {
    let Ok(payload) = serde_json::to_vec(receipt) else {
        return;
    };
    let key = CacheKey::new(
        LEAN_RECEIPT_NAMESPACE,
        LEAN_RECEIPT_SCHEMA,
        toolchain.clone(),
        payload_digest,
    );
    if let Ok(lease) = cache.acquire_lease(LEAN_RECEIPT_NAMESPACE)
        && let Ok(digest) = cache.put_blob(
            CacheArtifactKind::LeanReceipt,
            LEAN_RECEIPT_SCHEMA,
            &[],
            &payload,
        )
    {
        let _ = cache.put_ref(LEAN_RECEIPT_NAMESPACE, &key, digest);
        drop(lease);
    }
}

fn collect_modules(dir: &Path, prefix: &str, out: &mut Vec<String>) -> Result<(), io::Error> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name == ".lake" || name == ".git" || name == "lakefile.lean" {
            continue;
        }
        if entry.file_type()?.is_symlink() && path.is_dir() {
            return Err(Error::other("unsupported linked Lean directory"));
        }
        if entry.file_type()?.is_dir() {
            collect_modules(&path, &format!("{prefix}{name}."), out)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            let module = format!("{prefix}{stem}");
            if module.split('.').any(|s| {
                s.is_empty()
                    || !s
                        .chars()
                        .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
            }) {
                return Err(Error::other(format!(
                    "unsupported Lean module path {}",
                    path.display()
                )));
            }
            out.push(module);
        }
    }
    Ok(())
}

fn audit(dir: &Path, cmd: Mode, modules: &[String], binding: &str) -> io::Result<String> {
    let mut audit = Command::new("lake");
    audit
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .stdin(Stdio::piped())
        .env("KAYO_AUDIT_MODULES", modules.join(","))
        .env_remove("KAYO_FREEZE_FILE")
        .env_remove("KAYO_FREEZE_MODE");
    match cmd {
        Mode::Record(out) => {
            audit
                .env("KAYO_FREEZE_MODE", "record")
                .env("KAYO_FREEZE_FILE", std::path::absolute(out)?);
        }
        Mode::Check(freeze) => {
            audit.env("KAYO_FREEZE_FILE", std::path::absolute(freeze)?);
        }
        _ => {}
    }
    let mut child = audit.spawn()?;
    let mut input = child
        .stdin
        .take()
        .ok_or_else(|| Error::other("missing Lean input pipe".to_owned()))?;
    for module in modules {
        writeln!(input, "import «{}»", module.replace('.', "».«"))?;
    }
    input.write_all(include_bytes!("Audit.lean"))?;
    writeln!(input, "{binding}")?;
    drop(input);
    checked(&child.wait_with_output()?)
}

/// Operation on a Lean package.
#[derive(Clone, Copy)]
pub enum Mode<'a> {
    /// Compile only, optionally reporting heartbeats.
    Build(bool),
    /// Check axioms and forbidden tokens.
    Audit,
    /// Record exported roots.
    Record(&'a Path),
    /// Require exact frozen roots.
    Check(&'a Path),
}

fn checked(output: &std::process::Output) -> io::Result<String> {
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if output.status.success() {
        Ok(text)
    } else {
        Err(Error::other(format!(
            "Lean verification failed ({}) {text}",
            output.status
        )))
    }
}

/// Run Lake in the pinned project. Only a successful kernel check can populate the cache.
///
/// # Errors
/// Returns diagnostics from the build, audit, or freeze comparison.
pub fn run(dir: &Path, mode: Mode, cache: Option<&dyn ArtifactCache>) -> io::Result<String> {
    run_bound(dir, mode, cache, "")
}

pub(crate) fn run_bound(
    dir: &Path,
    mode: Mode,
    cache: Option<&dyn ArtifactCache>,
    binding: &str,
) -> io::Result<String> {
    if fs::read_to_string(dir.join("lean-toolchain"))?.trim() != TOOLCHAIN {
        return Err(Error::other(format!("expected {TOOLCHAIN}")));
    }
    let mut modules = vec![];
    collect_modules(dir, "", &mut modules)?;
    modules.sort();
    let tc = ToolchainId::current().with_lean_version(TOOLCHAIN);
    let mut receipt = if let Mode::Check(path) = mode
        && dir.join("lake-manifest.json").try_exists()?
    {
        let (digest, expected, count) = compute_lean_receipt_inputs(dir, path, &modules, binding)?;
        if cache.is_some_and(|store| try_lean_receipt_hit(store, &tc, digest, &expected)) {
            return Ok(format!(
                "Verified cached Lean freeze receipt ({} modules, key={})\nVerified {count} theorems against {}",
                modules.len(),
                &digest.to_string()[..12],
                path.display()
            ));
        }
        Some((path, expected))
    } else {
        None
    };
    let mut build = Command::new("lake");
    build
        .current_dir(dir)
        .arg("-R")
        .arg(format!("-Ksources={}", modules.join(",")));
    if matches!(mode, Mode::Build(true)) {
        build.arg("-Kheartbeats=true").env("KAYO_HEARTBEATS", "1");
    }
    let mut log = checked(&build.arg("build").output()?)?;
    if let Mode::Check(path) = mode
        && receipt.is_none()
    {
        let (_, expected, _) = compute_lean_receipt_inputs(dir, path, &modules, binding)?;
        receipt = Some((path, expected));
    }
    if !matches!(mode, Mode::Build(_)) {
        let report = audit(dir, mode, &modules, binding)
            .map_err(|err| Error::new(err.kind(), format!("{log}{err}")))?;
        log.push_str(&report);
    }
    if let Some((path, expected)) = receipt {
        let (digest, after, _) = compute_lean_receipt_inputs(dir, path, &modules, binding)?;
        if after != expected {
            return Err(Error::other("Lean package changed during verification"));
        }
        if let Some(store) = cache {
            store_lean_receipt(store, &tc, digest, &expected);
        }
    }
    Ok(log)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::MemoryCache;
    use tempfile::tempdir;

    #[test]
    fn transitive_path_inputs_and_sealed_spec_invalidate_receipts() {
        let tmp = tempdir().expect("root");
        let root = tmp.path().join("proof");
        let dep = tmp.path().join("dep");
        let leaf = tmp.path().join("leaf");
        for dir in [&root, &dep, &leaf] {
            fs::create_dir(dir).expect("dir");
        }
        let freeze = root.join("freeze.txt");
        fs::write(&freeze, "roots").expect("freeze");
        fs::write(root.join("lakefile.lean"), "require dep from \"../dep\"").expect("dep");
        fs::write(
            dep.join("lakefile.toml"),
            "[[require]]\nname='leaf'\npath='../leaf'",
        )
        .expect("leaf");
        let file = leaf.join("Lib.lean");
        fs::write(&file, "def x := 1").expect("source");
        let key = |spec| {
            compute_lean_receipt_inputs(&root, &freeze, &[], spec)
                .expect("inputs")
                .0
        };
        let initial = key("first");
        assert_ne!(initial, key("changed"));
        fs::write(&file, "def x := 2").expect("edit");
        assert_ne!(initial, key("first"));

        fs::write(root.join("lakefile.lean"), "import Lake").expect("manifest only");
        fs::write(
            root.join("lake-manifest.json"),
            r#"{"packages":[{"type":"path","dir":"../dep"}]}"#,
        )
        .expect("manifest");
        let resolved = key("first");
        fs::write(&file, "def x := 3").expect("transitive edit");
        assert_ne!(resolved, key("first"));
    }

    #[test]
    fn lean_freeze_receipt_skips_unchanged_and_invalidates_on_module_or_toolchain_edit() {
        let dir = tempdir().expect("tempdir");
        fs::write(dir.path().join("lean-toolchain"), format!("{TOOLCHAIN}\n")).expect("tc");
        fs::write(dir.path().join("lakefile.lean"), "package demo\n").expect("lakefile");
        fs::create_dir_all(dir.path().join("Spec")).expect("mkdir");
        fs::write(dir.path().join("Spec/Ast.lean"), "def x := 1\n").expect("ast");
        let freeze = dir.path().join("freeze.txt");
        fs::write(&freeze, "kayo-freeze/v3\nthm|abc|def\n").expect("freeze");

        let modules = vec!["Spec.Ast".to_owned()];
        let (digest1, receipt1, _) =
            compute_lean_receipt_inputs(dir.path(), &freeze, &modules, "").expect("inputs");
        let cache = MemoryCache::new();
        let tc1 = ToolchainId::dev().with_lean_version("Lean 4.37.0");

        assert!(!try_lean_receipt_hit(&cache, &tc1, digest1, &receipt1));
        store_lean_receipt(&cache, &tc1, digest1, &receipt1);
        assert!(try_lean_receipt_hit(&cache, &tc1, digest1, &receipt1));

        // Lean toolchain change must miss.
        let tc2 = ToolchainId::dev().with_lean_version("Lean 4.38.0");
        assert!(!try_lean_receipt_hit(&cache, &tc2, digest1, &receipt1));

        // 1-byte edit to any Lean module must miss.
        fs::write(dir.path().join("Spec/Ast.lean"), "def x := 2\n").expect("edit ast");
        let (digest2, receipt2, _) =
            compute_lean_receipt_inputs(dir.path(), &freeze, &modules, "").expect("inputs2");
        assert_ne!(digest1, digest2);
        assert!(!try_lean_receipt_hit(&cache, &tc1, digest2, &receipt2));
    }
}

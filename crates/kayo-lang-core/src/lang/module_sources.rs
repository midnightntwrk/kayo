#![forbid(unsafe_code)]
//! Snapshot of every module source a specification loads, for content-addressing in-memory
//! source overrides without parsing or elaborating them.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use kayo_cas_core::ContentDigest;

use super::ast::{Program, TopItem};
use super::core_hash::QualKey;
use super::parser::parse_program;
use super::{LangError, load_program_and_sources_confined, resolve};

struct ModuleSource {
    id: String,
    path: PathBuf,
    canonical: PathBuf,
    package: Option<(String, String)>,
    package_aliases: BTreeMap<String, String>,
    imports: BTreeSet<String>,
    text: String,
    digest: blake3::Hash,
}

impl ModuleSource {
    /// Same precedence as the module loader: exact path, canonical path, then scoped override key.
    fn overridden<'a>(&self, overrides: &'a BTreeMap<PathBuf, String>) -> Option<&'a String> {
        overrides
            .get(&self.path)
            .or_else(|| overrides.get(&self.canonical))
            .or_else(|| overrides.get(&super::override_key(&self.id)))
    }
}

/// Every module source reachable from one entry file, in loader order.
pub struct ModuleSources {
    modules: Vec<ModuleSource>,
}

impl ModuleSources {
    /// Loads `entry` with its imports and keeps the source text of each module.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on filesystem, parse, or module resolution failure.
    pub fn load(entry: &Path) -> Result<(Program, Self), LangError> {
        Self::load_confined(entry, None)
    }

    /// Same as [`Self::load`], rejecting any entry, enclosing manifest, dependency, or imported
    /// module whose canonical path escapes `confined_root` before reading from disk.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] on confinement escape, filesystem, parse, or module resolution failure.
    pub fn load_confined(
        entry: &Path,
        confined_root: Option<&Path>,
    ) -> Result<(Program, Self), LangError> {
        let (program, loaded) =
            load_program_and_sources_confined(entry, &BTreeMap::new(), confined_root)?;
        let modules = loaded
            .into_iter()
            .map(|source| {
                let imports = program
                    .modules
                    .iter()
                    .find(|m| m.id == source.module)
                    .map(|m| m.imports.iter().cloned().collect())
                    .unwrap_or_default();
                let package = program
                    .decl_modules
                    .package(QualKey::split_module_id(&source.module).0)
                    .map(|p| (p.name.clone(), p.version.clone()));
                ModuleSource {
                    canonical: std::fs::canonicalize(&source.file)
                        .unwrap_or_else(|_| source.file.clone()),
                    digest: blake3::hash(source.text.as_bytes()),
                    id: source.module,
                    path: source.file,
                    package,
                    package_aliases: source.package_aliases,
                    imports,
                    text: source.text,
                }
            })
            .collect();
        Ok((program, Self { modules }))
    }

    /// Digest of every module source with `overrides` applied, independent of the checkout path.
    #[must_use]
    pub fn digest(&self, overrides: &BTreeMap<PathBuf, String>) -> ContentDigest {
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-lang:module-sources:v1\0");
        let mut framed = |bytes: &[u8]| {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        };
        for module in &self.modules {
            framed(module.id.as_bytes());
            let (name, version) = module
                .package
                .as_ref()
                .map_or(("", ""), |(name, version)| (name, version));
            framed(name.as_bytes());
            framed(version.as_bytes());
            let digest = module
                .overridden(overrides)
                .map_or(module.digest, |text| blake3::hash(text.as_bytes()));
            framed(digest.as_bytes());
        }
        ContentDigest::from_bytes(*h.finalize().as_bytes())
    }

    /// The complete override map that makes the loader read exactly the bytes [`Self::digest`]
    /// hashed, even when a file changes on disk after the snapshot.
    #[must_use]
    pub fn pinned(&self, overrides: &BTreeMap<PathBuf, String>) -> BTreeMap<PathBuf, String> {
        let mut out = overrides.clone();
        for module in &self.modules {
            let text = module.overridden(overrides).unwrap_or(&module.text);
            out.insert(module.path.clone(), text.clone());
        }
        out
    }

    /// Returns `true` when `overrides` add no import edge, so every module the overridden
    /// specification can load is part of this snapshot and covered by [`Self::digest`].
    #[must_use]
    pub fn covers(&self, overrides: &BTreeMap<PathBuf, String>) -> bool {
        self.modules.iter().all(|module| {
            let Some(Ok(program)) = module.overridden(overrides).map(|text| parse_program(text))
            else {
                return true;
            };
            program.items.iter().all(|item| {
                let (package, target) = match item {
                    TopItem::Import {
                        package, module, ..
                    } => (package, module),
                    TopItem::UseLawGroup(u) => (&u.package, &u.module),
                    _ => return true,
                };
                let pkg = match package.as_deref() {
                    None => None,
                    Some(p) => match module.package_aliases.get(p) {
                        Some(canon) => Some(canon.as_str()),
                        None => return false,
                    },
                };
                module.imports.contains(&resolve::qualified_module_id(
                    &module.id,
                    pkg,
                    target,
                ))
            })
        })
    }
}

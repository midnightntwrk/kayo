//! Modules that the targets of a staged package provide, by the rules of the pinned Lake.
//!
//! Lake takes an import from the first package with a library that matches it, and there from the
//! last such library. For a target `+module`, the executables of a package come before its
//! libraries. No rule looks at a source file, so only the configuration that Lake loads decides
//! which file it builds.

use super::{inputs, module_in_root};
use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};
use toml::{Table, Value};

enum Glob {
    One(String),
    Submodules(String),
    AndSubmodules(String),
}

impl Glob {
    fn parse(text: &str) -> Result<Self, String> {
        if let Some(name) = text.strip_suffix(".+") {
            module_name(name).map(Self::Submodules)
        } else if let Some(name) = text.strip_suffix(".*") {
            module_name(name).map(Self::AndSubmodules)
        } else {
            module_name(text).map(Self::One)
        }
    }

    fn matches(&self, module: &str) -> bool {
        match self {
            Self::One(name) => name == module,
            Self::Submodules(name) => name != module && module_in_root(module, name),
            Self::AndSubmodules(name) => module_in_root(module, name),
        }
    }

    fn name(&self) -> &str {
        match self {
            Self::One(name) | Self::Submodules(name) | Self::AndSubmodules(name) => name,
        }
    }
}

/// A library or an executable of a staged package.
pub(super) struct Provider {
    pub(super) executable: bool,
    name: String,
    src_dir: PathBuf,
    /// The root module of an executable, or the roots of a library.
    roots: Vec<String>,
    globs: Vec<Glob>,
}

impl Provider {
    /// Whether Lake builds the module `module` as a part of this target.
    pub(super) fn provides(&self, module: &str) -> bool {
        let listed = |module: &str| self.globs.iter().any(|glob| glob.matches(module));
        listed(module)
            || self.roots.iter().any(|root| module_in_root(module, root) && listed(root))
    }

    /// First component of each root and glob.
    pub(super) fn top_levels(&self) -> impl Iterator<Item = &str> {
        let globs = self.globs.iter().map(Glob::name);
        let names = self.roots.iter().map(String::as_str).chain(globs);
        names.map(|name| name.split('.').next().unwrap_or(name))
    }

    /// File from which Lake builds the module `module` of this target.
    pub(super) fn source(&self, module: &str) -> PathBuf {
        self.src_dir.join(format!("{}.lean", module.replace('.', "/")))
    }

    /// Kind and name of the target, for a diagnostic.
    pub(super) fn label(&self) -> String {
        let kind = if self.executable { "executable" } else { "library" };
        format!("the {kind} `{}`", self.name)
    }

    /// Add the modules to `out` that this target provides and that have a source file.
    pub(super) fn sources(&self, out: &mut BTreeSet<String>) -> io::Result<()> {
        if self.src_dir.is_dir() {
            self.walk(&self.src_dir, "", out)?;
        }
        Ok(())
    }

    fn walk(&self, dir: &Path, prefix: &str, out: &mut BTreeSet<String>) -> io::Result<()> {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            let name = entry.file_name();
            let Some(name) = name.to_str() else { continue };
            if path.is_dir() {
                if !plain(name) {
                    continue;
                }
                if entry.file_type()?.is_symlink() {
                    return Err(Error::other(format!(
                        "unsupported linked Lean directory {}",
                        path.display()
                    )));
                }
                self.walk(&path, &format!("{prefix}{name}."), out)?;
            } else if let Some(stem) = name.strip_suffix(".lean") {
                let module = format!("{prefix}{stem}");
                if self.provides(&module) {
                    out.insert(module);
                }
            }
        }
        Ok(())
    }
}

/// The libraries and executables in the `lakefile.toml` of the staged package in `dir`.
///
/// # Errors
/// Fails for a root or a glob that is empty or is not a plain module name: Lake reads an empty
/// name as a prefix of every module.
pub(super) fn read(dir: &Path) -> io::Result<Vec<Provider>> {
    let file = dir.join("lakefile.toml");
    let reject = |reason: String| Error::other(format!("{}: {reason}", file.display()));
    let config: Table =
        toml::from_str(&fs::read_to_string(&file)?).map_err(|e| reject(e.to_string()))?;
    let base = dir.join(text(&config, "srcDir").map_err(reject)?.unwrap_or("."));
    let mut providers = Vec::new();
    for (kind, executable) in [("lean_lib", false), ("lean_exe", true)] {
        let targets = match config.get(kind) {
            None => &[][..],
            Some(Value::Array(targets)) => targets,
            Some(_) => return Err(reject(format!("`{kind}` is not a list"))),
        };
        for target in targets {
            let target =
                target.as_table().ok_or_else(|| reject(format!("malformed `{kind}`")))?;
            providers.push(provider(&base, target, executable).map_err(reject)?);
        }
    }
    Ok(providers)
}

fn provider(base: &Path, target: &Table, executable: bool) -> Result<Provider, String> {
    let name = text(target, "name")?.unwrap_or_default();
    let declared = if executable {
        text(target, "root")?.map(|root| vec![root])
    } else {
        names(target, "roots")?
    };
    let roots = match declared {
        Some(roots) => roots.into_iter().map(module_name).collect::<Result<Vec<_>, _>>()?,
        None => vec![target_name(name)?],
    };
    let globs = match names(target, "globs")? {
        Some(globs) if !executable => {
            globs.into_iter().map(Glob::parse).collect::<Result<Vec<_>, _>>()?
        }
        _ => roots.iter().cloned().map(Glob::One).collect(),
    };
    Ok(Provider {
        executable,
        name: name.to_owned(),
        src_dir: super::stage::normalized(&base.join(text(target, "srcDir")?.unwrap_or("."))),
        // Below the root of an executable, Lake builds no other module as a part of it.
        roots: if executable { Vec::new() } else { roots },
        globs,
    })
}

fn text<'t>(table: &'t Table, field: &str) -> Result<Option<&'t str>, String> {
    table
        .get(field)
        .map(|value| value.as_str().ok_or_else(|| format!("`{field}` is not a string")))
        .transpose()
}

/// The list of names `field`, which can also be a single name.
fn names<'t>(table: &'t Table, field: &str) -> Result<Option<Vec<&'t str>>, String> {
    let name = |value: &'t Value| {
        value.as_str().ok_or_else(|| format!("`{field}` is not a list of names"))
    };
    match table.get(field) {
        None => Ok(None),
        Some(Value::Array(items)) => items.iter().map(name).collect::<Result<_, _>>().map(Some),
        Some(value) => Ok(Some(vec![name(value)?])),
    }
}

fn plain(part: &str) -> bool {
    !part.is_empty() && part.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
}

/// The module name `text` without `«»`.
fn module_name(text: &str) -> Result<String, String> {
    let parts: Vec<&str> = text
        .split('.')
        .map(|part| {
            part.strip_prefix('«').and_then(|part| part.strip_suffix('»')).unwrap_or(part)
        })
        .collect();
    if parts.iter().all(|part| plain(part)) {
        Ok(parts.join("."))
    } else {
        Err(format!("unsupported module name `{text}` in `roots`, `globs` or `root`"))
    }
}

/// The root module of a target that declares none. Lake reads a name such as `my-lib`, which is
/// not a module name, as one component.
fn target_name(name: &str) -> Result<String, String> {
    let bare = inputs::bare_name(name);
    if !bare.is_empty() && bare.split('-').all(|part| part.is_empty() || plain(part)) {
        return Ok(bare.to_owned());
    }
    module_name(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn library(config: &str) -> Result<Provider, String> {
        provider(Path::new("/p"), &toml::from_str(config).expect("valid TOML"), false)
    }

    #[test]
    fn a_library_provides_what_lake_matches() {
        for (config, provided, others) in [
            ("name = 'A'", &["A", "A.B"][..], &["AB", "B"][..]),
            ("name = 'A'\nglobs = ['A.+']", &["A.B", "A.B.C"], &["A"]),
            ("name = 'A'\nglobs = 'A.*'", &["A", "A.B"], &["B"]),
            ("name = 'A'\nglobs = ['«B».C']", &["B.C"], &["A", "B", "B.C.D"]),
            ("name = 'A'\nroots = ['B']", &["B", "B.C"], &["A"]),
            ("name = 'A'\nroots = ['B']\nglobs = ['B', 'C']", &["B", "B.D", "C"], &["C.D"]),
            ("name = 'my-lib'", &["my-lib"], &["my"]),
        ] {
            let library = library(config).expect("supported library");
            for module in provided {
                assert!(library.provides(module), "{config}: {module}");
            }
            for module in others {
                assert!(!library.provides(module), "{config}: {module}");
            }
        }
    }

    #[test]
    fn an_unreadable_module_name_is_refused() {
        for config in [
            "name = ''",
            "name = 'A'\nroots = ['']",
            "name = 'A'\nglobs = ['']",
            "name = 'A'\nglobs = ['.*']",
            "name = 'A'\nglobs = ['A.*x']",
            "name = 'A'\nroots = ['A..B']",
            "name = 'A'\nroots = [1]",
            "name = 'A'\nglobs = [{ one = 'B' }]",
        ] {
            assert!(library(config).is_err(), "{config}");
        }
    }
}

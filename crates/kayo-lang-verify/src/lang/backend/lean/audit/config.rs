//! Declarative Lake configurations for the staged packages.
//!
//! A `lakefile.lean` is Lean code: it can replace the facets that report where Lake reads a
//! module, or add a target that writes one. A stage therefore contains no configuration of an
//! audited package. It has a `lakefile.toml` that states only the libraries, their source
//! directories and options, and the packages that the audit resolved.

use super::inputs;
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};
use toml::{Table, Value};

/// Settings of a package, a library or an executable that change what Lean elaborates.
const KEPT: [&str; 3] = ["name", "leanOptions", "allowImportAll"];
/// Arguments of `lean`, of which a stage accepts only options.
const LEAN_ARGS: [&str; 2] = ["moreLeanArgs", "weakLeanArgs"];
/// Settings that load native code into Lean or run a target before it.
const REFUSED: [&str; 3] = ["extraDepTargets", "dynlibs", "plugins"];

/// Where a stage has the directories that a configuration names.
pub(super) struct Placement<'p> {
    /// Copy of a source directory, by its original path.
    pub source: &'p dyn Fn(&Path) -> PathBuf,
    /// Directory of a required package, by its name.
    pub package: &'p dyn Fn(&str) -> Option<PathBuf>,
}

/// Text of the `lakefile.toml` that stands for the configuration of the package in `dir` in a
/// stage. Lake receives `options` when it translates a `lakefile.lean`.
///
/// # Errors
/// Fails for a configuration that declares facets, loads native code or runs other targets, for a
/// source directory inside a nested package, and for a requirement that is not resolved.
pub(super) fn declarative(
    dir: &Path,
    options: &[String],
    placement: &Placement<'_>,
) -> io::Result<String> {
    let lean = dir.join("lakefile.lean");
    let (file, text) = if fs::symlink_metadata(&lean).is_ok() {
        let source = fs::read(&lean)?;
        let text = inputs::translate_config(dir, &source, options)?;
        (lean, text)
    } else {
        let toml = dir.join("lakefile.toml");
        let text = fs::read_to_string(&toml)
            .map_err(|e| Error::new(e.kind(), format!("{}: {e}", toml.display())))?;
        (toml, text)
    };
    let reject = |reason: String| Error::other(format!("{}: {reason}", file.display()));
    let config: Table = toml::from_str(&text).map_err(|e| reject(e.to_string()))?;

    let mut out = settings(&config).map_err(reject)?;
    let base = dir.join(source_dir(&config).map_err(reject)?);
    let files: Vec<&str> = ["input_file", "input_dir"]
        .iter()
        .flat_map(|kind| tables(&config, kind))
        .filter_map(|input| input.get("name")?.as_str())
        .map(inputs::bare_name)
        .collect();
    for kind in ["lean_lib", "lean_exe"] {
        let mut targets = Vec::new();
        for target in tables(&config, kind) {
            for need in strings(target, "needs").map_err(reject)? {
                let name = need.rsplit('/').next().unwrap_or(need);
                if !files.contains(&inputs::bare_name(name.trim_start_matches('@'))) {
                    return Err(reject(format!("a library needs the target `{need}`")));
                }
            }
            let mut kept = settings(target).map_err(reject)?;
            for field in ["roots", "globs", "root"] {
                if let Some(value) = target.get(field) {
                    kept.insert(field.to_owned(), value.clone());
                }
            }
            let source = base.join(source_dir(target).map_err(reject)?);
            let source = source_root(dir, &source).map_err(reject)?;
            let staged = (placement.source)(&source);
            kept.insert("srcDir".to_owned(), path_value(&staged)?);
            targets.push(Value::Table(kept));
        }
        if !targets.is_empty() {
            out.insert(kind.to_owned(), Value::Array(targets));
        }
    }
    let mut requirements = Vec::new();
    for requirement in tables(&config, "require") {
        let name = requirement.get("name").and_then(Value::as_str).unwrap_or_default();
        let package = (placement.package)(inputs::bare_name(name))
            .ok_or_else(|| reject(format!("the required package `{name}` is not resolved")))?;
        let mut kept = Table::new();
        kept.insert("name".to_owned(), name.into());
        kept.insert("path".to_owned(), path_value(&package)?);
        requirements.push(Value::Table(kept));
    }
    if !requirements.is_empty() {
        out.insert("require".to_owned(), Value::Array(requirements));
    }
    toml::to_string(&out).map_err(Error::other)
}

fn settings(config: &Table) -> Result<Table, String> {
    for field in REFUSED {
        let set = match config.get(field) {
            None => false,
            Some(Value::Array(items)) => !items.is_empty(),
            Some(_) => true,
        };
        if set {
            return Err(format!("`{field}` is not supported in an audited package"));
        }
    }
    let mut out = Table::new();
    for field in LEAN_ARGS {
        let args = strings(config, field)?;
        if let Some(arg) = args.iter().find(|arg| !arg.starts_with("-D")) {
            return Err(format!("`{field}` passes `{arg}` to Lean, which is not an option"));
        }
        if !args.is_empty() {
            out.insert(field.to_owned(), config[field].clone());
        }
    }
    for field in KEPT {
        if let Some(value) = config.get(field) {
            out.insert(field.to_owned(), value.clone());
        }
    }
    Ok(out)
}

fn tables<'c>(config: &'c Table, field: &str) -> impl Iterator<Item = &'c Table> {
    let items = config.get(field).and_then(Value::as_array);
    items.into_iter().flatten().filter_map(Value::as_table)
}

fn strings<'c>(config: &'c Table, field: &str) -> Result<Vec<&'c str>, String> {
    let malformed = || format!("`{field}` is not a list of strings");
    config.get(field).map_or(Ok(Vec::new()), |value| {
        let items = value.as_array().ok_or_else(malformed)?;
        items.iter().map(|item| item.as_str().ok_or_else(malformed)).collect()
    })
}

fn source_dir(config: &Table) -> Result<&str, String> {
    config.get("srcDir").map_or(Ok("."), |value| {
        value.as_str().ok_or_else(|| "`srcDir` is not a string".to_owned())
    })
}

fn path_value(path: &Path) -> io::Result<Value> {
    path.to_str()
        .map(Value::from)
        .ok_or_else(|| Error::other(format!("{} is not UTF-8", path.display())))
}

/// The source directory `source` of the package in `dir`.
///
/// The audit does not read a nested package as a part of the package that contains it, so a
/// library cannot have its sources there.
fn source_root(dir: &Path, source: &Path) -> Result<PathBuf, String> {
    let source = if source.exists() {
        source
            .canonicalize()
            .map_err(|e| format!("{}: {e}", source.display()))?
    } else {
        super::stage::normalized(source)
    };
    let nested = source
        .ancestors()
        .take_while(|parent| *parent != dir && parent.starts_with(dir))
        .find(|parent| {
            ["lakefile.lean", "lakefile.toml"]
                .iter()
                .any(|name| fs::symlink_metadata(parent.join(name)).is_ok())
        });
    nested.map_or_else(
        || Ok(source.clone()),
        |nested| {
            Err(format!(
                "the source directory {} is in the nested package {}",
                source.display(),
                nested.display()
            ))
        },
    )
}

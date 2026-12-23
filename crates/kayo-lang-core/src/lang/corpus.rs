//! Glob discovery of the files that a `hillclimb.toml` `[[corpus]]` owns.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

use globset::{Glob, GlobBuilder, GlobMatcher, GlobSet, GlobSetBuilder};
use serde::Deserialize;

/// The keys of a `[[corpus]]` entry that decide which files it owns.
///
/// Other keys are ignored, so that a reader below the manifest engine can parse them leniently.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(default)]
pub struct CorpusSource {
    /// Manifest-relative glob; `*` does not cross `/`.
    pub glob: Option<String>,
    /// Further manifest-relative globs.
    pub globs: Vec<String>,
    /// Globs of files and directories that the corpus does not own.
    pub exclude: Vec<String>,
    /// Manifest-relative expectations index, which is never a case.
    pub expectations: Option<PathBuf>,
    /// Extension of the expected-outcome sidecars, which are never cases.
    pub expect_ext: Option<String>,
}

struct CorpusGlob {
    matcher: GlobMatcher,
    /// Literal directory prefix; case IDs are relative to it.
    root: String,
}

impl CorpusGlob {
    fn new(pattern: &str) -> Result<Self, String> {
        let glob = compile_glob(pattern)?;
        let mut parts: Vec<&str> = glob.glob().split('/').collect();
        parts.pop();
        let root = parts
            .iter()
            .take_while(|part| !part.contains(['*', '?', '[', ']', '{', '}', '\\']))
            .copied()
            .collect::<Vec<_>>()
            .join("/");
        Ok(Self {
            matcher: glob.compile_matcher(),
            root,
        })
    }

    fn case_id(&self, path: &str) -> String {
        let local = path
            .strip_prefix(&self.root)
            .map_or(path, |rest| rest.trim_start_matches('/'));
        slash_path(&Path::new(local).with_extension(""))
    }
}

impl CorpusSource {
    fn compiled(&self) -> Result<Vec<CorpusGlob>, String> {
        self.glob
            .iter()
            .chain(&self.globs)
            .map(|pattern| CorpusGlob::new(pattern))
            .collect()
    }

    /// Manifest-relative path of the expected-outcome sidecar of the case file `path`.
    #[must_use]
    pub fn sidecar(&self, path: &str) -> Option<PathBuf> {
        let ext = self.expect_ext.as_deref()?.trim_start_matches('.');
        Some(Path::new(path).with_extension(ext))
    }

    /// The literal directory prefix of every glob; the manifest directory is the empty string.
    ///
    /// # Errors
    /// Fails on an invalid glob.
    pub fn roots(&self) -> Result<BTreeSet<String>, String> {
        Ok(self.compiled()?.into_iter().map(|glob| glob.root).collect())
    }

    /// `(manifest-relative path, case ID)` of every owned file below `base`.
    ///
    /// # Errors
    /// Fails on an invalid glob or `expect_ext`, an unreadable directory, a symlinked directory
    /// that is not excluded, or a corpus that owns no file.
    pub fn discover(&self, base: &Path) -> Result<BTreeMap<String, String>, String> {
        let globs = self.compiled()?;
        if globs.is_empty() {
            return Err("requires a `glob` or `globs`".to_owned());
        }
        if self
            .expect_ext
            .as_deref()
            .is_some_and(|ext| ext.trim_start_matches('.').is_empty() || ext.contains('/'))
        {
            return Err("`expect_ext` must be a file extension".to_owned());
        }
        let exclude = compile_globs(&self.exclude)?;
        let index = self.expectations.as_deref().map(slash_path);
        let mut listed = BTreeSet::new();
        let roots: BTreeSet<&String> = globs.iter().map(|g| &g.root).collect();
        for root in roots {
            walk_files(base, root, &exclude, &mut listed)?;
        }
        let mut found = BTreeMap::new();
        for path in listed {
            let Some(glob) = globs.iter().find(|g| g.matcher.is_match(&path)) else {
                continue;
            };
            let is_sidecar = self
                .sidecar(&path)
                .is_some_and(|sidecar| sidecar == Path::new(&path));
            if is_sidecar || index.as_deref() == Some(&path) {
                continue;
            }
            let id = glob.case_id(&path);
            found.insert(path, id);
        }
        if found.is_empty() {
            return Err("discovers no file".to_owned());
        }
        Ok(found)
    }
}

/// `path` with `/` separators and without `.` components.
#[must_use]
pub fn slash_path(path: &Path) -> String {
    path.components()
        .filter(|c| !matches!(c, Component::CurDir))
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Compiles a glob that cannot name a path outside the manifest directory.
///
/// # Errors
/// Fails on an absolute or `..` path, or invalid glob syntax.
pub fn compile_glob(pattern: &str) -> Result<Glob, String> {
    let relative = pattern.strip_prefix("./").unwrap_or(pattern);
    let confined = !relative.is_empty()
        && Path::new(relative)
            .components()
            .all(|c| matches!(c, Component::Normal(_)));
    if !confined {
        return Err(format!(
            "glob `{pattern}` must be a manifest-relative path without `..`"
        ));
    }
    GlobBuilder::new(relative)
        .literal_separator(true)
        .build()
        .map_err(|e| format!("invalid glob `{pattern}`: {e}"))
}

/// Compiles `patterns` with [`compile_glob`] into one set.
///
/// # Errors
/// Fails when a pattern is invalid.
pub fn compile_globs<'a>(
    patterns: impl IntoIterator<Item = &'a String>,
) -> Result<GlobSet, String> {
    let mut set = GlobSetBuilder::new();
    for pattern in patterns {
        set.add(compile_glob(pattern)?);
    }
    set.build().map_err(|e| e.to_string())
}

/// Lists the files below `root` as manifest-relative paths.
///
/// Case discovery must not depend on link structure, so a symlinked directory is an error unless
/// it is excluded.
fn walk_files(
    base: &Path,
    root: &str,
    exclude: &GlobSet,
    out: &mut BTreeSet<String>,
) -> Result<(), String> {
    let dir = base.join(root);
    let io = |e: std::io::Error| format!("listing {}: {e}", dir.display());
    for item in std::fs::read_dir(&dir).map_err(io)? {
        let item = item.map_err(io)?;
        let name = item.file_name();
        let name = name
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 file name {} in {}", name.display(), dir.display()))?;
        let rel = if root.is_empty() {
            name.to_owned()
        } else {
            format!("{root}/{name}")
        };
        if exclude.is_match(&rel) {
            continue;
        }
        let kind = item.file_type().map_err(io)?;
        if kind.is_dir() {
            walk_files(base, &rel, exclude, out)?;
        } else if kind.is_symlink() && base.join(&rel).is_dir() {
            return Err(format!(
                "corpus path `{rel}` is a symlinked directory; list it in `exclude`"
            ));
        } else {
            out.insert(rel);
        }
    }
    Ok(())
}

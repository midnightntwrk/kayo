//! Source projection inputs and independent Rust oracles.
use super::{
    BTreeMap, Deserialize, DomainExpr, KayoFlowManifest, KayoFlowCaseEntry, KayoManifest, LangError, NormativeLimits,
    Path, PathBuf, PreparedVector, RefusalPhase, VectorProjection, check_and_elaborate,
    escape_kayo_str_lit, eval_kayo_dsl_oracle, fs, invoke_external_jsonl_oracle_with_timeout,
    load_program_with_overrides, parse_program, query_timeout,
};
use crate::lang::audit::review::{ensure_confined, resolve_confined_path};
use crate::lang::manifest::KayoWorkspace;
use std::collections::BTreeSet;

/// Input shape that a domain predicate selects.
#[derive(Debug, Clone, Copy, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Domain {
    /// One source file.
    Single,
    /// Module graph.
    Modules,
    /// Both input shapes.
    #[default]
    All,
}

/// An executable source projection.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct SourceProjection {
    /// Stable observation name.
    pub name: String,
    /// End result or check.
    #[serde(default)]
    pub kind: String,
    /// Specification entry point.
    pub eval: Option<String>,
    /// Host comparator.
    pub oracle: Option<String>,
    /// Optional grammar name in `[spec]` for generic user-DSL `kind = "fmt"` projections (`FMT-1`/`FMT-2`).
    #[serde(default)]
    pub grammar: Option<String>,
    /// Cases this projection observes (default: every case, or `[fmt].domain` for `kind = "fmt"`).
    #[serde(default)]
    pub domain: Option<DomainExpr>,
    /// Names of the `[[subject]]` entries bound to this projection (default: every unbound one).
    #[serde(default)]
    pub subjects: Vec<String>,
    /// Explicit backends for this observation.
    #[serde(default)]
    pub legs: Vec<String>,
    /// Projected result fields.
    #[serde(default)]
    pub compare: Vec<String>,
}

pub(super) fn error(detail: String) -> LangError {
    LangError::Backend {
        backend: "flow",
        detail,
    }
}

impl KayoFlowManifest {
    pub(crate) fn projection_for(&self, v: &PreparedVector) -> Option<&SourceProjection> {
        if let VectorProjection::Named(i) = v.projection {
            self.projection.get(i)
        } else {
            None
        }
    }

    /// Resolves the primary `driver = "source"` single-file evaluation function name consistently
    /// across corpus preparation and grammar/fuzz parity checks (preferring `kind == "end"` over
    /// `kind == "check"`, skipping host-tool `kind == "fmt"` and module-graph
    /// projections, and falling back to `[spec].eval`).
    #[must_use]
    pub fn primary_source_eval(&self) -> &str {
        let single_file = |index: usize, p: &SourceProjection| {
            let mut observed = self
                .cases
                .iter()
                .filter(|entry| entry.scope.projection(index))
                .peekable();
            p.domain.as_ref().is_none_or(|domain| {
                !self.selects_modules_only(domain)
                    && (observed.peek().is_none() || observed.any(|entry| !entry.modules()))
            })
        };
        let find = |kind: fn(&str) -> bool| {
            self.projection
                .iter()
                .enumerate()
                .find(|(i, p)| kind(&p.kind) && single_file(*i, p))
                .map(|(_, p)| p)
        };
        find(|kind| kind == "end")
            .or_else(|| find(|kind| kind != "fmt"))
            .and_then(|p| p.eval.as_deref())
            .or(self.spec.eval.as_deref())
            .unwrap_or("eval_source")
    }
}

pub(crate) struct ReviewInput {
    pub root: PathBuf,
    pub text: String,
    pub members: BTreeMap<PathBuf, String>,
}

/// Module directory and package identifier of every transitive dependency of `root`.
///
/// # Errors
/// Fails when the dependency graph does not resolve, or when a dependency key is not the
/// identifier of its package: a module graph names a module by its package, never by an alias.
fn dependency_dirs(root: KayoManifest) -> Result<BTreeMap<PathBuf, String>, LangError> {
    let workspace =
        KayoWorkspace::load(root).map_err(|e| e.into_lang_error(crate::lang::Span::default()))?;
    let mut dirs = BTreeMap::new();
    for (id, package) in &workspace.packages {
        if let Some((alias, target)) = package.dependencies.iter().find(|(a, p)| a != p) {
            return Err(error(format!(
                "package `{id}` renames its dependency `{target}` to `{alias}`"
            )));
        }
        if *id != workspace.root {
            dirs.insert(package.manifest.module_dir(), id.clone());
        }
    }
    Ok(dirs)
}

impl KayoFlowCaseEntry {
    /// Names of the module graph's files: `dep::m` for module `m` of the dependency `dep`, else
    /// the file stem.
    fn module_names(
        &self,
        base: &Path,
        files: &BTreeMap<PathBuf, String>,
    ) -> Result<Vec<String>, LangError> {
        let packages = match &self.project {
            Some(p) => dependency_dirs(KayoManifest::load(&resolve_confined_path(base, p)?)?)?,
            None => BTreeMap::new(),
        };
        Ok(files
            .keys()
            .map(|file| {
                let stem = file.file_stem().unwrap_or_default().to_string_lossy();
                match file.parent().and_then(|dir| packages.get(dir)) {
                    Some(package) => format!("{package}::{stem}"),
                    None => stem.into_owned(),
                }
            })
            .collect())
    }

    /// Whether the input is a module graph.
    #[must_use]
    pub fn modules(&self) -> bool {
        self.project.is_some() || !self.files.is_empty()
    }

    pub(super) fn paths(&self, base: &Path) -> Result<(PathBuf, Vec<PathBuf>), LangError> {
        if usize::from(!self.file.as_os_str().is_empty())
            + usize::from(self.project.is_some())
            + usize::from(!self.files.is_empty())
            != 1
        {
            return Err(error(format!(
                "{} requires exactly one of file, files or project",
                self.id
            )));
        }
        if let Some(project) = &self.project {
            let pkg = KayoManifest::load(&resolve_confined_path(base, project)?)?;
            let entry = pkg.entry_path();
            let mut dirs = vec![pkg.root_dir.clone()];
            dirs.extend(dependency_dirs(pkg)?.into_keys());
            let mut paths = Vec::new();
            for dir in dirs {
                for item in fs::read_dir(&dir).map_err(|e| error(e.to_string()))? {
                    let path = item.map_err(|e| error(e.to_string()))?.path();
                    if path.extension().is_some_and(|e| e == "kayo") {
                        ensure_confined(base, &path)?;
                        paths.push(path);
                    }
                }
            }
            paths.sort();
            return Ok((entry, paths));
        }
        if self.files.is_empty() {
            let p = resolve_confined_path(base, &self.file)?;
            return Ok((p.clone(), vec![p]));
        }
        let paths = self
            .files
            .iter()
            .map(|f| resolve_confined_path(base, f))
            .collect::<Result<Vec<_>, _>>()?;
        let entry = self.entry.as_deref().unwrap_or(Path::new("main.kayo"));
        let root = paths
            .iter()
            .find(|p| p.ends_with(entry))
            .or_else(|| self.entry.is_none().then(|| &paths[0]))
            .ok_or_else(|| error(format!("{} missing entry {}", self.id, entry.display())))?;
        Ok((root.clone(), paths))
    }

    fn sources(&self, base: &Path) -> Result<(PathBuf, BTreeMap<PathBuf, String>), LangError> {
        let (root, paths) = self.paths(base)?;
        let mut sources = BTreeMap::new();
        for path in paths {
            let src = fs::read_to_string(&path).map_err(|e| LangError::Io {
                context: path.display().to_string(),
                detail: e.to_string(),
            })?;
            if sources.insert(path, src).is_some() {
                return Err(error(format!("{} duplicate source", self.id)));
            }
        }
        if !sources.contains_key(&root) {
            return Err(error(format!("{} missing entry", self.id)));
        }
        Ok((root, sources))
    }

    /// Return the exact text used for review and ledger hashing.
    ///
    /// # Errors
    /// Fails if an input file cannot be loaded.
    pub fn review_source(&self, base: &Path) -> Result<(PathBuf, String), LangError> {
        let input = self.review_input(base)?;
        Ok((input.root, input.text))
    }

    pub(crate) fn review_input(&self, base: &Path) -> Result<ReviewInput, LangError> {
        let (root, mut members) = self.sources(base)?;
        let text = if self.modules() {
            crate::lang::audit::review::multi_file_text(base, &root, &members)
        } else {
            members.remove(&root).expect("validated source entry")
        };
        Ok(ReviewInput {
            root,
            text,
            members,
        })
    }
}

impl super::LoadedFlowSpec {
    /// Review path and exact hashed text for one `[[case]]` or discovered entry.
    ///
    /// `driver = "source"` entries use [`KayoFlowCaseEntry::review_source`].
    /// `driver = "kayo-tests"` entries name a specification `test` block, so the review text is
    /// that block's source.
    /// Other drivers name a vector file confined to the manifest directory.
    ///
    /// # Errors
    /// Fails closed when the input cannot be resolved, is not confined, or cannot be read.
    pub fn entry_review_source(
        &self,
        manifest: &KayoFlowManifest,
        entry: &KayoFlowCaseEntry,
    ) -> Result<(PathBuf, String), LangError> {
        match manifest.spec.driver.as_str() {
            "source" => entry.review_source(&self.flow_dir),
            "kayo-tests" => self.kayo_test_review_source(&entry.file.to_string_lossy()),
            _ => {
                let path = resolve_confined_path(&self.flow_dir, &entry.file)?;
                let text = fs::read_to_string(&path).map_err(|e| LangError::Io {
                    context: path.display().to_string(),
                    detail: e.to_string(),
                })?;
                Ok((path, text))
            }
        }
    }

    /// Review text for a `driver = "kayo-tests"` corpus entry: the source of its named `test`
    /// block in the specification.
    ///
    /// # Errors
    /// Fails when no specification source file declares `test_name`.
    pub fn kayo_test_review_source(&self, test_name: &str) -> Result<(PathBuf, String), LangError> {
        let entry = &self.entry_path;
        let path = if entry.is_dir() || entry.ends_with("kayo.toml") {
            KayoManifest::load(entry).map_or_else(|_| entry.join("main.kayo"), |m| m.entry_path())
        } else {
            entry.clone()
        };
        crate::lang::audit::review::kayo_test_case_source(&path, test_name)
    }
}

/// List every source corpus path, including project members, files discovered by `[[corpus]]`
/// globs, and declared negative `[hillclimb] compiler_cases` fixtures, without running the driver.
///
/// # Errors
/// Returns manifest and project resolution errors.
pub fn source_corpus_files(input: &Path) -> Result<BTreeSet<PathBuf>, LangError> {
    let path = super::resolve_hillclimb_manifest(input);
    let base = path.parent().unwrap_or(Path::new("."));
    let manifest = KayoFlowManifest::load(&path)?;
    let mut paths = BTreeSet::new();
    for cc in &manifest.meta.audit.compiler_cases {
        paths.insert(base.join(cc.file()));
    }
    let source_driver = manifest.spec.driver == "source";
    for entry in manifest.cases {
        if source_driver || entry.corpus.is_some() {
            paths.extend(entry.paths(base)?.1);
        }
    }
    Ok(paths)
}

fn checked<T>(result: Result<T, LangError>) -> (Option<String>, Option<RefusalPhase>) {
    match result {
        Ok(_) => (Some("ok:ok".into()), None),
        Err(e) => (
            Some(format!(
                "refused:{}",
                e.refusal_code().unwrap_or("parse-error")
            )),
            Some(RefusalPhase::Static),
        ),
    }
}

pub(super) fn prepare(
    manifest: &KayoFlowManifest,
    entry: &KayoFlowCaseEntry,
    base: &Path,
    cmd: Option<&[String]>,
) -> Result<Vec<PreparedVector>, LangError> {
    let (root, sources) = entry.sources(base)?;
    let src = &sources[&root];
    let arg = if entry.modules() {
        let mut modules = Vec::new();
        for (name, text) in entry.module_names(base, &sources)?.iter().zip(sources.values()) {
            modules.push(format!(
                "({}, {})",
                escape_kayo_str_lit(name),
                escape_kayo_str_lit(text)
            ));
        }
        format!("[{}]", modules.join(","))
    } else {
        escape_kayo_str_lit(src)
    };
    let mut out = Vec::new();
    for (i, p) in manifest.projection.iter().enumerate() {
        if !entry.scope.projection(i) {
            continue;
        }
        if p.kind == "fmt" {
            // Host-tool formatting projection evaluated natively over every single-file corpus
            // entry during `kayo hillclimb` audit (no duplicate `.kayo` formatter required in [spec]).
            continue;
        }
        if !matches!(p.kind.as_str(), "" | "end" | "check" | "canonical")
            || p.compare.iter().any(|c| c != "result")
        {
            return Err(error(format!("unsupported source projection {}", p.name)));
        }
        let primary = out.is_empty();
        let id = if primary {
            entry.id.clone()
        } else {
            format!("{}::{}", entry.id, p.name)
        };
        let pin = entry.expect.clone().filter(|_| primary);
        let function = p
            .eval
            .as_deref()
            .or(manifest.spec.eval.as_deref())
            .unwrap_or("eval_source");
        let subject = manifest.oracle_for(entry, Some(p)).map_err(error)?;
        let oracle = p
            .oracle
            .as_deref()
            .or(subject.map(|s| s.kind.as_str()))
            .unwrap_or("none");
        let (oracle_outcome, oracle_phase) = if let Some(argv) =
            cmd.or_else(|| subject.filter(|_| oracle == "command").map(|s| s.cmd.as_slice()))
        {
            (
                Some(invoke_external_jsonl_oracle_with_timeout(
                    argv,
                    &id,
                    &root,
                    src,
                    query_timeout(subject),
                )?),
                None,
            )
        } else {
            match oracle {
                "kayo-dsl" | "kayo-dsl-eval" if !entry.modules() => {
                    let (v, phase) = eval_kayo_dsl_oracle(src);
                    (Some(v), phase)
                }
                "kayo-dsl-check" if !entry.modules() => {
                    checked(parse_program(src).and_then(|prog| check_and_elaborate(&prog)))
                }
                "kayo-dsl-modules" if entry.modules() => checked(
                    load_program_with_overrides(&root, &sources)
                        .and_then(|prog| check_and_elaborate(&prog)),
                ),
                "" | "none" | "expected" => (pin.clone(), None),
                _ => return Err(error(format!("{} invalid oracle {oracle}", entry.id))),
            }
        };
        out.push(PreparedVector {
            id,
            kayo_test_src: format!("test __vec {{ {function}({arg}) }}"),
            test_name: "__vec".into(),
            oracle_outcome,
            oracle_phase,
            pinned_expect: pin,
            projection: VectorProjection::Named(i),
            limits: NormativeLimits::DEFAULT,
        });
    }
    if out.is_empty() {
        return Err(error(format!("no projection for {}", entry.id)));
    }
    Ok(out)
}

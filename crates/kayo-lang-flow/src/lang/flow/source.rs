//! Source projection inputs and independent Rust oracles.
use super::{
    BTreeMap, Deserialize, DomainExpr, KayoFlowManifest, KayoFlowCaseEntry, KayoManifest, LangError, NormativeLimits,
    Path, PathBuf, PreparedVector, RefusalPhase, VectorProjection, check_and_elaborate,
    escape_kayo_str_lit, eval_kayo_dsl_oracle, fs, invoke_external_jsonl_oracle_with_timeout,
    load_program_with_overrides, parse_program, query_timeout,
};
use crate::lang::audit::review::{ensure_confined, resolve_confined_path};
use crate::lang::ast::ConstNatExpr;
use crate::lang::core_ir::{
    CoreGenericArg, CoreProgram, CoreTy, Expr, FloatWidth, IntWidth, LawBody, LawDecl, MachineRef,
    for_each_child,
};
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

fn nat_text(n: &ConstNatExpr) -> String {
    let terms = n.terms();
    if n.constant() == 0
        && let Some((name, 1)) = terms.first_key_value()
        && terms.len() == 1
    {
        return name.clone();
    }
    terms.iter().fold(n.constant().to_string(), |acc, (name, k)| format!("{acc}+{k}*{name}"))
}

fn applied(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        name.to_owned()
    } else {
        format!("{name}<{}>", args.join(","))
    }
}

fn arg_text(arg: &CoreGenericArg) -> String {
    match arg {
        CoreGenericArg::Type(t) => ty_text(t),
        CoreGenericArg::Nat(n) => nat_text(n),
    }
}

fn machine_text(m: &MachineRef) -> String {
    applied(&m.name, &m.args.iter().map(arg_text).collect::<Vec<_>>())
}

fn ty_text(ty: &CoreTy) -> String {
    let generic = |name: &str, args: &[&CoreTy]| {
        applied(name, &args.iter().map(|t| ty_text(t)).collect::<Vec<_>>())
    };
    match ty {
        CoreTy::Unit => "Unit".into(),
        CoreTy::Bool => "Bool".into(),
        CoreTy::Str => "Str".into(),
        CoreTy::Bytes => "Bytes".into(),
        CoreTy::Int(w) => match w {
            IntWidth::U8 => "U8",
            IntWidth::U16 => "U16",
            IntWidth::U32 => "U32",
            IntWidth::U64 => "U64",
            IntWidth::I64 => "I64",
            IntWidth::U256 => "U256",
            IntWidth::Int => "Int",
        }
        .into(),
        CoreTy::Float(FloatWidth::F32) => "F32".into(),
        CoreTy::Float(FloatWidth::F64) => "F64".into(),
        CoreTy::Pair(a, b) => format!("({},{})", ty_text(a), ty_text(b)),
        CoreTy::List(t) => generic("List", &[t]),
        CoreTy::Option(t) => generic("Option", &[t]),
        CoreTy::Result(t, e) => generic("Result", &[t, e]),
        CoreTy::Map(k, v) => generic("Map", &[k, v]),
        CoreTy::Set(t) => generic("Set", &[t]),
        CoreTy::Struct(n, ts) | CoreTy::Enum(n, ts) => generic(n, &ts.iter().collect::<Vec<_>>()),
        CoreTy::MachineState(m) => machine_text(m),
        CoreTy::Trace(m) => format!("Trace<{}>", machine_text(m)),
        CoreTy::Step(m) => format!("Step<{}>", machine_text(m)),
        CoreTy::Tapes(m) => format!("Tapes<{}>", machine_text(m)),
        CoreTy::TypeParam(n) => n.clone(),
        CoreTy::Nat(n) => nat_text(n),
    }
}

/// Machine and generic arguments of the record `M__A__B__Inst`, to which Core lowers the initializer of a
/// sub-machine `M<A, B>`. An argument that is itself generic is not recovered.
fn submachine_args(record: &str) -> Option<(&str, String)> {
    let (machine, args) = record.strip_suffix("__Inst")?.split_once("__")?;
    Some((machine, args.replace("__", ",")))
}

/// Generic arguments of the calls in a program, in source order for each `decl#callee`.
#[derive(Default)]
struct ElabCalls(BTreeMap<String, Vec<String>>);

impl ElabCalls {
    fn push(&mut self, decl: &str, callee: &str, args: String) {
        self.0.entry(format!("{decl}#{callee}")).or_default().push(args);
    }

    fn visit(&mut self, decl: &str, e: &Expr) {
        if let Expr::Call { callee: name, generic_args, .. }
        | Expr::MachineInit { machine: name, generic_args, .. }
        | Expr::MachineRun { machine: name, generic_args, .. } = e
            && !generic_args.is_empty()
        {
            let args: Vec<_> = generic_args.iter().map(arg_text).collect();
            self.push(decl, name, args.join(","));
        } else if let Expr::StructLit { name, base: None, .. } = e
            && let Some((machine, args)) = submachine_args(name)
        {
            self.push(decl, machine, args);
        }
        for_each_child(e, &mut |child| self.visit(decl, child));
    }

    fn visit_law(&mut self, prefix: &str, law: &LawDecl) {
        let (LawBody::Expr(e)
        | LawBody::ForallVal { body: e, .. }
        | LawBody::Steps { body: e, .. }
        | LawBody::Runs { body: e, .. }) = &law.body;
        self.visit(&format!("{prefix}{}", law.name), e);
    }
}

/// One line `decl#callee#ordinal<args>` for each call of a generic `fn` or machine in `core`.
fn elab_calls(core: &CoreProgram) -> String {
    let mut calls = ElabCalls::default();
    for c in &core.consts {
        calls.visit(&c.name, &c.value);
    }
    for iface in core.hooks.iter().chain(&core.abis) {
        for law in &iface.laws {
            calls.visit_law(&format!("{}::", iface.name), law);
        }
    }
    for f in &core.fns {
        for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            calls.visit(&f.name, e);
        }
    }
    for g in &core.grammars {
        for r in g.all_rules() {
            r.for_each_expr(|e| calls.visit(&g.name, e));
        }
    }
    for m in &core.machines {
        for r in &m.rules {
            r.for_each_expr(|e| calls.visit(&format!("{}::{}", m.name, r.name), e));
        }
    }
    for law in &core.laws {
        calls.visit_law("", law);
    }
    for group in &core.law_groups {
        for law in &group.laws {
            calls.visit_law(&format!("{}::", group.name), law);
        }
    }
    for q in &core.queries {
        calls.visit(&q.name, &q.body);
    }
    for t in &core.tests {
        let decl = format!("test {}", t.name);
        for h in &t.hook_binds {
            for e in h.args.iter().chain([&h.result]) {
                calls.visit(&decl, e);
            }
        }
        calls.visit(&decl, &t.body);
    }
    let lines = calls.0.iter().flat_map(|(key, args)| {
        args.iter().enumerate().map(move |(i, args)| format!("{key}#{i}<{args}>\n"))
    });
    lines.collect()
}

/// Outcome of the Rust checker on `src`: the [`elab_calls`] of the program, or its refusal.
fn elab_calls_oracle(src: &str) -> (Option<String>, Option<RefusalPhase>) {
    match parse_program(src).and_then(|prog| check_and_elaborate(&prog)) {
        Ok(core) => (Some(format!("ok:{}", elab_calls(&core))), None),
        refused => checked(refused),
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
                "kayo-dsl-elab" if !entry.modules() => elab_calls_oracle(src),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::{EvalOutcome, eval_fn_with_coverage};
    use crate::lang::val::Val;

    fn text(v: &Val) -> &str {
        let Val::Str(s) = v else {
            panic!("expected text, found {v:?}");
        };
        s
    }

    fn elab_calls_of_spec(spec: &CoreProgram, src: &str) -> String {
        let args = vec![Val::str(src.to_owned())];
        let (out, _, _) = eval_fn_with_coverage(spec, "elab_calls_kayo_source", args, &BTreeMap::new());
        match out {
            EvalOutcome::Finished(Val::Ok(v)) => format!("ok:{}", text(&v)),
            EvalOutcome::Finished(Val::Err(v)) => format!("refused:{}", text(&v)),
            other @ (EvalOutcome::Finished(_) | EvalOutcome::Refused(_) | EvalOutcome::Incomplete { .. }) => {
                format!("{other:?}")
            }
        }
    }

    #[test]
    fn self_hosted_elaboration_infers_the_type_arguments_of_the_rust_checker() {
        #[derive(Deserialize)]
        struct Matrix {
            case: Vec<Row>,
        }
        #[derive(Deserialize)]
        struct Row {
            source: String,
        }
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang");
        let (_, spec) = crate::lang::load_and_elaborate_with_overrides(
            &dir.join("spec/main.kayo"),
            &BTreeMap::new(),
        )
        .expect("spec");
        let matrix = fs::read_to_string(dir.join("corpus/refusal-matrix.toml")).expect("matrix");
        let matrix: Matrix = toml::from_str(&matrix).expect("matrix rows");
        let mut sources: Vec<_> = (matrix.case.into_iter().enumerate())
            .map(|(i, row)| (format!("matrix row {i}"), row.source))
            .collect();
        for file in fs::read_dir(dir.join("corpus")).expect("corpus") {
            let path = file.expect("corpus entry").path();
            if path.extension().is_some_and(|e| e == "kayo") {
                sources.push((path.display().to_string(), fs::read_to_string(&path).expect("source")));
            }
        }
        let mut lines = 0;
        let mut differ = Vec::new();
        for (name, src) in &sources {
            let rust = elab_calls_oracle(src).0.expect("outcome");
            let hosted = elab_calls_of_spec(&spec, src);
            lines += rust.lines().filter(|l| l.contains('#')).count();
            if rust != hosted {
                differ.push(format!("{name}\n  rust: {rust}\n  spec: {hosted}"));
            }
        }
        assert!(differ.is_empty(), "{} of {}:\n{}", differ.len(), sources.len(), differ.join("\n"));
        assert!(lines > 100, "only {lines} generic calls");
    }
}

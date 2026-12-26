//! [`KFrontend`] implementation backed by the self-hosted `semantics/k-in-kayo/spec` specification.

use std::any::Any;
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use kayo_kore::{ContentDigest, Definition, KastTerm, digest_definition, parse_definition};
use kayo_lang_eval::lang::core_eval::{EvalOutcome, NormativeLimits, PreparedProgram, Val};
use kayo_lang_eval::lang::core_ir::CoreProgram;
use kayo_lang_eval::lang::ide_provider::{slice_pure_for_native, val_to_json};
use kayo_lang_eval::lang::load_and_elaborate_with_overrides;
use kayo_lang_eval::lang::project::load_project;
use kayo_lang_verify::lang::{NativeJsonOutcome, NativeJsonSession};
use kayo_process::{ResourceUse, find_repo_resource_for};
use kayo_telemetry::{StageTimer, TelemetrySink};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value as JsonValue;

use super::{
    FALLBACK_GRAMMAR_DIGEST_DOMAIN, KBubbleKind, KCompileRequest, KFrontend, KFrontendError,
    KPatchOutcome, KRuleBubble, KRulePatch, KSource, KSourceSet, KSyntaxParser, KWorkspace,
    SYNTAX_FALLBACK_UNAVAILABLE,
};

const SPEC_DIR_ENV: &str = "KAYO_K_IN_KAYO_DIR";
const SPEC_REL_PATH: &str = "semantics/k-in-kayo/spec";

const FN_EXTRACT_REQUIRES: &str = "extract_requires";
const FN_COMPILE_K_SOURCES: &str = "compile_k_sources";
const FN_SCAN_RULE_BUBBLES: &str = "scan_rule_bubbles_src";
const FN_SYNTAX_GRAMMAR_FINGERPRINT: &str = "syntax_grammar_fingerprint";
const FN_PARSE_SYNTAX_TO_KAST: &str = "parse_syntax_to_kast";

const PATCH_FALLBACK_REASON: &str =
    "k-in-kayo incremental rule patching falls back to fresh compilation";

const DEFAULT_FRONTEND_LIMITS: NormativeLimits = NormativeLimits {
    machine_steps: NormativeLimits::DEFAULT_MACHINE_STEPS,
    call_depth: 2_048,
    call_fuel: 100_000_000,
};

static DEFAULT_RUNTIME: OnceLock<Result<Arc<KayoRuntime>, String>> = OnceLock::new();

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExecutionMode {
    NativeWithFallback,
    Interpreted,
}

#[derive(Debug)]
struct KayoRuntime {
    spec_dir: PathBuf,
    core: Arc<CoreProgram>,
    native_session: OnceLock<Result<NativeJsonSession, String>>,
}

impl KayoRuntime {
    fn load(spec_dir: PathBuf) -> Result<Self, String> {
        let core = load_spec_core(&spec_dir)?;
        Ok(Self {
            spec_dir,
            core: Arc::new(core),
            native_session: OnceLock::new(),
        })
    }

    fn native_session(&self) -> Result<&NativeJsonSession, &str> {
        self.native_session
            .get_or_init(|| {
                let target = slice_pure_for_native(&self.core)?;
                NativeJsonSession::compile(target.as_ref())
            })
            .as_ref()
            .map_err(String::as_str)
    }

    fn invoke_json(
        &self,
        mode: ExecutionMode,
        fn_name: &str,
        args: &[Val],
        limits: NormativeLimits,
    ) -> Result<JsonValue, KFrontendError> {
        if mode == ExecutionMode::NativeWithFallback
            && let Ok(session) = self.native_session()
            && session.supports_fn(fn_name)
        {
            return invoke_native(session, fn_name, args, limits);
        }
        invoke_core_eval(&self.core, fn_name, args, limits)
    }
}

#[derive(Debug)]
enum SpecBackend {
    Default,
    Custom {
        spec_dir: PathBuf,
        runtime: OnceLock<Result<Arc<KayoRuntime>, String>>,
    },
}

impl SpecBackend {
    fn runtime(&self) -> Result<&Arc<KayoRuntime>, KFrontendError> {
        let res = match self {
            Self::Default => DEFAULT_RUNTIME.get_or_init(|| {
                let dir = find_repo_resource_for(
                    Some(SPEC_DIR_ENV),
                    SPEC_REL_PATH,
                    ResourceUse::ReadOnlyData,
                )
                .ok_or_else(|| {
                    format!(
                        "cannot locate `{SPEC_REL_PATH}` (set `{SPEC_DIR_ENV}` or `KAYO_REPO_ROOT`)"
                    )
                })?;
                KayoRuntime::load(dir).map(Arc::new)
            }),
            Self::Custom { spec_dir, runtime } => {
                runtime.get_or_init(|| KayoRuntime::load(spec_dir.clone()).map(Arc::new))
            }
        };
        res.as_ref()
            .map_err(|msg| KFrontendError::new("kayo-spec-load-failed", msg.clone()))
    }
}

/// [`KFrontend`] backed by the self-hosted `semantics/k-in-kayo/spec` compiler.
///
/// Executes entrypoints via a cached [`NativeJsonSession`] (falling back automatically to
/// `CoreEval` when native compilation is unavailable or a function is not natively supported),
/// or exclusively via `CoreEval` when constructed with [`Self::interpreted`].
#[derive(Clone, Debug)]
pub struct KayoKFrontend {
    backend: Arc<SpecBackend>,
    mode: ExecutionMode,
    limits: NormativeLimits,
}

impl Default for KayoKFrontend {
    fn default() -> Self {
        Self::new()
    }
}

impl KayoKFrontend {
    /// Creates a [`KayoKFrontend`] targeting the repository's `semantics/k-in-kayo/spec`
    /// directory with native execution and automatic `CoreEval` fallback.
    #[must_use]
    pub fn new() -> Self {
        Self {
            backend: Arc::new(SpecBackend::Default),
            mode: ExecutionMode::NativeWithFallback,
            limits: DEFAULT_FRONTEND_LIMITS,
        }
    }

    /// Creates a [`KayoKFrontend`] loading its specification from `dir` with native execution and
    /// automatic `CoreEval` fallback.
    #[must_use]
    pub fn from_spec_dir(dir: impl Into<PathBuf>) -> Self {
        Self {
            backend: Arc::new(SpecBackend::Custom {
                spec_dir: dir.into(),
                runtime: OnceLock::new(),
            }),
            mode: ExecutionMode::NativeWithFallback,
            limits: DEFAULT_FRONTEND_LIMITS,
        }
    }

    /// Creates a [`KayoKFrontend`] targeting `semantics/k-in-kayo/spec` in `CoreEval`-only mode,
    /// avoiding native `rustc` compilation.
    #[must_use]
    pub fn interpreted() -> Self {
        Self {
            backend: Arc::new(SpecBackend::Default),
            mode: ExecutionMode::Interpreted,
            limits: DEFAULT_FRONTEND_LIMITS,
        }
    }

    /// Creates a [`KayoKFrontend`] loading its specification from `dir` in `CoreEval`-only mode.
    #[must_use]
    pub fn interpreted_from_spec_dir(dir: impl Into<PathBuf>) -> Self {
        Self {
            backend: Arc::new(SpecBackend::Custom {
                spec_dir: dir.into(),
                runtime: OnceLock::new(),
            }),
            mode: ExecutionMode::Interpreted,
            limits: DEFAULT_FRONTEND_LIMITS,
        }
    }

    /// Overrides the [`NormativeLimits`] enforced for each `k-in-kayo` entrypoint invocation.
    #[must_use]
    pub const fn with_limits(mut self, limits: NormativeLimits) -> Self {
        self.limits = limits;
        self
    }

    /// Returns `true` when this frontend executes strictly via `CoreEval`.
    #[must_use]
    pub const fn is_interpreted(&self) -> bool {
        matches!(self.mode, ExecutionMode::Interpreted)
    }

    /// Resolves and returns the loaded specification directory path.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] if the specification directory cannot be located or loaded.
    pub fn spec_dir(&self) -> Result<PathBuf, KFrontendError> {
        Ok(self.backend.runtime()?.spec_dir.clone())
    }

    fn invoke_json(&self, fn_name: &str, args: &[Val]) -> Result<JsonValue, KFrontendError> {
        let runtime = self.backend.runtime()?;
        runtime.invoke_json(self.mode, fn_name, args, self.limits)
    }

    fn extract_requires_for(
        &self,
        path_display: &str,
        contents: &str,
    ) -> Result<Vec<String>, KFrontendError> {
        let source_for_parse = prepare_k_source(path_display, contents);
        let raw = self.invoke_json(FN_EXTRACT_REQUIRES, &[Val::str(source_for_parse)])?;
        let ok = unwrap_result_json(&raw, "outer-parse-failed")?;
        decode_string_list_json(ok, FN_EXTRACT_REQUIRES)
    }

    fn load_disk_sources(
        &self,
        main_file: &Path,
        include_dirs: &[PathBuf],
    ) -> Result<Vec<KSource>, KFrontendError> {
        let mut visited_paths: FxHashSet<PathBuf> = FxHashSet::default();
        let mut visited_builtins: FxHashSet<&'static str> = FxHashSet::default();
        let mut loaded: Vec<KSource> = Vec::new();
        let mut queue: VecDeque<DiskSourceEntry> = VecDeque::new();

        let entry = normalize_path(main_file);
        visited_paths.insert(entry.clone());
        queue.push_back(DiskSourceEntry::Disk(entry));

        while let Some(item) = queue.pop_front() {
            let (path, contents, parent) = match item {
                DiskSourceEntry::Disk(path) => {
                    let contents = fs::read_to_string(&path).map_err(|err| {
                        KFrontendError::with_source(
                            "source-load-failed",
                            format!("failed to read `{}`: {err}", path.display()),
                            err,
                        )
                    })?;
                    let parent = path.parent().map(Path::to_path_buf);
                    (path, contents, parent)
                }
                DiskSourceEntry::Builtin(canonical, text) => {
                    (PathBuf::from(canonical), text.to_owned(), None)
                }
            };

            let path_display = path.to_string_lossy();
            let requires = self.extract_requires_for(&path_display, &contents)?;
            for req_path in requires {
                match resolve_disk_require_path(&req_path, parent.as_deref(), include_dirs) {
                    Ok(resolved) => {
                        if visited_paths.insert(resolved.clone()) {
                            queue.push_back(DiskSourceEntry::Disk(resolved));
                        }
                    }
                    Err(io_err) => {
                        let Some((canonical, text)) = embedded_builtin(&req_path) else {
                            return Err(io_err);
                        };
                        if visited_builtins.insert(canonical) {
                            queue.push_back(DiskSourceEntry::Builtin(canonical, text));
                        }
                    }
                }
            }
            loaded.push(KSource { path, contents });
        }

        Ok(loaded)
    }

    fn resolve_memory_sources(
        &self,
        sources: &[KSource],
        include_dirs: &[PathBuf],
    ) -> Result<Vec<KSource>, KFrontendError> {
        let mut expanded: Vec<KSource> = sources.to_vec();
        let mut known_paths: FxHashSet<PathBuf> = expanded
            .iter()
            .map(|src| normalize_path(&src.path))
            .collect();
        let mut known_names: FxHashSet<String> = expanded
            .iter()
            .filter_map(|src| src.path.file_name().map(|n| n.to_string_lossy().into_owned()))
            .collect();
        let mut loaded_builtins: FxHashSet<&'static str> = FxHashSet::default();
        for src in &expanded {
            if let Some(fname) = src.path.file_name()
                && let Some((canonical, _)) = embedded_builtin(fname.to_string_lossy().as_ref())
            {
                loaded_builtins.insert(canonical);
            }
        }

        let mut cursor = 0_usize;
        while cursor < expanded.len() {
            let (path_display, contents, parent) = {
                let src = &expanded[cursor];
                (
                    src.path.to_string_lossy().into_owned(),
                    src.contents.clone(),
                    src.path.parent().filter(|p| !p.as_os_str().is_empty()).map(Path::to_path_buf),
                )
            };
            cursor += 1;

            let requires = self.extract_requires_for(&path_display, &contents)?;
            for req_path in requires {
                if memory_source_present(&req_path, &expanded, &known_names) {
                    continue;
                }
                match resolve_disk_require_path(&req_path, parent.as_deref(), include_dirs) {
                    Ok(resolved) => {
                        if known_paths.insert(resolved.clone()) {
                            let text = fs::read_to_string(&resolved).map_err(|err| {
                                KFrontendError::with_source(
                                    "source-load-failed",
                                    format!("failed to read `{}`: {err}", resolved.display()),
                                    err,
                                )
                            })?;
                            if let Some(fname) = resolved.file_name() {
                                known_names.insert(fname.to_string_lossy().into_owned());
                            }
                            expanded.push(KSource {
                                path: resolved,
                                contents: text,
                            });
                        }
                    }
                    Err(io_err) => {
                        let Some((canonical, text)) = embedded_builtin(&req_path) else {
                            return Err(io_err);
                        };
                        if loaded_builtins.insert(canonical) {
                            known_names.insert(canonical.to_owned());
                            expanded.push(KSource {
                                path: PathBuf::from(canonical),
                                contents: text.to_owned(),
                            });
                        }
                    }
                }
            }
        }

        Ok(expanded)
    }
}

#[derive(Clone)]
struct KayoWorkspace {
    definition: Arc<Definition>,
    definition_digest: ContentDigest,
    label_index: Arc<FxHashMap<String, u32>>,
    files: Arc<Vec<(String, String)>>,
}

impl KWorkspace for KayoWorkspace {
    fn definition(&self) -> &Definition {
        &self.definition
    }

    fn definition_digest(&self) -> ContentDigest {
        self.definition_digest
    }

    fn sentence_index_for_label(&self, label: &str) -> Option<u32> {
        self.label_index.get(label).copied()
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

struct KayoSyntaxParser {
    backend: Arc<SpecBackend>,
    mode: ExecutionMode,
    limits: NormativeLimits,
    files: Arc<Vec<(String, String)>>,
    module: String,
    digest: ContentDigest,
}

impl KSyntaxParser for KayoSyntaxParser {
    fn grammar_digest(&self) -> ContentDigest {
        self.digest
    }

    fn parse_to_kast(&self, text: &str, is_definition: bool) -> Result<KastTerm, KFrontendError> {
        let start_sort = if is_definition {
            "KoreDefinition"
        } else {
            "KorePattern"
        };
        let runtime = self.backend.runtime()?;
        let args = [
            files_to_val(&self.files),
            Val::str(self.module.as_str()),
            Val::str(start_sort),
            Val::str(text),
        ];
        let raw = runtime.invoke_json(self.mode, FN_PARSE_SYNTAX_TO_KAST, &args, self.limits)?;
        let ok = unwrap_result_json(&raw, "syntax-parse-failed")?;
        decode_kast_node_json(ok)
    }
}

impl KFrontend for KayoKFrontend {
    fn compile(
        &self,
        req: &KCompileRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Arc<dyn KWorkspace>, KFrontendError> {
        let mut timer = StageTimer::start(telemetry, "frontend.kayo.compile");
        let sources = match &req.sources {
            KSourceSet::Disk => self.load_disk_sources(&req.main_file, &req.include_dirs)?,
            KSourceSet::Memory(buffers) => {
                self.resolve_memory_sources(buffers, &req.include_dirs)?
            }
        };
        timer.set_count(u64::try_from(sources.len()).unwrap_or(u64::MAX));

        let files: Vec<(String, String)> = sources
            .iter()
            .map(|src| {
                let path = src.path.to_string_lossy().into_owned();
                let body = prepare_k_source(&path, &src.contents);
                (path, body)
            })
            .collect();

        let syntax_mod_val = req
            .syntax_module
            .as_deref()
            .map_or(Val::None, |s| Val::Some(Box::new(Val::str(s))));
        let args = [
            files_to_val(&files),
            Val::str(req.main_module.as_str()),
            syntax_mod_val,
            Val::Bool(false),
        ];
        let raw = self.invoke_json(FN_COMPILE_K_SOURCES, &args)?;
        let ok = unwrap_result_json(&raw, "compile-failed")?;
        let kore_text = ok.as_str().ok_or_else(|| {
            KFrontendError::new(
                "kayo-decode-failed",
                format!("{FN_COMPILE_K_SOURCES} returned non-string Ok payload"),
            )
        })?;

        let definition = parse_definition(kore_text).map_err(|err| {
            KFrontendError::with_source(
                "kore-parse-failed",
                format!("k-in-kayo emitted invalid KORE: {err}"),
                err,
            )
        })?;
        let definition_digest = digest_definition(&definition);
        let label_index = index_main_module_labels(&definition, &req.main_module);
        let _ = timer.finish();

        Ok(Arc::new(KayoWorkspace {
            definition: Arc::new(definition),
            definition_digest,
            label_index: Arc::new(label_index),
            files: Arc::new(files),
        }))
    }

    fn patch_rules(
        &self,
        base: &dyn KWorkspace,
        patches: &[KRulePatch],
    ) -> Result<KPatchOutcome, KFrontendError> {
        let base = downcast_workspace(base)?;
        if patches.is_empty() {
            return Ok(KPatchOutcome::Applied {
                workspace: Arc::new(base.clone()),
                reemitted_sentences: 0,
            });
        }
        Ok(KPatchOutcome::FallbackRequired {
            reason: PATCH_FALLBACK_REASON.to_owned(),
        })
    }

    fn rule_bubbles(&self, source: &KSource) -> Result<Vec<KRuleBubble>, KFrontendError> {
        let path_display = source.path.to_string_lossy();
        let prepared = prepare_k_source(&path_display, &source.contents);
        let raw = self.invoke_json(FN_SCAN_RULE_BUBBLES, &[Val::str(prepared)])?;
        let ok = unwrap_result_json(&raw, "outer-parse-failed")?;
        decode_rule_bubbles_json(ok)
    }

    fn syntax_parser(
        &self,
        ws: &dyn KWorkspace,
        module: &str,
    ) -> Result<Arc<dyn KSyntaxParser>, KFrontendError> {
        let ws = downcast_workspace(ws)?;
        if module.is_empty() {
            return Err(KFrontendError::new(
                "fallback-grammar-malformed",
                "syntax module name is empty",
            ));
        }
        let args = [files_to_val(&ws.files), Val::str(module)];
        let raw = self.invoke_json(FN_SYNTAX_GRAMMAR_FINGERPRINT, &args)?;
        let fingerprint = match decode_result_json(&raw)? {
            Ok(ok) => ok.as_str().ok_or_else(|| {
                KFrontendError::new(
                    "kayo-decode-failed",
                    format!("{FN_SYNTAX_GRAMMAR_FINGERPRINT} returned non-string Ok payload"),
                )
            })?,
            Err(msg) => {
                if msg.starts_with(SYNTAX_FALLBACK_UNAVAILABLE) {
                    return Err(KFrontendError::new(SYNTAX_FALLBACK_UNAVAILABLE, msg));
                }
                return Err(KFrontendError::new("fallback-grammar-malformed", msg));
            }
        };
        let digest = hash_grammar_fingerprint(module, fingerprint);
        Ok(Arc::new(KayoSyntaxParser {
            backend: Arc::clone(&self.backend),
            mode: self.mode,
            limits: self.limits,
            files: Arc::clone(&ws.files),
            module: module.to_owned(),
            digest,
        }))
    }

    fn load_sources(&self, req: &KCompileRequest) -> Result<Vec<KSource>, KFrontendError> {
        match &req.sources {
            KSourceSet::Memory(sources) => Ok(sources.clone()),
            KSourceSet::Disk => self.load_disk_sources(&req.main_file, &req.include_dirs),
        }
    }
}

enum DiskSourceEntry {
    Disk(PathBuf),
    Builtin(&'static str, &'static str),
}

fn load_spec_core(path: &Path) -> Result<CoreProgram, String> {
    if (path.is_dir() && path.join("kayo.toml").is_file())
        || path.file_name().is_some_and(|n| n == "kayo.toml")
    {
        return load_project(path)
            .map(|proj| proj.core)
            .map_err(|err| format!("failed to load `{}`: {err}", path.display()));
    }
    let entry = if path.is_dir() {
        path.join("main.kayo")
    } else {
        path.to_path_buf()
    };
    load_and_elaborate_with_overrides(&entry, &BTreeMap::new())
        .map(|(_, core)| core)
        .map_err(|err| format!("failed to elaborate `{}`: {err}", entry.display()))
}

fn invoke_native(
    session: &NativeJsonSession,
    fn_name: &str,
    args: &[Val],
    limits: NormativeLimits,
) -> Result<JsonValue, KFrontendError> {
    let outcome = session
        .invoke_fn_json(fn_name, args, limits)
        .map_err(|err| KFrontendError::new("kayo-native-error", format!("{fn_name}: {err}")))?;
    match outcome {
        NativeJsonOutcome::Finished { value } => Ok(value),
        NativeJsonOutcome::Refused { code, .. } => {
            Err(KFrontendError::new("kayo-eval-refused", format!("{fn_name}: {code}")))
        }
        NativeJsonOutcome::Incomplete { reason } => Err(KFrontendError::new(
            "kayo-budget-exceeded",
            format!("{fn_name}: {reason}"),
        )),
        NativeJsonOutcome::Error { message } => {
            Err(KFrontendError::new("kayo-native-error", format!("{fn_name}: {message}")))
        }
    }
}

fn invoke_core_eval(
    core: &CoreProgram,
    fn_name: &str,
    args: &[Val],
    limits: NormativeLimits,
) -> Result<JsonValue, KFrontendError> {
    let prepared = PreparedProgram::new(core);
    match prepared.eval_fn(fn_name, args.to_vec(), limits) {
        EvalOutcome::Finished(val) => Ok(val_to_json(&val)),
        EvalOutcome::Refused(refusal_code) => Err(KFrontendError::new(
            "kayo-eval-refused",
            format!("{fn_name}: {refusal_code}"),
        )),
        EvalOutcome::Incomplete { reason } => Err(KFrontendError::new(
            "kayo-budget-exceeded",
            format!("{fn_name}: {reason}"),
        )),
        EvalOutcome::SoundnessFault { reason } => Err(KFrontendError::new(
            "kayo-soundness-fault",
            format!("{fn_name}: {reason}"),
        )),
    }
}

fn downcast_workspace(ws: &dyn KWorkspace) -> Result<&KayoWorkspace, KFrontendError> {
    ws.as_any().downcast_ref::<KayoWorkspace>().ok_or_else(|| {
        KFrontendError::new(
            "foreign-workspace",
            "workspace was not compiled by the k-in-kayo frontend",
        )
    })
}

fn files_to_val(files: &[(String, String)]) -> Val {
    let items: Vec<Val> = files
        .iter()
        .map(|(path, contents)| {
            Val::Tuple(Box::new(Val::str(path.as_str())), Box::new(Val::str(contents.as_str())))
        })
        .collect();
    Val::List(items.into())
}

fn index_main_module_labels(definition: &Definition, main_module: &str) -> FxHashMap<String, u32> {
    let mut labels = FxHashMap::default();
    let module = definition
        .modules
        .iter()
        .find(|m| m.name.as_str() == main_module)
        .or_else(|| definition.modules.last());
    let Some(module) = module else {
        return labels;
    };
    for (idx, sentence) in module.sentences.iter().enumerate() {
        let Ok(sentence_index) = u32::try_from(idx) else {
            break;
        };
        if let Some(label) = sentence.attributes().string_arg("label") {
            labels.entry(label.to_owned()).or_insert(sentence_index);
        }
    }
    labels
}

fn hash_grammar_fingerprint(module: &str, fingerprint: &str) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(FALLBACK_GRAMMAR_DIGEST_DOMAIN);
    hasher.update(&(module.len() as u64).to_le_bytes());
    hasher.update(module.as_bytes());
    hasher.update(&(fingerprint.len() as u64).to_le_bytes());
    hasher.update(fingerprint.as_bytes());
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn decode_result_json(raw: &JsonValue) -> Result<Result<&JsonValue, String>, KFrontendError> {
    let Some(obj) = raw.as_object() else {
        return Err(KFrontendError::new(
            "kayo-decode-failed",
            format!("expected Result JSON object, got {raw}"),
        ));
    };
    if let Some(ok) = obj.get("Ok") {
        return Ok(Ok(ok));
    }
    if let Some(err) = obj.get("Err") {
        let msg = err
            .as_str()
            .map_or_else(|| err.to_string(), str::to_owned);
        return Ok(Err(msg));
    }
    Err(KFrontendError::new(
        "kayo-decode-failed",
        format!("Result JSON object missing `Ok`/`Err` key: {raw}"),
    ))
}

fn unwrap_result_json<'a>(
    raw: &'a JsonValue,
    err_code: &'static str,
) -> Result<&'a JsonValue, KFrontendError> {
    match decode_result_json(raw)? {
        Ok(ok) => Ok(ok),
        Err(msg) => Err(KFrontendError::new(err_code, msg)),
    }
}

fn decode_string_list_json(
    val: &JsonValue,
    context: &str,
) -> Result<Vec<String>, KFrontendError> {
    let arr = val.as_array().ok_or_else(|| {
        KFrontendError::new(
            "kayo-decode-failed",
            format!("{context}: expected JSON array of strings"),
        )
    })?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let text = item.as_str().ok_or_else(|| {
            KFrontendError::new(
                "kayo-decode-failed",
                format!("{context}: expected string element, got {item}"),
            )
        })?;
        out.push(text.to_owned());
    }
    Ok(out)
}

fn decode_usize_json(val: &JsonValue, field: &str) -> Result<usize, KFrontendError> {
    if let Some(n) = val.as_u64() {
        return usize::try_from(n).map_err(|_| {
            KFrontendError::new("kayo-decode-failed", format!("{field} overflows usize: {n}"))
        });
    }
    if let Some(s) = val.as_str()
        && let Ok(n) = s.parse::<usize>()
    {
        return Ok(n);
    }
    Err(KFrontendError::new(
        "kayo-decode-failed",
        format!("expected non-negative integer for {field}, got {val}"),
    ))
}

fn decode_opt_str_json(val: &JsonValue, field: &str) -> Result<Option<String>, KFrontendError> {
    match val {
        JsonValue::Null => Ok(None),
        JsonValue::String(text) => Ok(Some(text.clone())),
        other => Err(KFrontendError::new(
            "kayo-decode-failed",
            format!("expected string or null for {field}, got {other}"),
        )),
    }
}

fn decode_bubble_kind_json(val: &JsonValue) -> Result<KBubbleKind, KFrontendError> {
    let variant = match val {
        JsonValue::Object(map) => map.get("variant").and_then(JsonValue::as_str),
        JsonValue::String(s) => Some(s.as_str()),
        _ => None,
    }
    .ok_or_else(|| {
        KFrontendError::new(
            "kayo-decode-failed",
            format!("expected KBubbleKind enum value, got {val}"),
        )
    })?;
    match variant {
        "Rule" => Ok(KBubbleKind::Rule),
        "Claim" => Ok(KBubbleKind::Claim),
        "Context" | "ContextAlias" => Ok(KBubbleKind::Context),
        "Configuration" => Ok(KBubbleKind::Configuration),
        other => Err(KFrontendError::new(
            "kayo-decode-failed",
            format!("unknown KBubbleKind variant `{other}`"),
        )),
    }
}

fn unpack_six_tuple(val: &JsonValue) -> Result<[&JsonValue; 6], KFrontendError> {
    let arr = val.as_array().ok_or_else(|| {
        KFrontendError::new(
            "kayo-decode-failed",
            format!("expected bubble tuple array, got {val}"),
        )
    })?;
    if arr.len() == 6 {
        return Ok([&arr[0], &arr[1], &arr[2], &arr[3], &arr[4], &arr[5]]);
    }
    let mut parts: [&JsonValue; 6] = [val; 6];
    let mut cur = val;
    for slot in &mut parts[..5] {
        let Some([head, tail]) = cur.as_array().map(Vec::as_slice) else {
            return Err(KFrontendError::new(
                "kayo-decode-failed",
                format!("malformed right-nested 6-tuple in bubble list: {val}"),
            ));
        };
        *slot = head;
        cur = tail;
    }
    parts[5] = cur;
    Ok(parts)
}

fn decode_rule_bubbles_json(val: &JsonValue) -> Result<Vec<KRuleBubble>, KFrontendError> {
    let arr = val.as_array().ok_or_else(|| {
        KFrontendError::new(
            "kayo-decode-failed",
            format!("{FN_SCAN_RULE_BUBBLES}: expected JSON array"),
        )
    })?;
    let mut out = Vec::with_capacity(arr.len());
    for entry in arr {
        let [ord_v, mod_v, kind_v, lbl_v, start_v, end_v] = unpack_six_tuple(entry)?;
        let ordinal = decode_usize_json(ord_v, "bubble.ordinal")?;
        let module = mod_v
            .as_str()
            .ok_or_else(|| {
                KFrontendError::new(
                    "kayo-decode-failed",
                    format!("expected string for bubble.module, got {mod_v}"),
                )
            })?
            .to_owned();
        let kind = decode_bubble_kind_json(kind_v)?;
        let label = decode_opt_str_json(lbl_v, "bubble.label")?;
        let span_start = decode_usize_json(start_v, "bubble.span_start")?;
        let span_end = decode_usize_json(end_v, "bubble.span_end")?;
        if span_start > span_end {
            return Err(KFrontendError::new(
                "kayo-decode-failed",
                format!("invalid bubble byte span {span_start}..{span_end}"),
            ));
        }
        out.push(KRuleBubble {
            ordinal,
            module,
            kind,
            label,
            span: span_start..span_end,
        });
    }
    Ok(out)
}

enum DecodedKastStep<'a> {
    Token { value: String, sort: String },
    Apply { label: String, args: &'a [JsonValue] },
}

fn inspect_kast_node(val: &JsonValue) -> Result<DecodedKastStep<'_>, KFrontendError> {
    let obj = val.as_object().ok_or_else(|| {
        KFrontendError::new(
            "kast-conversion-failed",
            format!("expected KastNode JSON object, got {val}"),
        )
    })?;
    let variant = obj
        .get("variant")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| {
            KFrontendError::new(
                "kast-conversion-failed",
                format!("KastNode JSON missing `variant`: {val}"),
            )
        })?;
    match variant {
        "Token" | "KastToken" => {
            if let Some(args) = obj.get("args").and_then(JsonValue::as_array)
                && let [v, s] = args.as_slice()
                && let (Some(value), Some(sort)) = (v.as_str(), s.as_str())
            {
                return Ok(DecodedKastStep::Token {
                    value: value.to_owned(),
                    sort: sort.to_owned(),
                });
            }
            if let Some(fields) = obj.get("fields").and_then(JsonValue::as_object)
                && let (Some(value), Some(sort)) = (
                    fields.get("value").and_then(JsonValue::as_str),
                    fields.get("sort").and_then(JsonValue::as_str),
                )
            {
                return Ok(DecodedKastStep::Token {
                    value: value.to_owned(),
                    sort: sort.to_owned(),
                });
            }
            Err(KFrontendError::new(
                "kast-conversion-failed",
                format!("malformed KastNode::{variant}: {val}"),
            ))
        }
        "Apply" | "KastApply" | "App" => {
            if let Some(args) = obj.get("args").and_then(JsonValue::as_array)
                && let [lbl, children] = args.as_slice()
                && let (Some(label), Some(child_slice)) =
                    (lbl.as_str(), children.as_array().map(Vec::as_slice))
            {
                return Ok(DecodedKastStep::Apply {
                    label: label.to_owned(),
                    args: child_slice,
                });
            }
            if let Some(fields) = obj.get("fields").and_then(JsonValue::as_object)
                && let (Some(label), Some(child_slice)) = (
                    fields.get("label").and_then(JsonValue::as_str),
                    fields
                        .get("args")
                        .and_then(JsonValue::as_array)
                        .map(Vec::as_slice),
                )
            {
                return Ok(DecodedKastStep::Apply {
                    label: label.to_owned(),
                    args: child_slice,
                });
            }
            Err(KFrontendError::new(
                "kast-conversion-failed",
                format!("malformed KastNode::{variant}: {val}"),
            ))
        }
        other => Err(KFrontendError::new(
            "kast-conversion-failed",
            format!("unknown KastNode variant `{other}`"),
        )),
    }
}

fn decode_kast_node_json(root: &JsonValue) -> Result<KastTerm, KFrontendError> {
    struct Frame<'a> {
        label: String,
        children: &'a [JsonValue],
        next: usize,
        built: Vec<KastTerm>,
    }

    let mut stack: Vec<Frame<'_>> = Vec::new();
    let mut current = Some(root);

    loop {
        if let Some(node) = current.take() {
            match inspect_kast_node(node)? {
                DecodedKastStep::Token { value, sort } => {
                    let term = KastTerm::token(value, sort);
                    if let Some(parent) = stack.last_mut() {
                        parent.built.push(term);
                    } else {
                        return Ok(term);
                    }
                }
                DecodedKastStep::Apply { label, args } => {
                    if args.is_empty() {
                        let term = KastTerm::apply(label, Vec::new());
                        if let Some(parent) = stack.last_mut() {
                            parent.built.push(term);
                        } else {
                            return Ok(term);
                        }
                    } else {
                        stack.push(Frame {
                            label,
                            children: args,
                            next: 0,
                            built: Vec::with_capacity(args.len()),
                        });
                    }
                }
            }
            continue;
        }

        let Some(top) = stack.last_mut() else {
            return Err(KFrontendError::new(
                "kast-conversion-failed",
                "empty KAST decode stack",
            ));
        };
        if let Some(child) = top.children.get(top.next) {
            top.next += 1;
            current = Some(child);
        } else if let Some(done) = stack.pop() {
            let term = KastTerm::apply(done.label, done.built);
            if let Some(parent) = stack.last_mut() {
                parent.built.push(term);
            } else {
                return Ok(term);
            }
        }
    }
}

#[cfg(any(feature = "embedded-k-prelude", test))]
fn embedded_builtin(required: &str) -> Option<(&'static str, &'static str)> {
    kayo_k_prelude::embedded_builtin(required)
}

#[cfg(not(any(feature = "embedded-k-prelude", test)))]
fn embedded_builtin(_required: &str) -> Option<(&'static str, &'static str)> {
    None
}

fn memory_source_present(
    req_path: &str,
    expanded: &[KSource],
    known_names: &FxHashSet<String>,
) -> bool {
    let req = Path::new(req_path);
    if expanded
        .iter()
        .any(|src| src.path == req || src.path.ends_with(req))
    {
        return true;
    }
    req.file_name()
        .is_some_and(|name| known_names.contains(name.to_string_lossy().as_ref()))
}

fn resolve_disk_require_path(
    req_path: &str,
    parent: Option<&Path>,
    include_dirs: &[PathBuf],
) -> Result<PathBuf, KFrontendError> {
    let candidate = Path::new(req_path);
    if candidate.is_absolute() && candidate.is_file() {
        return Ok(normalize_path(candidate));
    }
    if let Some(dir) = parent {
        let rel = dir.join(candidate);
        if rel.is_file() {
            return Ok(normalize_path(&rel));
        }
    }
    for inc in include_dirs {
        let joined = inc.join(candidate);
        if joined.is_file() {
            return Ok(normalize_path(&joined));
        }
    }
    Err(KFrontendError::new(
        "source-load-failed",
        format!("required K file `{req_path}` not found"),
    ))
}

fn normalize_path(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn is_markdown_k_path(path: &str) -> bool {
    Path::new(path)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
}

fn prepare_k_source(path_display: &str, contents: &str) -> String {
    if is_markdown_k_path(path_display) {
        extract_literate_k(contents)
    } else {
        contents.to_owned()
    }
}

fn extract_literate_k(markdown: &str) -> String {
    let mut selected: Vec<(usize, usize)> = Vec::new();
    let mut offset = 0_usize;
    let mut open_fence: Option<(char, usize, usize, bool)> = None;

    for line in split_lines_inclusive(markdown) {
        let line_end = offset + line.len();
        if let Some((marker, width, content_start, keep)) = open_fence {
            if is_closing_fence(line, marker, width) {
                if keep {
                    selected.push((content_start, offset));
                }
                open_fence = None;
            }
        } else if let Some((marker, width, info)) = parse_opening_fence(line) {
            let keep = is_k_fence_info(info);
            open_fence = Some((marker, width, line_end, keep));
        }
        offset = line_end;
    }

    if let Some((_, _, content_start, true)) = open_fence {
        selected.push((content_start, markdown.len()));
    }

    let mut output = String::with_capacity(markdown.len());
    let mut range_idx = 0_usize;

    for (byte_idx, ch) in markdown.char_indices() {
        while range_idx < selected.len() && byte_idx >= selected[range_idx].1 {
            range_idx += 1;
        }
        let in_selected = range_idx < selected.len()
            && byte_idx >= selected[range_idx].0
            && byte_idx < selected[range_idx].1;
        if in_selected || matches!(ch, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c') {
            output.push(ch);
        } else {
            for _ in 0..ch.len_utf8() {
                output.push(' ');
            }
        }
    }

    debug_assert_eq!(output.len(), markdown.len());
    output
}

fn split_lines_inclusive(input: &str) -> impl Iterator<Item = &str> {
    let bytes = input.as_bytes();
    let mut pos = 0_usize;
    std::iter::from_fn(move || {
        if pos >= bytes.len() {
            return None;
        }
        let start = pos;
        while pos < bytes.len() {
            match bytes[pos] {
                b'\n' => {
                    pos += 1;
                    break;
                }
                b'\r' => {
                    pos += 1;
                    if pos < bytes.len() && bytes[pos] == b'\n' {
                        pos += 1;
                    }
                    break;
                }
                _ => pos += 1,
            }
        }
        Some(&input[start..pos])
    })
}

fn strip_fence_indent(line: &str) -> Option<&str> {
    let mut spaces = 0_usize;
    for (idx, b) in line.bytes().enumerate() {
        if b == b' ' {
            spaces += 1;
            if spaces > 3 {
                return None;
            }
        } else {
            return Some(&line[idx..]);
        }
    }
    Some("")
}

fn parse_opening_fence(line: &str) -> Option<(char, usize, &str)> {
    let rest = strip_fence_indent(line)?.trim_end_matches(['\r', '\n']);
    let marker = rest.chars().next()?;
    if marker != '`' && marker != '~' {
        return None;
    }
    let width = rest.bytes().take_while(|&b| b == marker as u8).count();
    if width < 3 {
        return None;
    }
    let info = &rest[width..];
    if marker == '`' && info.contains('`') {
        return None;
    }
    Some((marker, width, info))
}

fn is_closing_fence(line: &str, marker: char, width: usize) -> bool {
    let Some(rest) = strip_fence_indent(line) else {
        return false;
    };
    let trimmed = rest.trim_end_matches(['\r', '\n']);
    let count = trimmed.bytes().take_while(|&b| b == marker as u8).count();
    count >= width && trimmed[count..].bytes().all(|b| b == b' ' || b == b'\t')
}

fn is_k_fence_info(info: &str) -> bool {
    let trimmed = info.trim();
    if trimmed.is_empty() {
        return false;
    }
    if let Some(inner) = trimmed.strip_prefix('{') {
        let body = inner.split('}').next().unwrap_or("");
        return body
            .split_ascii_whitespace()
            .any(|tok| tok == "k" || tok == ".k");
    }
    let first = trimmed.split_ascii_whitespace().next().unwrap_or("");
    first == "k" || first == ".k"
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::Arc;

    use kayo_kore::{ContentDigest, Definition, KastTerm, parse_definition};
    use kayo_telemetry::NullTelemetrySink;
    use tempfile::tempdir;

    use super::{
        KayoKFrontend, PATCH_FALLBACK_REASON, decode_kast_node_json, decode_rule_bubbles_json,
        extract_literate_k, hash_grammar_fingerprint,
    };
    use crate::frontend::{
        KBubbleKind, KCompileRequest, KFrontend, KPatchOutcome, KRulePatch, KSource, KSourceSet,
        KWorkspace, SYNTAX_FALLBACK_UNAVAILABLE,
    };

    const MOCK_SPEC: &str = r#"
pub enum KBubbleKind {
    Rule,
    Claim,
    Configuration,
    Context,
    ContextAlias,
}

pub enum KastNode {
    Token(Str, Str),
    Apply(Str, List<KastNode>),
}

#[decreases(Str::len(s) - i)]
fn has_sub_at(s: Str, needle: Str, i: U64) -> Bool {
    if i + Str::len(needle) > Str::len(s) {
        false
    } else if Str::starts_with(Str::slice(s, i, Str::len(s)), needle) {
        true
    } else {
        has_sub_at(s, needle, i + 1)
    }
}

fn has_sub(s: Str, needle: Str) -> Bool {
    has_sub_at(s, needle, 0)
}

pub fn extract_requires(src: Str) -> Result<List<Str>, Str> {
    if has_sub(src, "requires \"dep.k\"") {
        Result::Ok(["dep.k"])
    } else if has_sub(src, "requires \"domains.md\"") {
        Result::Ok(["domains.md"])
    } else if has_sub(src, "requires \"missing.k\"") {
        Result::Ok(["missing.k"])
    } else {
        Result::Ok([])
    }
}

pub fn compile_k_sources(
    files: List<(Str, Str)>,
    main_module: Str,
    _syntax_module: Option<Str>,
    _is_haskell: Bool,
) -> Result<Str, Str> {
    if main_module == "BAD" {
        Result::Err("compile-error: bad module")
    } else {
        let count_ok = List::len(files) >= 1;
        if count_ok {
            Result::Ok("[]\nmodule " ++ main_module ++ "\n  sort SortS{} []\n  symbol a{}() : SortS{} []\n  axiom{} \\equals{SortS{}, SortS{}}(a{}(), a{}()) [label{}(\"r1\")]\nendmodule []\n")
        } else {
            Result::Err("no files")
        }
    }
}

pub fn scan_rule_bubbles_src(
    src: Str,
) -> Result<List<(Int, Str, KBubbleKind, Option<Str>, Int, Int)>, Str> {
    if has_sub(src, "SYNTAX_ERR") {
        Result::Err("parse-error: SYNTAX_ERR")
    } else {
        Result::Ok([
            (0, "M", KBubbleKind::Rule, Option::Some("a"), 10, 24),
            (1, "M", KBubbleKind::Claim, Option::None, 27, 40),
            (2, "M", KBubbleKind::ContextAlias, Option::Some("ctx"), 43, 55),
            (3, "M", KBubbleKind::Configuration, Option::None, 58, 70),
        ])
    }
}

pub fn syntax_grammar_fingerprint(files: List<(Str, Str)>, module: Str) -> Result<Str, Str> {
    if module == "NO-SUCH-SYNTAX" {
        Result::Err("syntax-fallback-unavailable: unknown module NO-SUCH-SYNTAX")
    } else if module == "BROKEN" {
        Result::Err("malformed grammar")
    } else {
        let _ = files;
        Result::Ok("fp:" ++ module)
    }
}

pub fn parse_syntax_to_kast(
    _files: List<(Str, Str)>,
    _module: Str,
    start_sort: Str,
    text: Str,
) -> Result<KastNode, Str> {
    if text == "BAD" {
        Result::Err("parse error on BAD")
    } else {
        Result::Ok(KastNode::Apply(
            "root'" ++ start_sort,
            [
                KastNode::Token(text, "KoreId"),
                KastNode::Apply("leaf", []),
            ],
        ))
    }
}
"#;

    struct ForeignWorkspace {
        def: Definition,
    }

    impl KWorkspace for ForeignWorkspace {
        fn definition(&self) -> &Definition {
            &self.def
        }

        fn definition_digest(&self) -> ContentDigest {
            kayo_kore::digest_definition(&self.def)
        }

        fn sentence_index_for_label(&self, _label: &str) -> Option<u32> {
            None
        }

        fn as_any(&self) -> &dyn std::any::Any {
            self
        }
    }

    fn write_mock_spec() -> tempfile::TempDir {
        let dir = tempdir().expect("create temp spec dir");
        fs::write(dir.path().join("main.kayo"), MOCK_SPEC).expect("write mock spec");
        dir
    }

    #[test]
    fn mock_spec_exercises_all_five_kfrontend_methods_interpreted() {
        let spec_dir = write_mock_spec();
        let frontend = KayoKFrontend::interpreted_from_spec_dir(spec_dir.path());
        assert!(frontend.is_interpreted());

        let work = tempdir().expect("create temp work dir");
        let dep_path = work.path().join("dep.k");
        let main_path = work.path().join("main.md");
        fs::write(&dep_path, "module DEP\n  syntax S ::= \"a\"\nendmodule\n").expect("write dep");
        fs::write(
            &main_path,
            "# Spec\n\n```k\nrequires \"dep.k\"\nmodule DEMO\n  imports DEP\nendmodule\n```\n",
        )
        .expect("write main.md");

        let req = KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: main_path.clone(),
            main_module: "DEMO".to_owned(),
            syntax_module: Some("DEMO-SYNTAX".to_owned()),
            include_dirs: vec![work.path().to_path_buf()],
            emit_standard_kore: false,
        };

        let sources = frontend.load_sources(&req).expect("load_sources succeeds");
        assert_eq!(sources.len(), 2);
        assert!(sources[0].path.ends_with("main.md"));
        assert!(sources[1].path.ends_with("dep.k"));

        let ws = frontend
            .compile(&req, &NullTelemetrySink)
            .expect("compile succeeds");
        assert_eq!(ws.definition().modules.len(), 1);
        assert_eq!(ws.definition().modules[0].name.as_str(), "DEMO");
        assert_eq!(ws.sentence_index_for_label("r1"), Some(2));
        assert_eq!(ws.sentence_index_for_label("missing"), None);

        let empty_patch = frontend
            .patch_rules(&*ws, &[])
            .expect("empty patch_rules succeeds");
        assert!(matches!(
            empty_patch,
            KPatchOutcome::Applied {
                reemitted_sentences: 0,
                ..
            }
        ));

        let non_empty_patch = frontend
            .patch_rules(
                &*ws,
                &[KRulePatch {
                    sentence_index: 2,
                    replacement_source: "rule a => a".to_owned(),
                }],
            )
            .expect("non-empty patch_rules returns fallback");
        match non_empty_patch {
            KPatchOutcome::FallbackRequired { reason } => {
                assert_eq!(reason, PATCH_FALLBACK_REASON);
            }
            KPatchOutcome::Applied { .. } => panic!("expected FallbackRequired"),
        }

        let bubbles = frontend
            .rule_bubbles(&KSource::new("m.k", "module M\nendmodule\n"))
            .expect("rule_bubbles succeeds");
        assert_eq!(bubbles.len(), 4);
        assert_eq!(bubbles[0].kind, KBubbleKind::Rule);
        assert_eq!(bubbles[0].label.as_deref(), Some("a"));
        assert_eq!(bubbles[0].span, 10..24);
        assert_eq!(bubbles[1].kind, KBubbleKind::Claim);
        assert_eq!(bubbles[1].label, None);
        assert_eq!(bubbles[2].kind, KBubbleKind::Context);
        assert_eq!(bubbles[3].kind, KBubbleKind::Configuration);

        let bubble_err = frontend
            .rule_bubbles(&KSource::new("bad.k", "SYNTAX_ERR"))
            .expect_err("outer parse error propagates");
        assert_eq!(bubble_err.code, "outer-parse-failed");

        let parser = frontend
            .syntax_parser(&*ws, "DEMO-SYNTAX")
            .expect("syntax_parser succeeds");
        assert_eq!(
            parser.grammar_digest(),
            hash_grammar_fingerprint("DEMO-SYNTAX", "fp:DEMO-SYNTAX")
        );
        let kast_pat = parser
            .parse_to_kast("hello", false)
            .expect("parse_to_kast pattern succeeds");
        assert_eq!(
            kast_pat,
            KastTerm::apply(
                "root'KorePattern",
                vec![
                    KastTerm::token("hello", "KoreId"),
                    KastTerm::apply("leaf", Vec::new()),
                ]
            )
        );
        let kast_def = parser
            .parse_to_kast("def", true)
            .expect("parse_to_kast definition succeeds");
        assert_eq!(
            kast_def,
            KastTerm::apply(
                "root'KoreDefinition",
                vec![
                    KastTerm::token("def", "KoreId"),
                    KastTerm::apply("leaf", Vec::new()),
                ]
            )
        );

        let Err(unavail) = frontend.syntax_parser(&*ws, "NO-SUCH-SYNTAX") else {
            panic!("missing syntax module must fail with SYNTAX_FALLBACK_UNAVAILABLE");
        };
        assert_eq!(unavail.code, SYNTAX_FALLBACK_UNAVAILABLE);

        let Err(malformed) = frontend.syntax_parser(&*ws, "BROKEN") else {
            panic!("malformed grammar must fail");
        };
        assert_eq!(malformed.code, "fallback-grammar-malformed");

        let foreign = ForeignWorkspace {
            def: parse_definition("[] module F endmodule []").expect("parse foreign"),
        };
        let Err(foreign_patch) = frontend.patch_rules(&foreign, &[]) else {
            panic!("foreign workspace must be rejected");
        };
        assert_eq!(foreign_patch.code, "foreign-workspace");
        let Err(foreign_syn) = frontend.syntax_parser(&foreign, "F") else {
            panic!("foreign workspace must be rejected");
        };
        assert_eq!(foreign_syn.code, "foreign-workspace");
    }

    #[test]
    fn load_sources_falls_back_to_embedded_k_prelude() {
        let spec_dir = write_mock_spec();
        let frontend = KayoKFrontend::interpreted_from_spec_dir(spec_dir.path());
        let work = tempdir().expect("temp dir");
        let main_path = work.path().join("uses_domains.k");
        fs::write(
            &main_path,
            "requires \"domains.md\"\nmodule M\n  imports DOMAINS\nendmodule\n",
        )
        .expect("write k");

        let req = KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: main_path,
            main_module: "M".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let loaded = frontend
            .load_sources(&req)
            .expect("embedded domains.md resolves");
        assert!(loaded.iter().any(|s| s.path == PathBuf::from("domains.md")));
    }

    #[test]
    fn literate_markdown_extraction_preserves_byte_offsets() {
        let md = "# Title\n\n```k\nmodule M\n  rule a => b\nendmodule\n```\n\n```rust\nfn ignored() {}\n```\n";
        let extracted = extract_literate_k(md);
        assert_eq!(extracted.len(), md.len());
        let start = md.find("module M").expect("module M present");
        let end = md.find("endmodule").expect("endmodule present") + "endmodule".len();
        assert_eq!(&extracted[start..end], &md[start..end]);
        assert!(!extracted.contains("ignored"));
    }

    #[test]
    fn decoders_handle_both_nested_tuples_and_struct_kast_variants() {
        let valid_bubbles = serde_json::json!([
            [0, ["M", [{"enum": "KBubbleKind", "variant": "Rule"}, ["a", [1, 5]]]]],
            [1, "M", {"enum": "KBubbleKind", "variant": "Claim"}, null, 6, 12]
        ]);
        let decoded = decode_rule_bubbles_json(&valid_bubbles).expect("bubbles decode");
        assert_eq!(decoded.len(), 2);
        assert_eq!(decoded[0].ordinal, 0);
        assert_eq!(decoded[0].label.as_deref(), Some("a"));
        assert_eq!(decoded[0].span, 1..5);
        assert_eq!(decoded[1].ordinal, 1);
        assert_eq!(decoded[1].kind, KBubbleKind::Claim);
        assert_eq!(decoded[1].label, None);
        assert_eq!(decoded[1].span, 6..12);

        let struct_kast = serde_json::json!({
            "enum": "KastNode",
            "variant": "Apply",
            "fields": {
                "label": "kore'Top",
                "args": [
                    {
                        "enum": "KastNode",
                        "variant": "Token",
                        "fields": { "value": "SortBool", "sort": "KoreId" }
                    }
                ]
            }
        });
        let term = decode_kast_node_json(&struct_kast).expect("struct-variant KastNode decodes");
        assert_eq!(
            term,
            KastTerm::apply("kore'Top", vec![KastTerm::token("SortBool", "KoreId")])
        );
    }

    #[test]
    fn mock_spec_native_session_path_compiles_and_runs() {
        let spec_dir = write_mock_spec();
        let frontend = KayoKFrontend::from_spec_dir(spec_dir.path());
        assert!(!frontend.is_interpreted());
        let req = KCompileRequest {
            sources: KSourceSet::Memory(vec![KSource::new("a.k", "module A\nendmodule\n")]),
            main_file: PathBuf::from("a.k"),
            main_module: "A".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let ws: Arc<dyn KWorkspace> = frontend
            .compile(&req, &NullTelemetrySink)
            .expect("native compile succeeds");
        assert_eq!(ws.sentence_index_for_label("r1"), Some(2));
    }
}

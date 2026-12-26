//! Consumer-owned K frontend boundary.
//!
//! `kayo-check` depends on the four [`KFrontend`] operations and the [`KWorkspace`] and
//! [`KSyntaxParser`] views below, never on frontend parse-tree internals. [`RustKFrontend`]
//! implements the boundary over the `kayo-k-frontend` crate, whose imports are confined to
//! `frontend/legacy.rs` (`mutation.rs` and `model.rs` are tracked by `frontend_imports_confined`).

mod kayo;
mod legacy;

use std::any::Any;
use std::error::Error;
use std::fmt;
use std::ops::Range;
use std::path::PathBuf;
use std::sync::Arc;

use kayo_kore::{ContentDigest, Definition, KastTerm};
use kayo_telemetry::TelemetrySink;

pub use kayo::KayoKFrontend;
pub use legacy::RustKFrontend;

/// Domain tag of [`KSyntaxParser::grammar_digest`] for the fallback syntax grammar.
pub const FALLBACK_GRAMMAR_DIGEST_DOMAIN: &[u8] = b"kayo-check:v2:fallback-grammar\0";

/// [`KFrontendError::code`] of [`KFrontend::syntax_parser`] when no grammar or lexer can be
/// built for the requested module.
pub const SYNTAX_FALLBACK_UNAVAILABLE: &str = "syntax-fallback-unavailable";

/// One K source buffer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KSource {
    /// Source path (synthetic `builtin/...` paths denote embedded prelude files).
    pub path: PathBuf,
    /// Full source text.
    pub contents: String,
}

impl KSource {
    /// Creates a source buffer.
    #[must_use]
    pub fn new(path: impl Into<PathBuf>, contents: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            contents: contents.into(),
        }
    }
}

/// Where a [`KCompileRequest`] reads its sources from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KSourceSet {
    /// Load `main_file` and its `requires` closure from disk.
    Disk,
    /// Compile exactly these buffers (unresolved `requires` still search `include_dirs`).
    Memory(Vec<KSource>),
}

/// Frontend compilation request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KCompileRequest {
    /// Source origin.
    pub sources: KSourceSet,
    /// Entry `.k` file.
    pub main_file: PathBuf,
    /// Main semantic module.
    pub main_module: String,
    /// Optional syntax module.
    pub syntax_module: Option<String>,
    /// Directories searched for `requires`.
    pub include_dirs: Vec<PathBuf>,
    /// Emit standard textual KORE alongside the compiled bundle.
    pub emit_standard_kore: bool,
}

impl KCompileRequest {
    /// Returns this request with its sources replaced by in-memory `sources`.
    #[must_use]
    pub fn with_sources(&self, sources: Vec<KSource>) -> Self {
        Self {
            sources: KSourceSet::Memory(sources),
            ..self.clone()
        }
    }
}

/// Replacement of one rule sentence of a compiled workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KRulePatch {
    /// Dense sentence index in the compiled main module.
    pub sentence_index: u32,
    /// Replacement K rule source.
    pub replacement_source: String,
}

/// Result of [`KFrontend::patch_rules`].
pub enum KPatchOutcome {
    /// The patch was applied incrementally.
    Applied {
        /// Patched workspace.
        workspace: Arc<dyn KWorkspace>,
        /// Number of re-emitted sentences (patched rules plus refreshed siblings).
        reemitted_sentences: usize,
    },
    /// The patch must be replaced by a fresh compilation.
    FallbackRequired {
        /// Soundness reason reported by the frontend.
        reason: String,
    },
}

/// Kind of an outer K bubble.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KBubbleKind {
    /// `rule`.
    Rule,
    /// `claim`.
    Claim,
    /// `context` or `context alias`.
    Context,
    /// `configuration`.
    Configuration,
}

/// One outer K bubble of a source file, in source order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KRuleBubble {
    /// Position of the bubble among all bubbles of the source file.
    pub ordinal: usize,
    /// Declaring module.
    pub module: String,
    /// Bubble kind.
    pub kind: KBubbleKind,
    /// Rule label (`[label]:` prefix or `label(...)` attribute).
    pub label: Option<String>,
    /// Byte span of the bubble in the source text.
    pub span: Range<usize>,
}

/// Error reported across the frontend boundary.
#[derive(Debug)]
pub struct KFrontendError {
    /// Stable machine-readable error code.
    pub code: &'static str,
    /// Human-readable diagnostic.
    pub message: String,
    source: Option<Box<dyn Error + Send + Sync + 'static>>,
}

impl KFrontendError {
    /// Creates an error without an underlying cause.
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            source: None,
        }
    }

    /// Creates an error wrapping an underlying cause.
    #[must_use]
    pub fn with_source(
        code: &'static str,
        message: impl Into<String>,
        source: impl Error + Send + Sync + 'static,
    ) -> Self {
        Self {
            code,
            message: message.into(),
            source: Some(Box::new(source)),
        }
    }

    pub(crate) fn into_source(self) -> Option<Box<dyn Error + Send + Sync + 'static>> {
        self.source
    }
}

impl fmt::Display for KFrontendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl Error for KFrontendError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.source
            .as_deref()
            .map(|err| err as &(dyn Error + 'static))
    }
}

/// Compiled K definition.
pub trait KWorkspace: Send + Sync {
    /// Compiled KORE definition.
    fn definition(&self) -> &Definition;

    /// Canonical digest of [`Self::definition`].
    fn definition_digest(&self) -> ContentDigest;

    /// Dense sentence index of the first rule labelled `label`.
    fn sentence_index_for_label(&self, label: &str) -> Option<u32>;

    /// Downcasting hook used by the owning [`KFrontend`] to reject foreign workspaces.
    fn as_any(&self) -> &dyn Any;

    /// Textual KORE of [`Self::definition`].
    fn definition_kore(&self) -> String {
        self.definition().to_kore_string()
    }
}

/// Parser for programs written in a compiled syntax module.
pub trait KSyntaxParser: Send + Sync {
    /// Digest over the complete syntax grammar (tokens, productions, flags, attributes,
    /// priorities, associativity, and user lists).
    fn grammar_digest(&self) -> ContentDigest;

    /// Parses `text` as a `KoreDefinition` (`is_definition`) or `KorePattern` into KAST.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] when lexing, parsing, or KAST conversion fails.
    fn parse_to_kast(&self, text: &str, is_definition: bool) -> Result<KastTerm, KFrontendError>;
}

/// K frontend operations required by `kayo-check`.
pub trait KFrontend: Send + Sync {
    /// Compiles a K definition.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] when loading, parsing, or lowering fails.
    fn compile(
        &self,
        req: &KCompileRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Arc<dyn KWorkspace>, KFrontendError>;

    /// Applies rule patches to `base`, or reports why a fresh compilation is required.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] when `base` belongs to another frontend or a replacement rule
    /// does not parse or lower.
    fn patch_rules(
        &self,
        base: &dyn KWorkspace,
        patches: &[KRulePatch],
    ) -> Result<KPatchOutcome, KFrontendError>;

    /// Returns every outer bubble of `source` in source order.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] when the outer syntax of `source` does not parse.
    fn rule_bubbles(&self, source: &KSource) -> Result<Vec<KRuleBubble>, KFrontendError>;

    /// Builds a parser for `module` of `ws`.
    ///
    /// # Errors
    /// Returns [`KFrontendError`] with code [`SYNTAX_FALLBACK_UNAVAILABLE`] when the grammar or
    /// lexer cannot be built, and any other code when the built grammar is malformed.
    fn syntax_parser(
        &self,
        ws: &dyn KWorkspace,
        module: &str,
    ) -> Result<Arc<dyn KSyntaxParser>, KFrontendError>;

    /// Loads `req.main_file` and its `requires` closure without compiling it.
    ///
    /// The default implementation returns the buffers of [`KSourceSet::Memory`] and refuses
    /// [`KSourceSet::Disk`].
    ///
    /// # Errors
    /// Returns [`KFrontendError`] when a required file cannot be read.
    fn load_sources(&self, req: &KCompileRequest) -> Result<Vec<KSource>, KFrontendError> {
        match &req.sources {
            KSourceSet::Memory(sources) => Ok(sources.clone()),
            KSourceSet::Disk => Err(KFrontendError::new(
                "source-loading-unsupported",
                "this frontend cannot resolve a `requires` closure from disk",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
        let mut entries: Vec<PathBuf> = fs::read_dir(dir)
            .expect("read source directory")
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                rust_files(&path, out);
            } else if path.extension().is_some_and(|ext| ext == "rs") {
                out.push(path);
            }
        }
    }

    #[test]
    fn frontend_imports_confined() {
        let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let legacy = src.join("frontend").join("legacy.rs");
        let tracked_debt = [src.join("mutation.rs"), src.join("model.rs")];
        let mut files = Vec::new();
        rust_files(&src, &mut files);
        assert!(files.contains(&legacy), "frontend/legacy.rs must exist");
        let needle = ["kayo", "_k_", "frontend"].concat();
        let mut offenders = Vec::new();
        for file in files {
            if file == legacy || tracked_debt.contains(&file) {
                continue;
            }
            let text = fs::read_to_string(&file).expect("read source file");
            if text.contains(&needle) {
                offenders.push(file.display().to_string());
            }
        }
        assert!(
            offenders.is_empty(),
            "frontend crate imports must stay in frontend/legacy.rs: {offenders:?}"
        );
    }
}

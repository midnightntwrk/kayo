#![forbid(unsafe_code)]
//! Pure-Rust K frontend: outer K parser, dense bitset sort DAG, indexed grammar IR,
//! combined hybrid-DFA lexer, token-indexed arena Earley parser, parallel K-to-KORE lowering,
//! and incremental patching workspaces.

pub mod builtin;
mod digest_index;
pub mod earley;
pub mod grammar;
pub mod lexer;
pub mod lower;
pub mod outer;
pub mod sort_dag;
pub mod span;
pub mod workspace;

use std::path::PathBuf;

use kayo_bundle::{BundleManifest, TelemetrySink};
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub use builtin::{
    EMBEDDED_BUILTIN_NAMES, embedded_builtin, embedded_builtin_for_module, extract_literate_k,
    is_markdown_k_path, normalize_builtin_name,
};
pub use earley::{
    EarleyItem, PackedDerivation, PackedPair, ParseForest, ParseNode, ParseNodeId, ParseNodeKind,
    ParseTree, TreeNode, TreeNodeId, TreeNodeKind, disambiguate_forest, parse_str, parse_tokens,
    parse_tokens_to_forest,
};
pub use grammar::{
    Grammar, GrammarItem, PackedFilter, Production, ProductionFlags, ProductionId, TokenDef,
    TokenKindId, TokenPattern,
};
pub use lexer::{LexToken, Lexer, LexerCache};
pub use lower::{
    LoweredDefinition, LoweredSentence, RuleGlobalFlags, RuleKind, RuleRole,
    SourceFile, encode_kore_ident, encode_sort_name, encode_symbol_name, encode_variable_name,
    load_sources_from_disk, lower_modules_parallel, lower_modules_parallel_with_profile,
};
pub use outer::{
    Associativity, AssociativityDecl, BubbleKind, ImportDecl, LexicalDecl, OuterAttribute,
    OuterFile, OuterModule, OuterSentence, PriorityBlock, PriorityDecl, RequireDirective,
    RuleBubble, SortRef, SyntaxBody, SyntaxDecl, SyntaxItem, SyntaxProduction, parse_k_source,
    parse_outer_file,
};
pub use sort_dag::{SortDag, SortId};
pub use span::{NoSpan, SpanTracker, Spanned, TrackSpan};
pub use workspace::{CombinedLexer, CompiledWorkspace};

/// Options controlling frontend compilation of a K definition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompileOptions {
    /// Entry `.k` source file.
    pub main_file: PathBuf,
    /// Main semantic module name.
    pub main_module: String,
    /// Optional syntax module name.
    pub syntax_module: Option<String>,
    /// Additional include directories searched for `requires` directives.
    pub include_dirs: Vec<PathBuf>,
    /// Emit standard textual `definition.kore` alongside the binary bundle.
    pub emit_standard_kore: bool,
}

/// Target backend selecting which `[concrete]` / `[symbolic]` / `[haskell]` modules are visible.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum KBackend {
    /// Concrete (LLVM-style) backend: drops `[symbolic]` and `[haskell]` semantic modules.
    #[default]
    Concrete,
    /// Symbolic Haskell backend: drops `[concrete]` semantic modules.
    Haskell,
}

/// Reference-K compliance switches layered on top of [`CompileOptions`].
///
/// [`CompileProfile::default`] keeps the historical concrete-backend behavior of every switch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CompileProfile {
    /// Backend used for `[concrete]` / `[symbolic]` / `[haskell]` module filtering.
    pub backend: KBackend,
    /// Synthesize `configuration <k> $PGM:K </k>` when the definition declares none, and wrap
    /// cell-less rewrite rules in `<k> LHS => RHS ... </k>`.
    pub default_configuration: bool,
    /// Emit `functional`, no-confusion, and no-junk axioms for emitted symbol declarations.
    pub constructor_axioms: bool,
}

impl CompileProfile {
    /// Profile matching Reference K `kompile --backend haskell` output conventions.
    #[must_use]
    pub const fn reference_haskell() -> Self {
        Self {
            backend: KBackend::Haskell,
            default_configuration: true,
            constructor_axioms: true,
        }
    }
}

/// Targeted replacement of one rule body inside a compiled workspace.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulePatch {
    /// Dense sentence index to patch.
    pub sentence_index: u32,
    /// Replacement K source text for the rule.
    pub replacement_source: String,
}

/// Sound reason why an incremental rule patch must fall back to full recompilation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PatchFallbackReason {
    /// Edit modified declarations, sorts, syntax productions, or module imports.
    DeclarationChanged,
    /// Edit touched a macro, initializer, or configuration template.
    MacroOrInitializerChanged,
    /// Edit altered global attributes (`comm`, `ceil`, `simplification`, `smt-lemma`, etc.).
    GlobalAttributeChanged,
    /// Edit withdrew `total`, `functional`, or `injective` on a symbol requiring re-binding.
    SymbolPropertyWithdrawn,
}

/// Outcome of applying a rule patch batch to a compiled workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatchOutcome {
    /// Patch applied incrementally without full recompilation.
    Applied {
        /// Number of sentences re-emitted (including sibling `[owise]` rules).
        reemitted_sentences: usize,
    },
    /// Patch safely fell back to full compilation for a documented soundness reason.
    FallbackRequired(PatchFallbackReason),
}

/// Errors produced during frontend lexing, parsing, or lowering.
#[derive(Debug, Error)]
pub enum FrontendError {
    /// Underlying filesystem error while loading `.k` sources.
    #[error("frontend I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// Parse error in K source input.
    #[error("frontend parse error: {0}")]
    Parse(String),
    /// Lowering or semantic validation error.
    #[error("frontend lowering error: {0}")]
    Lowering(String),
    /// Underlying bundle serialization error.
    #[error("bundle error: {0}")]
    Bundle(#[from] kayo_bundle::BundleError),
}

/// Compiled workspace contract shared across compilation, mutation patching, and bundling.
pub trait FrontendWorkspace: Send + Sync {
    /// Returns the manifest describing the compiled workspace.
    fn manifest(&self) -> &BundleManifest;

    /// Applies one or more rule edits incrementally, or reports why full compilation is required.
    ///
    /// # Errors
    /// Returns an error if parsing or lowering the replacement rule text fails.
    fn patch_rules(
        &self,
        patches: &[RulePatch],
        telemetry: &dyn TelemetrySink,
    ) -> Result<PatchOutcome, FrontendError>;
}

#[cfg(test)]
mod tests {
    use super::{PatchFallbackReason, PatchOutcome};

    #[test]
    fn patch_outcome_distinguishes_incremental_and_fallback() {
        let applied = PatchOutcome::Applied {
            reemitted_sentences: 3,
        };
        let fallback = PatchOutcome::FallbackRequired(PatchFallbackReason::SymbolPropertyWithdrawn);
        assert_ne!(applied, fallback);
    }
}

//! Fused parallel K-to-KORE lowering on the shared `kayo_par` pool.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::bundle::{
    ColdProvenanceTable, CompiledBundle, NodeOrigin, SentenceProvenance, StageTimer, TelemetrySink,
};
use kayo_hooks::{HookId, lookup_hook};
use kayo_kore::{
    Attributes, ContentDigest, Definition, Identifier, Module, Pattern, Sentence, Sort, Span,
    Variable, digest_bytes, validate_definition,
};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

use crate::builtin::{
    EMBEDDED_BUILTIN_NAMES, embedded_builtin, embedded_builtin_for_module, normalize_builtin_name,
};
use crate::earley::{
    PackedDerivation, ParseForest, ParseNodeId, ParseNodeKind, ParseTree, TreeNode, TreeNodeId,
    TreeNodeKind, parse_tokens_to_forest,
};
use crate::grammar::{Grammar, GrammarItem, ProductionId, TokenPattern};
use crate::lexer::{LexToken, Lexer, LexerCache};
use crate::outer::{
    Associativity, BubbleKind, OuterAttribute, OuterFile, OuterModule, OuterSentence,
    PriorityBlock, RuleBubble, SortRef, SyntaxBody, SyntaxDecl, SyntaxItem, SyntaxProduction,
    parse_k_source,
};
use crate::sort_dag::{SortDag, SortId};
use crate::span::NoSpan;
use crate::{CompileOptions, CompileProfile, FrontendError, KBackend};

const RULE_GRAMMAR_MODULE: &str = "$KAYO-RULE-GRAMMAR";
const RULE_ROOT_SORT: &str = "$KRuleRoot";
const VAR_NAME_SORT: &str = "$KVarName";
const TYPED_VAR_LABEL_PREFIX: &str = "$kvar_typed:";
const UNTYPED_VAR_LABEL: &str = "$kvar_untyped";
const RULE_ROOT_LABEL: &str = "$krule_root";
const CELL_LABEL_PREFIX: &str = "$kcell:";
const ITE_LABEL_PREFIX: &str = "$kite:";
const LIST_NIL_LABEL_PREFIX: &str = "$klist_nil:";
const LIST_CONS_LABEL_PREFIX: &str = "$klist_cons:";
const BACKTICK_LABEL_PREFIX: &str = "$kbacktick:";
const HASH_TOKEN_LABEL_PREFIX: &str = "$ktoken:";
const CAST_EXACT_LABEL_PREFIX: &str = "$kcast_exact:";
const PROJ_BRACE_LABEL_PREFIX: &str = "$kproj_brace:";
const PARAM_INST_ATTR: &str = "$kparam_inst";
const PARAM_SYNTAX_MODULE: &str = "$KAYO-PARAM-SYNTAX";
const CONTAINER_LABEL_PREFIX: &str = "$kcontainer:";
const CELLBAG_ITEM_PREFIX: &str = "$kcellbag_item:";
const CELLBAG_DOTS_PREFIX: &str = "$kcellbag_dots:";
const CELLBAG_SEQ_PREFIX: &str = "$kcellbag_seq:";
const KREWRITE_LABEL_PREFIX: &str = "$krewrite:";

/// An in-memory `.k` source buffer paired with its logical or filesystem path.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceFile {
    /// Logical or filesystem path used for `requires` resolution and provenance tables.
    pub path: PathBuf,
    /// UTF-8 K source text.
    pub contents: String,
}

impl SourceFile {
    /// Creates a new in-memory [`SourceFile`].
    #[must_use]
    pub fn new(path: impl Into<PathBuf>, contents: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            contents: contents.into(),
        }
    }
}

/// Semantic classification of a lowered K rule or sentence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RuleKind {
    /// State transition rewrite rule (`\rewrites`).
    Rewrite,
    /// Equational function definition (`\implies(..., \equals(f(X...), rhs))`).
    FunctionEquation,
    /// Macro expansion rule (`[macro]` or `[macro-rec]`).
    Macro,
    /// Configuration template or cell initializer (`configuration` or `[initializer]`).
    Initializer,
    /// Evaluation context (`context` or `context alias`).
    Context,
    /// Verification claim (`claim`).
    Claim,
}

/// Single source of truth for how a lowered sentence participates in `[owise]` semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RuleRole {
    /// Ordinary `\rewrites` transition.
    Rewrite,
    /// Executable function equation; `owise` marks the fallback equation.
    Equation {
        /// `true` when the equation carries `[owise]`.
        owise: bool,
    },
    /// `[anywhere]` equation competing with ordinary equations of the same head.
    Anywhere,
    /// `[simplification]` lemma, never an `[owise]` competitor.
    Simplification,
    /// `[non-executable]` equation, never an `[owise]` competitor.
    NonExecutable,
    /// Configuration template or `[initializer]` rule.
    Initializer,
    /// Verification claim.
    Claim,
    /// Macro expansion rule.
    Macro,
    /// Evaluation context.
    Context,
}

impl RuleRole {
    /// Derives the role from a [`RuleKind`] and the rule's attribute flags.
    #[must_use]
    pub const fn classify(kind: RuleKind, flags: RuleGlobalFlags) -> Self {
        match kind {
            RuleKind::Rewrite => Self::Rewrite,
            RuleKind::Macro => Self::Macro,
            RuleKind::Initializer => Self::Initializer,
            RuleKind::Context => Self::Context,
            RuleKind::Claim => Self::Claim,
            RuleKind::FunctionEquation => {
                if flags.is_simplification() {
                    Self::Simplification
                } else if flags.is_non_executable() {
                    Self::NonExecutable
                } else if flags.is_anywhere() {
                    Self::Anywhere
                } else {
                    Self::Equation {
                        owise: flags.is_owise(),
                    }
                }
            }
        }
    }

    /// Returns `true` when this equation must be negated in sibling `[owise]` premises.
    #[must_use]
    pub const fn is_owise_competitor(self) -> bool {
        matches!(self, Self::Equation { owise: false } | Self::Anywhere)
    }

    /// Returns `true` for the `[owise]` fallback equation itself.
    #[must_use]
    pub const fn is_owise_fallback(self) -> bool {
        matches!(self, Self::Equation { owise: true })
    }
}

/// Compact bitmask tracking rule attributes with global compilation or soundness impact.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RuleGlobalFlags(u32);

impl RuleGlobalFlags {
    /// Commutativity attribute (`[comm]`).
    pub const COMM: u32 = 1 << 0;
    /// Definedness / ceiling axiom attribute (`[ceil]`).
    pub const CEIL: u32 = 1 << 1;
    /// Simplification rule attribute (`[simplification]`).
    pub const SIMPLIFICATION: u32 = 1 << 2;
    /// SMT lemma attribute (`[smt-lemma]`).
    pub const SMT_LEMMA: u32 = 1 << 3;
    /// Total symbol property (`[total]`).
    pub const TOTAL: u32 = 1 << 4;
    /// Functional symbol property (`[functional]`).
    pub const FUNCTIONAL: u32 = 1 << 5;
    /// Injective symbol property (`[injective]`).
    pub const INJECTIVE: u32 = 1 << 6;
    /// Macro expansion attribute (`[macro]`).
    pub const MACRO: u32 = 1 << 7;
    /// Recursive macro expansion attribute (`[macro-rec]`).
    pub const MACRO_REC: u32 = 1 << 8;
    /// Anywhere equation attribute (`[anywhere]`).
    pub const ANYWHERE: u32 = 1 << 9;
    /// Configuration-dependent attribute (`[withConfig]` or `#withConfig`).
    pub const WITH_CONFIG: u32 = 1 << 10;
    /// Initializer rule attribute (`[initializer]`).
    pub const INITIALIZER: u32 = 1 << 11;
    /// Otherwise / fallback equation attribute (`[owise]`).
    pub const OWISE: u32 = 1 << 12;
    /// Explicit partiality or withdrawn property marker (`[partial]`, `[non-total]`, etc.).
    pub const WITHDRAWN_PROPERTY_MARKER: u32 = 1 << 13;
    /// Non-executable equation attribute (`[non-executable]`).
    pub const NON_EXECUTABLE: u32 = 1 << 14;

    /// Returns `true` if `[non-executable]` is set.
    #[must_use]
    pub const fn is_non_executable(self) -> bool {
        self.contains(Self::NON_EXECUTABLE)
    }

    /// Returns an empty flag set.
    #[must_use]
    pub const fn empty() -> Self {
        Self(0)
    }

    /// Sets `bit` in this flag mask.
    pub fn set(&mut self, bit: u32) {
        self.0 |= bit;
    }

    /// Returns `true` when `bit` is set.
    #[must_use]
    pub const fn contains(self, bit: u32) -> bool {
        (self.0 & bit) != 0
    }

    /// Extracts [`RuleGlobalFlags`] from outer attributes and raw rule body content.
    #[must_use]
    pub fn from_attributes_and_text(attributes: &[OuterAttribute], raw_text: &str) -> Self {
        let mut flags = Self::empty();
        for attr in attributes {
            match attr.key.as_str() {
                "comm" => flags.set(Self::COMM),
                "ceil" => flags.set(Self::CEIL),
                "simplification" => flags.set(Self::SIMPLIFICATION),
                "smt-lemma" => flags.set(Self::SMT_LEMMA),
                "total" => flags.set(Self::TOTAL),
                "functional" => flags.set(Self::FUNCTIONAL),
                "injective" => flags.set(Self::INJECTIVE),
                "macro" => flags.set(Self::MACRO),
                "macro-rec" => flags.set(Self::MACRO_REC),
                "anywhere" => flags.set(Self::ANYWHERE),
                "withConfig" | "#withConfig" => flags.set(Self::WITH_CONFIG),
                "initializer" => flags.set(Self::INITIALIZER),
                "owise" => flags.set(Self::OWISE),
                "non-executable" => flags.set(Self::NON_EXECUTABLE),
                "partial" | "non-total" | "non-functional" | "non-injective" => {
                    flags.set(Self::WITHDRAWN_PROPERTY_MARKER);
                }
                _ => {}
            }
        }
        if contains_identifier_outside_strings(raw_text, "#withConfig") {
            flags.set(Self::WITH_CONFIG);
        }
        flags
    }

    /// Returns `true` if `[comm]` is set.
    #[must_use]
    pub const fn is_comm(self) -> bool {
        self.contains(Self::COMM)
    }

    /// Returns `true` if `[ceil]` is set.
    #[must_use]
    pub const fn is_ceil(self) -> bool {
        self.contains(Self::CEIL)
    }

    /// Returns `true` if `[simplification]` is set.
    #[must_use]
    pub const fn is_simplification(self) -> bool {
        self.contains(Self::SIMPLIFICATION)
    }

    /// Returns `true` if `[smt-lemma]` is set.
    #[must_use]
    pub const fn is_smt_lemma(self) -> bool {
        self.contains(Self::SMT_LEMMA)
    }

    /// Returns `true` if `[total]` is set.
    #[must_use]
    pub const fn is_total(self) -> bool {
        self.contains(Self::TOTAL)
    }

    /// Returns `true` if `[functional]` is set.
    #[must_use]
    pub const fn is_functional(self) -> bool {
        self.contains(Self::FUNCTIONAL)
    }

    /// Returns `true` if `[injective]` is set.
    #[must_use]
    pub const fn is_injective(self) -> bool {
        self.contains(Self::INJECTIVE)
    }

    /// Returns `true` if `[macro]` is set.
    #[must_use]
    pub const fn is_macro(self) -> bool {
        self.contains(Self::MACRO)
    }

    /// Returns `true` if `[macro-rec]` is set.
    #[must_use]
    pub const fn is_macro_rec(self) -> bool {
        self.contains(Self::MACRO_REC)
    }

    /// Returns `true` if `[anywhere]` is set.
    #[must_use]
    pub const fn is_anywhere(self) -> bool {
        self.contains(Self::ANYWHERE)
    }

    /// Returns `true` if `[withConfig]` or `#withConfig` is present.
    #[must_use]
    pub const fn is_with_config(self) -> bool {
        self.contains(Self::WITH_CONFIG)
    }

    /// Returns `true` if `[initializer]` is set.
    #[must_use]
    pub const fn is_initializer(self) -> bool {
        self.contains(Self::INITIALIZER)
    }

    /// Returns `true` if `[owise]` is set.
    #[must_use]
    pub const fn is_owise(self) -> bool {
        self.contains(Self::OWISE)
    }

    /// Returns `true` when any macro or initializer attribute is active.
    #[must_use]
    pub const fn has_macro_or_initializer(self) -> bool {
        self.is_macro() || self.is_macro_rec() || self.is_initializer()
    }

    /// Returns `true` when any global-impact attribute (`comm`, `ceil`, `simplification`,
    /// `smt-lemma`, `anywhere`, `withConfig`) is active.
    #[must_use]
    pub const fn has_global_impact(self) -> bool {
        self.is_comm()
            || self.is_ceil()
            || self.is_simplification()
            || self.is_smt_lemma()
            || self.is_anywhere()
            || self.is_with_config()
    }

    /// Returns `true` when transitioning from `original` to `replacement` withdraws `total`,
    /// `functional`, or `injective`, or attaches an explicit withdrawal marker.
    #[must_use]
    pub const fn withdraws_symbol_property(original: Self, replacement: Self) -> bool {
        (original.is_total() && !replacement.is_total())
            || (original.is_functional() && !replacement.is_functional())
            || (original.is_injective() && !replacement.is_injective())
            || replacement.contains(Self::WITHDRAWN_PROPERTY_MARKER)
    }
}

/// Lowered KORE sentence paired with provenance and incremental patching metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredSentence {
    /// Emitted KORE sentence (`Axiom` or `Claim`).
    pub sentence: Sentence,
    /// Hot-path provenance linking this sentence back to its source span and label.
    pub provenance: SentenceProvenance,
    /// Semantic classification of the originating rule.
    pub kind: RuleKind,
    /// `true` when this sentence carries `[owise]`.
    pub is_otherwise: bool,
    /// KORE head symbol name when this sentence is a function equation.
    pub head_symbol: Option<String>,
    /// Global-impact and symbol-property attributes carried by this rule.
    pub global_attributes: RuleGlobalFlags,
}

/// Complete output of [`lower_modules_parallel`], ready for bundling or wrapping in a workspace.
#[derive(Clone, Debug)]
pub struct LoweredDefinition {
    /// Augmented rule-parsing grammar sharing user productions and variable syntax.
    pub grammar: Grammar,
    /// Compiled multi-pattern hybrid DFA lexer for [`Self::grammar`].
    pub lexer: Lexer,
    /// Clean user subsort DAG without synthetic parsing helper sorts.
    pub sort_dag: SortDag,
    /// Finalized hot compiled bundle with canonical BLAKE3 digests.
    pub bundle: CompiledBundle,
    /// Lazy cold provenance table recording source files and per-sentence origins.
    pub cold_provenance: ColdProvenanceTable,
    /// Lowered rule/claim sentences in deterministic source order.
    pub lowered_sentences: Vec<LoweredSentence>,
    /// Map from KORE function head symbol name to dense sentence indices of `[owise]` rules.
    pub owise_siblings_by_head: FxHashMap<String, Vec<u32>>,
    /// Visible outer modules in resolution order.
    pub outer_modules: Vec<OuterModule>,
    pub(crate) lowering_context: LoweringContext,
    pub(crate) rule_records: Vec<RuleLoweringRecord>,
    pub(crate) competitors_by_head: FxHashMap<String, Vec<usize>>,
    pub(crate) sentence_to_rule: FxHashMap<u32, usize>,
    pub(crate) main_module_index: usize,
    pub(crate) module_grammars: ModuleGrammarViews,
}

#[derive(Clone, Debug)]
pub(crate) struct SymbolInfo {
    pub(crate) kore_name: String,
    pub(crate) sort_args: Vec<Sort>,
    pub(crate) arg_sorts: Vec<Sort>,
    pub(crate) result_sort: Sort,
    pub(crate) result_sort_id: SortId,
    pub(crate) is_function: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct LoweredUserList {
    pub(crate) list_sort: SortId,
    pub(crate) elem_sort: SortId,
    pub(crate) cons_kore_name: String,
    pub(crate) nil_kore_name: String,
}

#[derive(Clone, Debug)]
pub(crate) struct ConfigCell {
    pub(crate) name: String,
    pub(crate) sort_name: String,
    pub(crate) kind: ConfigCellKind,
    pub(crate) has_config_var: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum ConfigCellKind {
    Container { children: Vec<ConfigCell> },
    Leaf {
        init_expr: String,
        content_sort_name: String,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct ConfigCellMeta {
    pub(crate) sort_name: String,
    pub(crate) content_sort_name: Option<String>,
    pub(crate) children: Vec<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct ConfigTree {
    pub(crate) root: ConfigCell,
    pub(crate) cells_by_name: FxHashMap<String, ConfigCellMeta>,
    pub(crate) ordered_cells: Vec<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct SourceLocationTable {
    path: String,
    line_starts: Vec<u32>,
}

impl SourceLocationTable {
    fn from_source(path: String, contents: &str) -> Self {
        let mut line_starts = vec![0_u32];
        for (idx, &b) in contents.as_bytes().iter().enumerate() {
            if b == b'\n'
                && let Ok(next) = u32::try_from(idx + 1)
            {
                line_starts.push(next);
            }
        }
        Self { path, line_starts }
    }

    fn format_location(&self, offset: u32) -> String {
        let line = self.line_starts.partition_point(|&start| start <= offset);
        format!("{}:{line}", self.path)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LoweringContext {
    pub(crate) rule_root_sort: SortId,
    pub(crate) bool_sort: Option<SortId>,
    pub(crate) prod_symbols: FxHashMap<ProductionId, SymbolInfo>,
    pub(crate) symbols_by_kore_name: FxHashMap<String, SymbolInfo>,
    pub(crate) user_lists_by_sort: FxHashMap<SortId, LoweredUserList>,
    pub(crate) config_tree: Option<ConfigTree>,
    pub(crate) sort_synonyms: FxHashMap<String, String>,
    pub(crate) user_sorts: FxHashSet<String>,
    pub(crate) referenced_backticks: FxHashSet<String>,
    pub(crate) source_locations: Vec<SourceLocationTable>,
    pub(crate) profile: CompileProfile,
}

#[derive(Clone, Debug)]
pub(crate) struct FunctionEquationParts {
    pub(crate) head_symbol: String,
    pub(crate) sort_args: Vec<Sort>,
    pub(crate) arg_sorts: Vec<Sort>,
    pub(crate) result_sort: Sort,
    pub(crate) arg_patterns: Vec<Pattern>,
    pub(crate) rhs: Pattern,
    pub(crate) requires: Option<Pattern>,
    pub(crate) ensures: Option<Pattern>,
    pub(crate) direct: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum LoweredBodyData {
    FunctionEquation(FunctionEquationParts),
    Rewrite {
        sort: Sort,
        lhs: Pattern,
        rhs: Pattern,
        requires: Option<Pattern>,
        ensures: Option<Pattern>,
    },
    Macro {
        sort: Sort,
        lhs: Pattern,
        rhs: Pattern,
    },
    Claim {
        sort: Sort,
        lhs: Pattern,
        rhs: Pattern,
        requires: Option<Pattern>,
        ensures: Option<Pattern>,
        all_path: bool,
    },
    OpaqueAxiom {
        pattern: Pattern,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct RuleLoweringRecord {
    pub(crate) sentence_index: u32,
    pub(crate) file_index: u32,
    pub(crate) span: Span,
    pub(crate) label: Option<String>,
    pub(crate) bubble_kind: BubbleKind,
    pub(crate) kind: RuleKind,
    pub(crate) role: RuleRole,
    pub(crate) grammar_slot: u32,
    pub(crate) is_otherwise: bool,
    pub(crate) head_symbol: Option<String>,
    pub(crate) global_attributes: RuleGlobalFlags,
    pub(crate) has_hash_fun: bool,
    pub(crate) kore_attributes: Attributes,
    pub(crate) body: LoweredBodyData,
    pub(crate) extra_decls: Vec<Sentence>,
    pub(crate) extra_axioms: Vec<Sentence>,
}

struct BubbleWorkItem {
    file_index: u32,
    module_slot: usize,
    grammar_slot: u32,
    bubble: RuleBubble,
}

struct ParsedSourceFile {
    file_index: u32,
    path_key: String,
    digest: ContentDigest,
    location_table: SourceLocationTable,
    outer: OuterFile,
}

#[derive(Clone)]
struct IndexedModule {
    file_index: u32,
    module: OuterModule,
}

#[derive(Clone, Default)]
struct SortDeclMeta {
    hook: Option<String>,
    attributes: Vec<OuterAttribute>,
}

struct DeclarationBuild {
    grammar: Grammar,
    lexer: Lexer,
    sort_dag: SortDag,
    context: LoweringContext,
    decl_sentences: Vec<Sentence>,
    used_hooks: Vec<HookId>,
}

enum DiskSourceEntry {
    Disk(PathBuf),
    Builtin(&'static str, &'static str),
}

/// Loads `options.main_file` and its transitive `requires` closure from disk in deterministic order.
///
/// Resolves each `requires` path on disk (relative to the requiring file or `options.include_dirs`)
/// before falling back to the embedded standard K builtin prelude sources.
///
/// # Errors
/// Returns [`FrontendError::Io`] or [`FrontendError::Parse`] if a required file cannot be read or
/// contains invalid outer K syntax.
pub fn load_sources_from_disk(options: &CompileOptions) -> Result<Vec<SourceFile>, FrontendError> {
    let mut visited_paths: FxHashSet<PathBuf> = FxHashSet::default();
    let mut visited_builtins: FxHashSet<&'static str> = FxHashSet::default();
    let mut loaded: Vec<SourceFile> = Vec::new();
    let mut queue: VecDeque<DiskSourceEntry> = VecDeque::new();

    let entry = normalize_path(&options.main_file);
    visited_paths.insert(entry.clone());
    queue.push_back(DiskSourceEntry::Disk(entry));

    while let Some(item) = queue.pop_front() {
        let (path, contents, parent) = match item {
            DiskSourceEntry::Disk(path) => {
                let contents = fs::read_to_string(&path)?;
                let parent = path.parent().map(Path::to_path_buf);
                (path, contents, parent)
            }
            DiskSourceEntry::Builtin(canonical, text) => {
                (PathBuf::from(canonical), text.to_owned(), None)
            }
        };

        let path_display = path.to_string_lossy();
        let outer = parse_k_source(&path_display, &contents)?;
        for req in &outer.requires {
            match resolve_disk_require_path(&req.path, parent.as_deref(), &options.include_dirs) {
                Ok(resolved) => {
                    if visited_paths.insert(resolved.clone()) {
                        queue.push_back(DiskSourceEntry::Disk(resolved));
                    }
                }
                Err(io_err) => {
                    let Some((canonical, text)) = embedded_builtin(&req.path) else {
                        return Err(io_err);
                    };
                    if visited_builtins.insert(canonical) {
                        queue.push_back(DiskSourceEntry::Builtin(canonical, text));
                    }
                }
            }
        }
        loaded.push(SourceFile { path, contents });
    }

    Ok(loaded)
}

/// Runs the fused parallel K-to-KORE lowering pipeline over in-memory [`SourceFile`]s.
///
/// Resolves `requires` directives (matching provided `sources` first, then `options.include_dirs`),
/// resolves the module import closure rooted at `options.main_module`, builds the indexed grammar
/// and hybrid-DFA lexer, lowers all rule bubbles in parallel with deterministic index order on the
/// persistent 64 MiB Rayon pool, synthesizes standard KORE `[owise]` negated competitor premises,
/// and builds a complete [`CompiledBundle`] and [`ColdProvenanceTable`].
///
/// # Errors
/// Returns [`FrontendError::Parse`], [`FrontendError::Lowering`], [`FrontendError::Io`], or
/// [`FrontendError::Bundle`] if any stage fails.
pub fn lower_modules_parallel(
    sources: &[SourceFile],
    options: &CompileOptions,
    telemetry: &dyn TelemetrySink,
) -> Result<LoweredDefinition, FrontendError> {
    lower_modules_parallel_with_profile(sources, options, CompileProfile::default(), telemetry)
}

/// Runs [`lower_modules_parallel`] under an explicit Reference-K compliance [`CompileProfile`].
///
/// # Errors
/// Returns [`FrontendError::Parse`], [`FrontendError::Lowering`], [`FrontendError::Io`], or
/// [`FrontendError::Bundle`] if any stage fails.
pub fn lower_modules_parallel_with_profile(
    sources: &[SourceFile],
    options: &CompileOptions,
    profile: CompileProfile,
    telemetry: &dyn TelemetrySink,
) -> Result<LoweredDefinition, FrontendError> {
    let parsed_sources = parse_and_resolve_sources(sources, options, profile, telemetry)?;

    let mut cold_provenance = ColdProvenanceTable::new();
    let mut source_digests = Vec::with_capacity(parsed_sources.len());
    let mut source_locations = Vec::with_capacity(parsed_sources.len());
    let mut all_modules = Vec::new();
    let mut module_origins: FxHashMap<String, String> = FxHashMap::default();
    for src in parsed_sources {
        let interned = cold_provenance.intern_file(src.path_key.clone())?;
        debug_assert_eq!(interned, src.file_index);
        for module in &src.outer.modules {
            if let Some(previous) =
                module_origins.insert(module.name.clone(), src.path_key.clone())
            {
                return Err(FrontendError::Lowering(format!(
                    "duplicate module `{}` declared in `{previous}` and `{}`",
                    module.name, src.path_key
                )));
            }
        }
        source_digests.push((src.path_key, src.digest));
        source_locations.push(src.location_table);
        for module in src.outer.modules {
            all_modules.push(IndexedModule {
                file_index: src.file_index,
                module,
            });
        }
    }

    let visible = collect_visible_outer_modules(&all_modules, &options.main_module, profile)?;
    let syntax_modules = if let Some(syn_name) = &options.syntax_module {
        if all_modules.iter().any(|m| m.module.name == *syn_name) {
            collect_visible_outer_modules(&all_modules, syn_name, profile)?
        } else {
            visible.clone()
        }
    } else {
        visible.clone()
    };
    let rule_grammar_kernel = collect_rule_grammar_kernel_modules(&all_modules, profile.backend);
    drop(all_modules);

    let mut bubbles = collect_rule_bubbles(&visible);
    let decl_build = {
        let _timer = StageTimer::start(telemetry, "frontend.build_grammar")
            .with_count(u64::try_from(visible.len()).unwrap_or(u64::MAX));
        build_declarations_and_grammar(
            &visible,
            &syntax_modules,
            &bubbles,
            source_locations,
            profile,
        )?
    };
    drop(syntax_modules);
    let module_grammars = assign_module_grammar_views(
        &visible,
        &rule_grammar_kernel,
        &mut bubbles,
        &decl_build.grammar,
    )?;

    let base_sentence_index = u32::try_from(decl_build.decl_sentences.len())
        .map_err(|_| FrontendError::Lowering("declaration count exceeds u32::MAX".to_owned()))?;

    let records = {
        let _timer = StageTimer::start(telemetry, "frontend.lower_rules")
            .with_count(u64::try_from(bubbles.len()).unwrap_or(u64::MAX));
        lower_bubbles_in_parallel(
            &bubbles,
            base_sentence_index,
            &decl_build.grammar,
            &module_grammars,
            &decl_build.lexer,
            &decl_build.context,
        )?
    };
    drop(bubbles);

    let _bundle_timer = StageTimer::start(telemetry, "frontend.finalize_bundle")
        .with_count(u64::try_from(records.len()).unwrap_or(u64::MAX));

    finalize_lowered_definition(
        &options.main_module,
        *decl_build,
        records,
        cold_provenance,
        source_digests,
        visible,
        module_grammars,
    )
}

#[expect(
    clippy::large_stack_frames,
    reason = "runs on the 64 MiB frontend worker stack and returns LoweredDefinition"
)]
fn finalize_lowered_definition(
    main_module: &str,
    decl_build: DeclarationBuild,
    mut records: Vec<RuleLoweringRecord>,
    mut cold_provenance: ColdProvenanceTable,
    source_digests: Vec<(String, ContentDigest)>,
    visible: Vec<IndexedModule>,
    module_grammars: ModuleGrammarViews,
) -> Result<LoweredDefinition, FrontendError> {
    let mut extra_decls = Vec::new();
    let mut extra_axioms = Vec::new();
    for record in &mut records {
        extra_decls.append(&mut record.extra_decls);
        extra_axioms.append(&mut record.extra_axioms);
    }

    let mut main_sentences = decl_build.decl_sentences;
    if !extra_decls.is_empty() {
        main_sentences.extend(extra_decls);
        let base_idx = u32::try_from(main_sentences.len()).map_err(|_| {
            FrontendError::Lowering("declaration count exceeds u32::MAX".to_owned())
        })?;
        for (idx, record) in records.iter_mut().enumerate() {
            let offset = u32::try_from(idx).map_err(|_| {
                FrontendError::Lowering("rule count exceeds u32::MAX".to_owned())
            })?;
            record.sentence_index = base_idx + offset;
        }
    }

    let competitors_by_head = build_competitors_by_head(&records);
    let owise_siblings_by_head = build_owise_siblings_by_head(&records);

    main_sentences.reserve(records.len() + extra_axioms.len());
    let mut lowered_sentences = Vec::with_capacity(records.len());
    let mut sentence_provenance = Vec::with_capacity(records.len());
    let mut sentence_to_rule = FxHashMap::default();

    for (rule_idx, record) in records.iter().enumerate() {
        let sentence = emit_sentence_for_record(rule_idx, &records, &competitors_by_head);
        let prov = SentenceProvenance {
            sentence_index: record.sentence_index,
            file_index: record.file_index,
            span: record.span,
            label: record.label.clone(),
        };
        cold_provenance.push_node_origin(NodeOrigin {
            sentence_index: record.sentence_index,
            node_index: 0,
            file_index: record.file_index,
            span: record.span,
            macro_trace_index: None,
        });
        sentence_provenance.push(prov.clone());
        lowered_sentences.push(LoweredSentence {
            sentence: sentence.clone(),
            provenance: prov,
            kind: record.kind,
            is_otherwise: record.is_otherwise,
            head_symbol: record.head_symbol.clone(),
            global_attributes: record.global_attributes,
        });
        sentence_to_rule.insert(record.sentence_index, rule_idx);
        main_sentences.push(sentence);
    }

    main_sentences.extend(extra_axioms);
    records.shrink_to_fit();

    let mut modules = standard_kore_prelude_modules();
    let main_module_index = modules.len();
    modules.push(Module {
        name: Identifier::new(encode_module_name(main_module)),
        sentences: main_sentences,
        attributes: Attributes::new(),
    });

    let def_attributes = if decl_build.context.config_tree.is_some() {
        Attributes(vec![attr_symbol(
            "topCellInitializer",
            "LblinitGeneratedTopCell",
        )])
    } else {
        Attributes::new()
    };
    let definition = Definition {
        attributes: def_attributes,
        modules,
    };
    validate_emitted_definition(&definition)?;

    let bundle = CompiledBundle::build(
        main_module,
        definition,
        decl_build.used_hooks,
        sentence_provenance,
        source_digests,
    )?;

    let outer_modules = visible.into_iter().map(|m| m.module).collect();

    Ok(LoweredDefinition {
        grammar: decl_build.grammar,
        lexer: decl_build.lexer,
        sort_dag: decl_build.sort_dag,
        bundle,
        cold_provenance,
        lowered_sentences,
        owise_siblings_by_head,
        outer_modules,
        lowering_context: decl_build.context,
        rule_records: records,
        competitors_by_head,
        sentence_to_rule,
        main_module_index,
        module_grammars,
    })
}

#[inline(never)]
fn validate_emitted_definition(definition: &Definition) -> Result<(), FrontendError> {
    validate_definition(definition).map_err(|err| {
        FrontendError::Lowering(format!("emitted KORE definition failed validation: {err}"))
    })
}

fn parse_and_resolve_sources(
    sources: &[SourceFile],
    options: &CompileOptions,
    profile: CompileProfile,
    telemetry: &dyn TelemetrySink,
) -> Result<Vec<ParsedSourceFile>, FrontendError> {
    let _timer = StageTimer::start(telemetry, "frontend.parse_outer")
        .with_count(u64::try_from(sources.len()).unwrap_or(u64::MAX));

    let mut expanded: Vec<SourceFile> = sources.to_vec();
    let mut known_paths: FxHashSet<PathBuf> = expanded
        .iter()
        .map(|s| normalize_path(&s.path))
        .collect();
    let mut known_names: FxHashSet<String> = expanded
        .iter()
        .filter_map(|s| s.path.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    let mut loaded_builtins: FxHashSet<&'static str> = FxHashSet::default();
    for src in &expanded {
        if let Some(fname) = src.path.file_name()
            && let Some((canonical, _)) = embedded_builtin(fname.to_string_lossy().as_ref())
        {
            loaded_builtins.insert(canonical);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let initial_parsed: Vec<Result<OuterFile, FrontendError>> = if expanded.len() > 1 {
        kayo_par::install(|| {
            expanded
                .par_iter()
                .map(|src| parse_k_source(&src.path.to_string_lossy(), &src.contents))
                .collect()
        })
    } else {
        expanded
            .iter()
            .map(|src| parse_k_source(&src.path.to_string_lossy(), &src.contents))
            .collect()
    };
    #[cfg(target_arch = "wasm32")]
    let initial_parsed: Vec<Result<OuterFile, FrontendError>> = expanded
        .iter()
        .map(|src| parse_k_source(&src.path.to_string_lossy(), &src.contents))
        .collect();

    let mut outers: Vec<OuterFile> = Vec::with_capacity(initial_parsed.len());
    for res in initial_parsed {
        outers.push(res?);
    }

    let mut cursor = 0_usize;
    drain_requires_closure(
        &mut cursor,
        &mut expanded,
        &mut outers,
        &mut known_paths,
        &mut known_names,
        &mut loaded_builtins,
        options,
    )?;

    // Automatically load `prelude.md` (and optional embedded builtin files) when an imported
    // module is not yet defined in the user's explicit sources.
    resolve_missing_builtin_modules(
        &mut cursor,
        &mut expanded,
        &mut outers,
        &mut known_paths,
        &mut known_names,
        &mut loaded_builtins,
        options,
        profile,
    )?;

    let mut parsed_files = Vec::with_capacity(expanded.len());
    for (idx, (src, outer)) in expanded.into_iter().zip(outers).enumerate() {
        let file_index = u32::try_from(idx)
            .map_err(|_| FrontendError::Lowering("source file count exceeds u32::MAX".to_owned()))?;
        let digest = digest_bytes(src.contents.as_bytes());
        let path_key = src.path.to_string_lossy().into_owned();
        let location_table = SourceLocationTable::from_source(path_key.clone(), &src.contents);
        parsed_files.push(ParsedSourceFile {
            file_index,
            path_key,
            digest,
            location_table,
            outer,
        });
    }
    Ok(parsed_files)
}

#[expect(
    clippy::too_many_arguments,
    reason = "threads the shared requires-closure state alongside compile options and profile"
)]
fn resolve_missing_builtin_modules(
    cursor: &mut usize,
    expanded: &mut Vec<SourceFile>,
    outers: &mut Vec<OuterFile>,
    known_paths: &mut FxHashSet<PathBuf>,
    known_names: &mut FxHashSet<String>,
    loaded_builtins: &mut FxHashSet<&'static str>,
    options: &CompileOptions,
    profile: CompileProfile,
) -> Result<(), FrontendError> {
    loop {
        let missing = collect_missing_imported_modules(
            outers,
            &options.main_module,
            options.syntax_module.as_deref(),
            profile,
        );
        if missing.is_empty() {
            break;
        }
        let mut added_any = false;
        for mod_name in &missing {
            if let Some(builtin_file) = embedded_builtin_for_module(mod_name)
                && push_embedded_builtin(
                    builtin_file,
                    expanded,
                    outers,
                    known_paths,
                    known_names,
                    loaded_builtins,
                )?
            {
                added_any = true;
            }
        }
        if !added_any
            && push_embedded_builtin(
                "prelude.md",
                expanded,
                outers,
                known_paths,
                known_names,
                loaded_builtins,
            )?
        {
            added_any = true;
        }
        if !added_any {
            break;
        }
        drain_requires_closure(
            cursor,
            expanded,
            outers,
            known_paths,
            known_names,
            loaded_builtins,
            options,
        )?;
    }
    Ok(())
}

fn drain_requires_closure(
    cursor: &mut usize,
    expanded: &mut Vec<SourceFile>,
    outers: &mut Vec<OuterFile>,
    known_paths: &mut FxHashSet<PathBuf>,
    known_names: &mut FxHashSet<String>,
    loaded_builtins: &mut FxHashSet<&'static str>,
    options: &CompileOptions,
) -> Result<(), FrontendError> {
    while *cursor < expanded.len() {
        let parent = expanded[*cursor].path.parent().map(Path::to_path_buf);
        let reqs: Vec<String> = outers[*cursor]
            .requires
            .iter()
            .map(|r| r.path.clone())
            .collect();
        for req_path in reqs {
            if is_source_already_present(&req_path, parent.as_deref(), known_paths, known_names) {
                continue;
            }
            if let Ok(disk_path) =
                resolve_disk_require_path(&req_path, parent.as_deref(), &options.include_dirs)
            {
                let norm = normalize_path(&disk_path);
                if known_paths.insert(norm.clone()) {
                    if let Some(fname) = norm.file_name() {
                        known_names.insert(fname.to_string_lossy().into_owned());
                    }
                    let contents = fs::read_to_string(&norm)?;
                    let parsed = parse_k_source(&norm.to_string_lossy(), &contents)?;
                    expanded.push(SourceFile {
                        path: norm,
                        contents,
                    });
                    outers.push(parsed);
                }
            } else if !push_embedded_builtin(
                &req_path,
                expanded,
                outers,
                known_paths,
                known_names,
                loaded_builtins,
            )? && embedded_builtin(&req_path).is_none()
                && !is_builtin_require_name(&req_path)
            {
                return Err(FrontendError::Io(std::io::Error::new(
                    std::io::ErrorKind::NotFound,
                    format!("required K file `{req_path}` not found"),
                )));
            }
        }
        *cursor += 1;
    }
    Ok(())
}

fn is_builtin_require_name(required: &str) -> bool {
    let file_name = Path::new(required)
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or(required);
    [required, file_name]
        .into_iter()
        .any(|name| EMBEDDED_BUILTIN_NAMES.contains(&normalize_builtin_name(name)))
}

fn push_embedded_builtin(
    required: &str,
    expanded: &mut Vec<SourceFile>,
    outers: &mut Vec<OuterFile>,
    known_paths: &mut FxHashSet<PathBuf>,
    known_names: &mut FxHashSet<String>,
    loaded_builtins: &mut FxHashSet<&'static str>,
) -> Result<bool, FrontendError> {
    let Some((canonical, text)) = embedded_builtin(required) else {
        return Ok(false);
    };
    if !loaded_builtins.insert(canonical) {
        return Ok(false);
    }
    let path = PathBuf::from(canonical);
    known_paths.insert(path.clone());
    known_names.insert(canonical.to_owned());
    let parsed = parse_k_source(canonical, text)?;
    expanded.push(SourceFile {
        path,
        contents: text.to_owned(),
    });
    outers.push(parsed);
    Ok(true)
}

fn collect_missing_imported_modules(
    outers: &[OuterFile],
    main_module: &str,
    syntax_module: Option<&str>,
    profile: CompileProfile,
) -> Vec<String> {
    let mut by_name: FxHashMap<&str, &OuterModule> = FxHashMap::default();
    for outer in outers {
        for module in &outer.modules {
            by_name.insert(module.name.as_str(), module);
        }
    }

    let mut visited: FxHashSet<&str> = FxHashSet::default();
    let mut queue: VecDeque<&str> = VecDeque::new();
    let mut missing: Vec<String> = Vec::new();
    let mut missing_seen: FxHashSet<&str> = FxHashSet::default();
    let mut has_configuration = profile.default_configuration;

    queue.push_back(main_module);
    if let Some(syn) = syntax_module {
        queue.push_back(syn);
    }

    loop {
        while let Some(name) = queue.pop_front() {
            if !visited.insert(name) {
                continue;
            }
            if let Some(&module) = by_name.get(name) {
                if is_excluded_semantic_module(module, profile.backend) {
                    continue;
                }
                has_configuration |= module_has_configuration(module);
                for imp in &module.imports {
                    if !is_implicit_auto_module(&imp.module) {
                        queue.push_back(imp.module.as_str());
                    }
                }
            } else if !is_implicit_auto_module(name) && missing_seen.insert(name) {
                missing.push(name.to_owned());
            }
        }
        if has_configuration && !visited.contains("MAP") {
            queue.push_back("MAP");
        } else {
            break;
        }
    }

    missing
}

fn module_has_configuration(module: &OuterModule) -> bool {
    module.sentences.iter().any(|sentence| {
        matches!(
            sentence,
            OuterSentence::Bubble(bubble) if bubble.kind == BubbleKind::Configuration
        )
    })
}

fn is_implicit_auto_module(name: &str) -> bool {
    name == "AUTO-INCLUDED-MODULE-SYNTAX"
}

fn is_excluded_semantic_module(module: &OuterModule, backend: KBackend) -> bool {
    let excluded_by_backend = module.attributes.iter().any(|attr| match backend {
        KBackend::Concrete => matches!(attr.key.as_str(), "symbolic" | "haskell"),
        KBackend::Haskell => attr.key == "concrete",
    });
    if !excluded_by_backend {
        return false;
    }
    // Retain purely declarative hooked-syntax modules such as `BYTES-STRING-ENCODE`.
    module
        .sentences
        .iter()
        .any(|sentence| !matches!(sentence, OuterSentence::Syntax(_)))
}

fn is_source_already_present(
    req_path: &str,
    parent: Option<&Path>,
    known_paths: &FxHashSet<PathBuf>,
    known_names: &FxHashSet<String>,
) -> bool {
    let req = Path::new(req_path);
    if known_paths.contains(&normalize_path(req)) {
        return true;
    }
    if let Some(dir) = parent
        && known_paths.contains(&normalize_path(&dir.join(req)))
    {
        return true;
    }
    let normalized_builtin = normalize_builtin_name(req_path);
    if known_names.contains(normalized_builtin) {
        return true;
    }
    req.file_name()
        .is_some_and(|name| known_names.contains(name.to_string_lossy().as_ref()))
}

fn resolve_disk_require_path(
    req_path: &str,
    parent: Option<&Path>,
    include_dirs: &[PathBuf],
) -> Result<PathBuf, FrontendError> {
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
    Err(FrontendError::Io(std::io::Error::new(
        std::io::ErrorKind::NotFound,
        format!("required K file `{req_path}` not found"),
    )))
}

fn normalize_path(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn collect_visible_outer_modules(
    all_modules: &[IndexedModule],
    main_module: &str,
    profile: CompileProfile,
) -> Result<Vec<IndexedModule>, FrontendError> {
    let mut by_name: FxHashMap<&str, &IndexedModule> = FxHashMap::default();
    for indexed in all_modules {
        by_name.insert(indexed.module.name.as_str(), indexed);
    }
    let Some(&root) = by_name.get(main_module) else {
        return Err(FrontendError::Lowering(format!(
            "main module `{main_module}` not found"
        )));
    };

    let mut visited: FxHashSet<&str> = FxHashSet::default();
    let mut queue: VecDeque<&IndexedModule> = VecDeque::new();
    let mut ordered: Vec<IndexedModule> = Vec::new();
    let mut has_configuration = profile.default_configuration;

    visited.insert(root.module.name.as_str());
    queue.push_back(root);

    loop {
        while let Some(current) = queue.pop_front() {
            has_configuration |= module_has_configuration(&current.module);
            ordered.push(IndexedModule {
                file_index: current.file_index,
                module: current.module.clone(),
            });
            for imp in &current.module.imports {
                if visited.contains(imp.module.as_str()) {
                    continue;
                }
                if is_implicit_auto_module(&imp.module) && !by_name.contains_key(imp.module.as_str())
                {
                    continue;
                }
                let Some(&target) = by_name.get(imp.module.as_str()) else {
                    return Err(FrontendError::Lowering(format!(
                        "imported module `{}` not found (imported by `{}`)",
                        imp.module, current.module.name
                    )));
                };
                if is_excluded_semantic_module(&target.module, profile.backend) {
                    continue;
                }
                visited.insert(target.module.name.as_str());
                queue.push_back(target);
            }
        }
        if has_configuration && !visited.contains("MAP") {
            let Some(&map_module) = by_name.get("MAP") else {
                return Err(FrontendError::Lowering(
                    "implicitly imported module `MAP` not found (required by configuration declaration)"
                        .to_owned(),
                ));
            };
            if is_excluded_semantic_module(&map_module.module, profile.backend) {
                break;
            }
            visited.insert(map_module.module.name.as_str());
            queue.push_back(map_module);
        } else {
            break;
        }
    }

    Ok(ordered)
}

fn collect_rule_bubbles(visible: &[IndexedModule]) -> Vec<BubbleWorkItem> {
    let mut bubbles = Vec::new();
    for (module_slot, indexed) in visible.iter().enumerate() {
        for sentence in &indexed.module.sentences {
            if let OuterSentence::Bubble(bubble) = sentence {
                bubbles.push(BubbleWorkItem {
                    file_index: indexed.file_index,
                    module_slot,
                    grammar_slot: 0,
                    bubble: bubble.clone(),
                });
            }
        }
    }
    bubbles
}

const ALWAYS_VISIBLE_GRAMMAR_MODULES: [&str; 2] = [RULE_GRAMMAR_MODULE, PARAM_SYNTAX_MODULE];

/// Base modules Reference K imports into every rule-parsing grammar (`RuleGrammarGenerator`).
const RULE_GRAMMAR_KERNEL_ROOTS: [&str; 3] = ["K", "RULE-CELLS", "DEFAULT-LAYOUT"];

/// Returns the public import closure of [`RULE_GRAMMAR_KERNEL_ROOTS`] over every loaded module.
///
/// The kernel roots are imported by the rule grammar itself, so their private imports stay hidden.
fn collect_rule_grammar_kernel_modules(
    all_modules: &[IndexedModule],
    backend: KBackend,
) -> Vec<String> {
    let by_name: FxHashMap<&str, &OuterModule> = all_modules
        .iter()
        .map(|m| (m.module.name.as_str(), &m.module))
        .collect();
    let mut kernel: BTreeSet<&str> = BTreeSet::new();
    let mut queue: VecDeque<&str> = RULE_GRAMMAR_KERNEL_ROOTS.into_iter().collect();
    while let Some(name) = queue.pop_front() {
        let Some(&module) = by_name.get(name) else {
            continue;
        };
        if is_excluded_semantic_module(module, backend) || !kernel.insert(module.name.as_str()) {
            continue;
        }
        queue.extend(
            module
                .imports
                .iter()
                .filter(|imp| imp.public)
                .map(|imp| imp.module.as_str()),
        );
    }
    kernel.into_iter().map(str::to_owned).collect()
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ModuleGrammarViews {
    restricted: Vec<Arc<Grammar>>,
}

impl ModuleGrammarViews {
    pub(crate) fn resolve<'g>(&'g self, flat: &'g Grammar, slot: u32) -> &'g Grammar {
        if slot == 0 {
            return flat;
        }
        self.restricted
            .get(slot as usize - 1)
            .map_or(flat, |view| &**view)
    }
}

fn module_rule_grammar_closure<'a>(
    by_name: &FxHashMap<&'a str, &'a OuterModule>,
    root: &'a OuterModule,
) -> BTreeSet<&'a str> {
    let mut closure: BTreeSet<&'a str> = BTreeSet::new();
    let mut queue: VecDeque<(&'a OuterModule, bool)> = VecDeque::new();
    closure.insert(root.name.as_str());
    queue.push_back((root, true));
    while let Some((module, is_root)) = queue.pop_front() {
        let implicit_map = module_has_configuration(module).then_some("MAP");
        let imported = module
            .imports
            .iter()
            .filter(|imp| is_root || imp.public)
            .map(|imp| imp.module.as_str())
            .chain(implicit_map);
        for name in imported {
            let Some(&target) = by_name.get(name) else {
                continue;
            };
            if closure.insert(target.name.as_str()) {
                queue.push_back((target, false));
            }
        }
    }
    closure
}

fn assign_module_grammar_views(
    visible: &[IndexedModule],
    rule_grammar_kernel: &[String],
    bubbles: &mut [BubbleWorkItem],
    flat_grammar: &Grammar,
) -> Result<ModuleGrammarViews, FrontendError> {
    let by_name: FxHashMap<&str, &OuterModule> = visible
        .iter()
        .map(|m| (m.module.name.as_str(), &m.module))
        .collect();
    let mut views = ModuleGrammarViews::default();
    let mut slot_by_digest: FxHashMap<ContentDigest, u32> = FxHashMap::default();
    let mut slot_by_module: FxHashMap<usize, u32> = FxHashMap::default();
    for item in bubbles.iter_mut() {
        if let Some(&slot) = slot_by_module.get(&item.module_slot) {
            item.grammar_slot = slot;
            continue;
        }
        let root = &visible[item.module_slot].module;
        let closure = module_rule_grammar_closure(&by_name, root);
        let mut digest_input = String::new();
        for name in &closure {
            digest_input.push_str(name);
            digest_input.push('\n');
        }
        let digest = digest_bytes(digest_input.as_bytes());
        let slot = if let Some(&slot) = slot_by_digest.get(&digest) {
            slot
        } else {
            let mut visible_names: FxHashSet<&str> = closure.iter().copied().collect();
            visible_names.extend(ALWAYS_VISIBLE_GRAMMAR_MODULES);
            visible_names.extend(rule_grammar_kernel.iter().map(String::as_str));
            let slot = if flat_grammar.all_productions_visible_in(&visible_names) {
                0
            } else {
                views
                    .restricted
                    .push(Arc::new(flat_grammar.restricted_to_modules(&visible_names)));
                u32::try_from(views.restricted.len()).map_err(|_| {
                    FrontendError::Lowering("module grammar count exceeds u32::MAX".to_owned())
                })?
            };
            slot_by_digest.insert(digest, slot);
            slot
        };
        slot_by_module.insert(item.module_slot, slot);
        item.grammar_slot = slot;
    }
    Ok(views)
}

#[derive(Clone, Debug)]
struct ParametricSortMeta {
    name: String,
    params: Vec<String>,
    hook: Option<String>,
    attributes: Vec<OuterAttribute>,
}

#[derive(Clone, Debug)]
struct ParametricSymbolTemplate {
    kore_name: String,
    raw_label: String,
    sort_vars: Vec<String>,
    arg_sorts: Vec<Sort>,
    result_sort: Sort,
    hook_name: Option<String>,
    is_function: bool,
    is_functional: bool,
    attributes: Vec<OuterAttribute>,
}

struct ParametricExpansion {
    instantiated_module: Option<OuterModule>,
    parametric_sorts: Vec<ParametricSortMeta>,
    parametric_symbols: Vec<ParametricSymbolTemplate>,
    nat_sorts: Vec<String>,
}

fn collect_decl_only_outer_modules(
    visible: &[IndexedModule],
    syntax_modules: &[IndexedModule],
) -> Vec<OuterModule> {
    let mut user_outer_modules: Vec<OuterModule> = Vec::with_capacity(visible.len());
    let mut seen_mods: FxHashSet<String> = FxHashSet::default();
    for m in visible.iter().chain(syntax_modules.iter()) {
        if seen_mods.insert(m.module.name.clone()) {
            let decl_only_sentences: Vec<OuterSentence> = m
                .module
                .sentences
                .iter()
                .filter(|s| !matches!(s, OuterSentence::Bubble(_)))
                .cloned()
                .collect();
            user_outer_modules.push(OuterModule {
                name: m.module.name.clone(),
                attributes: m.module.attributes.clone(),
                imports: m.module.imports.clone(),
                sentences: decl_only_sentences,
                span: m.module.span,
            });
        }
    }
    user_outer_modules
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CanonicalSyntaxItem {
    Terminal(String),
    Regex(String),
    NonTerminal(String),
    UserList {
        sort: String,
        separator: String,
        non_empty: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ProductionSignature {
    sort_param_count: usize,
    result_sort: String,
    arg_sorts: Vec<String>,
    shape: Vec<CanonicalSyntaxItem>,
}

struct RecordedSymbolProd {
    module_name: String,
    attr_kind: &'static str,
    raw_label: String,
    signature: ProductionSignature,
    display_signature: String,
}

fn canonicalize_sort_ref_for_sig(
    sref: &SortRef,
    param_positions: &FxHashMap<&str, usize>,
    sort_synonyms: &FxHashMap<String, String>,
) -> String {
    if sref.params.is_empty() {
        if let Some(&pos) = param_positions.get(sref.name.as_str()) {
            return format!("#{pos}");
        }
        return resolve_synonym(sort_synonyms, &sref.name).to_owned();
    }
    let args: Vec<String> = sref
        .params
        .iter()
        .map(|p| canonicalize_sort_ref_for_sig(p, param_positions, sort_synonyms))
        .collect();
    format!("{}{{{}}}", sref.name, args.join(","))
}

fn format_production_items(items: &[SyntaxItem]) -> String {
    items
        .iter()
        .map(|item| match item {
            SyntaxItem::Terminal(lit) => format!("\"{lit}\""),
            SyntaxItem::Regex(rx) => format!("r\"{rx}\""),
            SyntaxItem::NonTerminal { sort, .. } => sort.canonical_name(),
            SyntaxItem::UserList {
                sort,
                separator,
                non_empty,
            } => {
                let kind = if *non_empty { "NeList" } else { "List" };
                format!("{kind}{{{}, \"{separator}\"}}", sort.canonical_name())
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn build_production_signature(
    decl: &SyntaxDecl,
    prod: &SyntaxProduction,
    sort_synonyms: &FxHashMap<String, String>,
) -> (ProductionSignature, String) {
    let mut param_positions: FxHashMap<&str, usize> = FxHashMap::default();
    for (idx, param) in decl.params.iter().enumerate() {
        param_positions.insert(param.name.as_str(), idx);
    }
    let result_sort = canonicalize_sort_ref_for_sig(&decl.sort, &param_positions, sort_synonyms);
    let mut arg_sorts = Vec::new();
    let mut shape = Vec::with_capacity(prod.items.len());
    let mut display_args = Vec::new();
    for item in &prod.items {
        match item {
            SyntaxItem::Terminal(lit) => shape.push(CanonicalSyntaxItem::Terminal(lit.clone())),
            SyntaxItem::Regex(rx) => shape.push(CanonicalSyntaxItem::Regex(rx.clone())),
            SyntaxItem::NonTerminal { sort, .. } => {
                let canon = canonicalize_sort_ref_for_sig(sort, &param_positions, sort_synonyms);
                arg_sorts.push(canon.clone());
                display_args.push(sort.canonical_name());
                shape.push(CanonicalSyntaxItem::NonTerminal(canon));
            }
            SyntaxItem::UserList {
                sort,
                separator,
                non_empty,
            } => {
                let canon = canonicalize_sort_ref_for_sig(sort, &param_positions, sort_synonyms);
                arg_sorts.push(canon.clone());
                display_args.push(sort.canonical_name());
                shape.push(CanonicalSyntaxItem::UserList {
                    sort: canon,
                    separator: separator.clone(),
                    non_empty: *non_empty,
                });
            }
        }
    }
    let param_prefix = if decl.params.is_empty() {
        String::new()
    } else {
        let names: Vec<&str> = decl.params.iter().map(|p| p.name.as_str()).collect();
        format!("{{{}}} ", names.join(", "))
    };
    let display_signature = format!(
        "syntax {param_prefix}{} ::= {} (args: [{}])",
        decl.sort.canonical_name(),
        format_production_items(&prod.items),
        display_args.join(", "),
    );
    (
        ProductionSignature {
            sort_param_count: decl.params.len(),
            result_sort,
            arg_sorts,
            shape,
        },
        display_signature,
    )
}

fn validate_unique_explicit_symbols(
    modules: &[OuterModule],
    sort_synonyms: &FxHashMap<String, String>,
) -> Result<(), FrontendError> {
    let mut seen: FxHashMap<String, RecordedSymbolProd> = FxHashMap::default();
    for module in modules {
        for sentence in &module.sentences {
            let OuterSentence::Syntax(decl) = sentence else {
                continue;
            };
            let SyntaxBody::Productions(blocks) = &decl.body else {
                continue;
            };
            for block in blocks {
                for prod in &block.productions {
                    for unsupported in [
                        "strict",
                        "seqstrict",
                        "macro",
                        "macro-rec",
                        "alias",
                        "alias-rec",
                    ] {
                        if has_outer_attr(&prod.attributes, unsupported) {
                            let (_, display) = build_production_signature(decl, prod, sort_synonyms);
                            return Err(FrontendError::Lowering(format!(
                                "module `{}`: unsupported K production attribute `{unsupported}` on {display} (kayo-k-frontend fails closed)",
                                module.name,
                            )));
                        }
                    }
                    let sym_attr = extract_outer_attr(&prod.attributes, "symbol");
                    let klabel_attr = extract_outer_attr(&prod.attributes, "klabel");
                    if let (Some(sym_name), Some(klabel_name)) = (sym_attr, klabel_attr)
                        && encode_symbol_name(sym_name) != encode_symbol_name(klabel_name)
                    {
                        let (_, display) = build_production_signature(decl, prod, sort_synonyms);
                        return Err(FrontendError::Lowering(format!(
                            "conflicting `symbol({sym_name})` and `klabel({klabel_name})` on production in module `{}`: {display}",
                            module.name,
                        )));
                    }
                    let Some((attr_kind, raw_label)) = sym_attr
                        .map(|v| ("symbol", v))
                        .or_else(|| klabel_attr.map(|v| ("klabel", v)))
                    else {
                        continue;
                    };
                    let kore_name = encode_symbol_name(raw_label);
                    let (signature, display_signature) =
                        build_production_signature(decl, prod, sort_synonyms);
                    if let Some(prev) = seen.get(&kore_name) {
                        if prev.signature != signature {
                            return Err(FrontendError::Lowering(format!(
                                "duplicate symbol/klabel `{raw_label}` (KORE `{kore_name}`): \
                                 first declared in module `{}` as {} [{}({})], \
                                 conflicts with declaration in module `{}` as {} [{}({})]",
                                prev.module_name,
                                prev.display_signature,
                                prev.attr_kind,
                                prev.raw_label,
                                module.name,
                                display_signature,
                                attr_kind,
                                raw_label,
                            )));
                        }
                    } else {
                        seen.insert(
                            kore_name,
                            RecordedSymbolProd {
                                module_name: module.name.clone(),
                                attr_kind,
                                raw_label: raw_label.to_owned(),
                                signature,
                                display_signature,
                            },
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

fn collect_user_sorts_and_meta(
    base_grammar: &Grammar,
    config_cells: &[String],
    has_config_var: bool,
    needs_bool: bool,
    sort_meta: &mut BTreeMap<String, SortDeclMeta>,
) -> (Vec<String>, FxHashSet<String>) {
    let mut user_sort_names: Vec<String> = Vec::new();
    let mut user_sort_set: FxHashSet<String> = FxHashSet::default();
    for sort_id in base_grammar.sort_dag.iter_ids() {
        let name = base_grammar.sort_dag.name(sort_id);
        if is_internal_sort_name(name) {
            continue;
        }
        if user_sort_set.insert(name.to_owned()) {
            user_sort_names.push(name.to_owned());
            sort_meta.entry(name.to_owned()).or_default();
        }
    }
    for cell_name in config_cells {
        let cell_sort = cell_sort_name(cell_name);
        if user_sort_set.insert(cell_sort.clone()) {
            user_sort_names.push(cell_sort.clone());
            sort_meta.entry(cell_sort).or_default();
        }
    }
    if has_config_var && user_sort_set.insert("KConfigVar".to_owned()) {
        user_sort_names.push("KConfigVar".to_owned());
        sort_meta.entry("KConfigVar".to_owned()).or_default();
    }
    if needs_bool && !user_sort_set.contains("Bool") {
        user_sort_set.insert("Bool".to_owned());
        user_sort_names.push("Bool".to_owned());
        sort_meta.insert(
            "Bool".to_owned(),
            SortDeclMeta {
                hook: Some("BOOL.Bool".to_owned()),
                attributes: Vec::new(),
            },
        );
    }
    (user_sort_names, user_sort_set)
}

struct PreparedAugmentedGrammar {
    augmented_modules: Vec<OuterModule>,
    param_expansion: ParametricExpansion,
    sort_synonyms: FxHashMap<String, String>,
    sort_meta: BTreeMap<String, SortDeclMeta>,
    config_tree: Option<ConfigTree>,
    config_cells: Vec<String>,
    user_sort_names: Vec<String>,
    user_sort_set: FxHashSet<String>,
    user_sort_dag: SortDag,
    referenced_backticks: FxHashSet<String>,
    has_ite: bool,
}

fn prepare_augmented_modules(
    visible: &[IndexedModule],
    syntax_modules: &[IndexedModule],
    bubbles: &[BubbleWorkItem],
    profile: CompileProfile,
) -> Result<Box<PreparedAugmentedGrammar>, FrontendError> {
    let sort_synonyms = collect_sort_synonyms(visible);
    let mut sort_meta = collect_sort_metadata(visible, &sort_synonyms);
    let has_ite = visible_declares_ite(visible);

    let mut user_outer_modules = collect_decl_only_outer_modules(visible, syntax_modules);
    validate_unique_explicit_symbols(&user_outer_modules, &sort_synonyms)?;
    let param_expansion = expand_parametric_declarations(&user_outer_modules);
    if let Some(param_mod) = &param_expansion.instantiated_module {
        user_outer_modules.push(param_mod.clone());
    }
    let base_grammar = Grammar::from_flat_modules(&user_outer_modules)?;

    let config_tree = parse_configuration_tree(
        bubbles,
        &base_grammar,
        &user_outer_modules,
        &sort_meta,
        has_ite,
        profile.default_configuration,
    )?;
    let config_cells: Vec<String> = config_tree
        .as_ref()
        .map_or_else(|| extract_config_cells(bubbles), |t| t.ordered_cells.clone());
    let needs_bool = bubbles
        .iter()
        .any(|b| b.bubble.requires.is_some() || b.bubble.ensures.is_some());
    let has_config_var = config_tree.as_ref().is_some_and(|t| t.root.has_config_var);

    let (user_sort_names, user_sort_set) = collect_user_sorts_and_meta(
        &base_grammar,
        &config_cells,
        has_config_var,
        needs_bool,
        &mut sort_meta,
    );

    let mut user_sort_dag = base_grammar.sort_dag.clone();
    let top_sort_subsorts =
        finalize_user_sort_dag(&mut user_sort_dag, &user_sort_names, &config_cells, needs_bool)?;

    let referenced_backticks = collect_referenced_backtick_labels(bubbles);
    let synthetic_mod = build_rule_syntax_module(
        &base_grammar,
        &user_sort_dag,
        &user_sort_names,
        &sort_meta,
        &top_sort_subsorts,
        &config_cells,
        config_tree.as_ref(),
        &referenced_backticks,
        has_ite,
    );
    drop(base_grammar);
    let mut augmented_modules = user_outer_modules;
    augmented_modules.push(synthetic_mod);

    Ok(Box::new(PreparedAugmentedGrammar {
        augmented_modules,
        param_expansion,
        sort_synonyms,
        sort_meta,
        config_tree,
        config_cells,
        user_sort_names,
        user_sort_set,
        user_sort_dag,
        referenced_backticks,
        has_ite,
    }))
}

fn build_declarations_and_grammar(
    visible: &[IndexedModule],
    syntax_modules: &[IndexedModule],
    bubbles: &[BubbleWorkItem],
    source_locations: Vec<SourceLocationTable>,
    profile: CompileProfile,
) -> Result<Box<DeclarationBuild>, FrontendError> {
    let prepared = prepare_augmented_modules(visible, syntax_modules, bubbles, profile)?;
    let PreparedAugmentedGrammar {
        augmented_modules,
        param_expansion,
        sort_synonyms,
        sort_meta,
        config_tree,
        config_cells,
        user_sort_names,
        user_sort_set,
        user_sort_dag,
        referenced_backticks,
        has_ite,
    } = *prepared;

    let grammar = Grammar::from_flat_modules(&augmented_modules)?;
    drop(augmented_modules);
    let lexer = Lexer::from_grammar(&grammar)?;
    let rule_root_sort = grammar
        .sort_dag
        .get(RULE_ROOT_SORT)
        .ok_or_else(|| FrontendError::Lowering("synthetic rule root sort missing".to_owned()))?;
    let bool_sort = grammar.sort_dag.get("Bool");

    let (mut decl_sentences, prod_symbols, symbols_by_kore_name, user_lists_by_sort, used_hooks) =
        emit_kore_declarations(
            &grammar,
            &user_sort_dag,
            &user_sort_names,
            &sort_meta,
            &config_cells,
            config_tree.as_ref(),
            has_ite,
            &param_expansion,
        );

    let context = LoweringContext {
        rule_root_sort,
        bool_sort,
        prod_symbols,
        symbols_by_kore_name,
        user_lists_by_sort,
        config_tree,
        sort_synonyms,
        user_sorts: user_sort_set,
        referenced_backticks,
        source_locations,
        profile,
    };

    if let Some(tree) = &context.config_tree {
        emit_leaf_config_initializers(&mut decl_sentences, &tree.root, &grammar, &lexer, &context)?;
        assert_unique_cell_initializers(&decl_sentences, tree)?;
    }
    emit_sort_predicate_and_projection_axioms(&mut decl_sentences, &grammar, &user_sort_names);
    if profile.constructor_axioms {
        emit_constructor_axioms(&mut decl_sentences);
    }

    Ok(Box::new(DeclarationBuild {
        grammar,
        lexer,
        sort_dag: user_sort_dag,
        context,
        decl_sentences,
        used_hooks,
    }))
}

type ConcreteParamDomainMap = BTreeMap<String, BTreeMap<usize, Vec<String>>>;

fn collect_parametric_sorts_and_domains(
    modules: &[OuterModule],
) -> (ConcreteParamDomainMap, Vec<String>, Vec<ParametricSortMeta>) {
    let mut concrete_by_base: ConcreteParamDomainMap = BTreeMap::new();
    let mut nat_sorts_set: BTreeSet<String> = BTreeSet::new();
    let mut parametric_sorts: Vec<ParametricSortMeta> = Vec::new();
    let mut seen_param_sorts: FxHashSet<String> = FxHashSet::default();

    let mut record_concrete_sort = |sref: &SortRef, bound: &[SortRef]| {
        if sref.params.is_empty() {
            return;
        }
        let all_concrete = sref
            .params
            .iter()
            .all(|p| p.params.is_empty() && !bound.iter().any(|b| b.name == p.name));
        if !all_concrete {
            return;
        }
        let base_entry = concrete_by_base.entry(sref.name.clone()).or_default();
        for (idx, arg) in sref.params.iter().enumerate() {
            let vals = base_entry.entry(idx).or_default();
            if !vals.contains(&arg.name) {
                vals.push(arg.name.clone());
            }
            if !arg.name.is_empty() && arg.name.bytes().all(|b| b.is_ascii_digit()) {
                nat_sorts_set.insert(arg.name.clone());
            }
        }
    };

    for module in modules {
        for sentence in &module.sentences {
            let OuterSentence::Syntax(decl) = sentence else {
                continue;
            };
            if !decl.params.is_empty()
                && let SyntaxBody::Sort(attrs) = &decl.body
                && !decl.sort.params.is_empty()
                && seen_param_sorts.insert(decl.sort.name.clone())
            {
                let hook = extract_outer_attr(attrs, "hook").map(str::to_owned);
                let extra: Vec<OuterAttribute> = attrs
                    .iter()
                    .filter(|a| a.key != "hook")
                    .cloned()
                    .collect();
                parametric_sorts.push(ParametricSortMeta {
                    name: decl.sort.name.clone(),
                    params: decl.params.iter().map(|p| p.name.clone()).collect(),
                    hook,
                    attributes: extra,
                });
            }
            record_concrete_sort(&decl.sort, &decl.params);
            if let SyntaxBody::Productions(blocks) = &decl.body {
                for block in blocks {
                    for prod in &block.productions {
                        for item in &prod.items {
                            match item {
                                SyntaxItem::NonTerminal { sort, .. }
                                | SyntaxItem::UserList { sort, .. } => {
                                    record_concrete_sort(sort, &decl.params);
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }

    (
        concrete_by_base,
        nat_sorts_set.into_iter().collect(),
        parametric_sorts,
    )
}

fn record_parametric_symbol_templates(
    module_name: &str,
    decl: &SyntaxDecl,
    blocks: &[PriorityBlock],
    seen_poly_syms: &mut FxHashSet<String>,
    parametric_symbols: &mut Vec<ParametricSymbolTemplate>,
) {
    for block in blocks {
        for prod in &block.productions {
            if has_outer_attr(&prod.attributes, "token") {
                continue;
            }
            let raw_label = extract_outer_attr(&prod.attributes, "symbol")
                .or_else(|| extract_outer_attr(&prod.attributes, "klabel"))
                .map(str::to_owned)
                .or_else(|| {
                    derive_parametric_default_label(module_name, &decl.sort.name, &prod.items)
                });
            let Some(raw_label) = raw_label else {
                continue;
            };
            let kore_name = encode_symbol_name(&raw_label);
            if !seen_poly_syms.insert(kore_name.clone()) {
                continue;
            }
            let sort_vars: Vec<String> =
                decl.params.iter().map(|p| encode_sort_name(&p.name)).collect();
            let arg_sorts: Vec<Sort> = prod
                .items
                .iter()
                .filter_map(|item| match item {
                    SyntaxItem::NonTerminal { sort, .. } => {
                        Some(encode_sort_ref_with_vars(sort, &decl.params))
                    }
                    _ => None,
                })
                .collect();
            let result_sort = encode_sort_ref_with_vars(&decl.sort, &decl.params);
            let hook_name = extract_outer_attr(&prod.attributes, "hook").map(str::to_owned);
            let is_function = has_outer_attr(&prod.attributes, "function") || hook_name.is_some();
            let is_functional = has_outer_attr(&prod.attributes, "total")
                || has_outer_attr(&prod.attributes, "functional");
            parametric_symbols.push(ParametricSymbolTemplate {
                kore_name,
                raw_label,
                sort_vars,
                arg_sorts,
                result_sort,
                hook_name,
                is_function,
                is_functional,
                attributes: prod.attributes.clone(),
            });
        }
    }
}

fn instantiate_parametric_decl_for_combo(
    module_name: &str,
    decl: &SyntaxDecl,
    blocks: &[PriorityBlock],
    combo: &[String],
) -> OuterSentence {
    let mut subst: FxHashMap<&str, &str> = FxHashMap::default();
    for (p, v) in decl.params.iter().zip(combo.iter()) {
        subst.insert(p.name.as_str(), v.as_str());
    }
    let inst_lhs = substitute_sort_ref(&decl.sort, &subst);
    let param_args_csv = combo.join(",");

    let mut inst_blocks = Vec::with_capacity(blocks.len());
    for block in blocks {
        let mut inst_prods = Vec::with_capacity(block.productions.len());
        for prod in &block.productions {
            let is_token = has_outer_attr(&prod.attributes, "token");
            let raw_label = if is_token {
                None
            } else {
                extract_outer_attr(&prod.attributes, "symbol")
                    .or_else(|| extract_outer_attr(&prod.attributes, "klabel"))
                    .map(str::to_owned)
                    .or_else(|| {
                        derive_parametric_default_label(module_name, &decl.sort.name, &prod.items)
                    })
            };

            let mut inst_items = Vec::with_capacity(prod.items.len());
            for item in &prod.items {
                match item {
                    SyntaxItem::NonTerminal { name, sort } => {
                        inst_items.push(SyntaxItem::NonTerminal {
                            name: name.clone(),
                            sort: substitute_sort_ref(sort, &subst),
                        });
                    }
                    SyntaxItem::Regex(rx) if is_token && combo.len() == 1 => {
                        let specialized = if rx.ends_with("[pP][0-9]+") {
                            let prefix = &rx[..rx.len() - "[0-9]+".len()];
                            format!("{prefix}{}", combo[0])
                        } else {
                            rx.clone()
                        };
                        inst_items.push(SyntaxItem::Regex(specialized));
                    }
                    other => inst_items.push(other.clone()),
                }
            }

            let mut attrs = prod.attributes.clone();
            if let Some(lbl) = raw_label
                && extract_outer_attr(&attrs, "symbol").is_none()
                && extract_outer_attr(&attrs, "klabel").is_none()
            {
                attrs.push(OuterAttribute {
                    key: "symbol".to_owned(),
                    value: Some(lbl),
                });
            }
            if !is_token {
                attrs.push(OuterAttribute {
                    key: PARAM_INST_ATTR.to_owned(),
                    value: Some(param_args_csv.clone()),
                });
            }
            inst_prods.push(SyntaxProduction {
                items: inst_items,
                attributes: attrs,
                span: prod.span,
            });
        }
        inst_blocks.push(PriorityBlock {
            associativity: block.associativity,
            productions: inst_prods,
            span: block.span,
        });
    }

    OuterSentence::Syntax(SyntaxDecl {
        name: decl.name.clone(),
        params: Vec::new(),
        sort: inst_lhs,
        body: SyntaxBody::Productions(inst_blocks),
        span: decl.span,
    })
}

fn expand_parametric_declarations(modules: &[OuterModule]) -> ParametricExpansion {
    let (concrete_by_base, nat_sorts, parametric_sorts) =
        collect_parametric_sorts_and_domains(modules);

    let mut inst_sentences: Vec<OuterSentence> = Vec::new();
    let mut parametric_symbols: Vec<ParametricSymbolTemplate> = Vec::new();
    let mut seen_poly_syms: FxHashSet<String> = FxHashSet::default();

    for module in modules {
        for sentence in &module.sentences {
            let OuterSentence::Syntax(decl) = sentence else {
                continue;
            };
            if decl.params.is_empty() {
                continue;
            }
            let SyntaxBody::Productions(blocks) = &decl.body else {
                continue;
            };
            let Some(param_domains) = infer_param_domains(decl, &concrete_by_base) else {
                continue;
            };
            let combos = cartesian_string_vecs(&param_domains);
            if combos.is_empty() {
                continue;
            }

            record_parametric_symbol_templates(
                &module.name,
                decl,
                blocks,
                &mut seen_poly_syms,
                &mut parametric_symbols,
            );
            for combo in &combos {
                inst_sentences.push(instantiate_parametric_decl_for_combo(
                    &module.name,
                    decl,
                    blocks,
                    combo,
                ));
            }
        }
    }

    let instantiated_module = (!inst_sentences.is_empty()).then_some(OuterModule {
        name: PARAM_SYNTAX_MODULE.to_owned(),
        attributes: Vec::new(),
        imports: Vec::new(),
        sentences: inst_sentences,
        span: Span::default(),
    });

    ParametricExpansion {
        instantiated_module,
        parametric_sorts,
        parametric_symbols,
        nat_sorts,
    }
}

fn infer_param_domains(
    decl: &SyntaxDecl,
    concrete_by_base: &BTreeMap<String, BTreeMap<usize, Vec<String>>>,
) -> Option<Vec<Vec<String>>> {
    let mut domains: Vec<Option<Vec<String>>> = vec![None; decl.params.len()];
    let mut visit_sort = |sref: &SortRef| {
        if sref.params.is_empty() {
            return;
        }
        let Some(by_idx) = concrete_by_base.get(&sref.name) else {
            return;
        };
        for (arg_idx, arg) in sref.params.iter().enumerate() {
            if let Some(param_pos) = decl.params.iter().position(|p| p.name == arg.name)
                && let Some(vals) = by_idx.get(&arg_idx)
            {
                let slot = domains[param_pos].get_or_insert_with(Vec::new);
                for v in vals {
                    if !slot.contains(v) {
                        slot.push(v.clone());
                    }
                }
            }
        }
    };

    visit_sort(&decl.sort);
    if let SyntaxBody::Productions(blocks) = &decl.body {
        for block in blocks {
            for prod in &block.productions {
                for item in &prod.items {
                    if let SyntaxItem::NonTerminal { sort, .. } = item {
                        visit_sort(sort);
                    }
                }
            }
        }
    }

    domains.into_iter().collect()
}

fn cartesian_string_vecs(domains: &[Vec<String>]) -> Vec<Vec<String>> {
    let mut combos: Vec<Vec<String>> = vec![Vec::new()];
    for vals in domains {
        let mut next = Vec::with_capacity(combos.len() * vals.len());
        for prefix in &combos {
            for v in vals {
                let mut ext = prefix.clone();
                ext.push(v.clone());
                next.push(ext);
            }
        }
        combos = next;
    }
    combos
}

fn substitute_sort_ref(sref: &SortRef, subst: &FxHashMap<&str, &str>) -> SortRef {
    if sref.params.is_empty() {
        if let Some(&rep) = subst.get(sref.name.as_str()) {
            return SortRef::simple(rep);
        }
        return sref.clone();
    }
    SortRef {
        name: sref.name.clone(),
        params: sref
            .params
            .iter()
            .map(|p| substitute_sort_ref(p, subst))
            .collect(),
    }
}

fn encode_sort_ref_with_vars(sref: &SortRef, sort_vars: &[SortRef]) -> Sort {
    if sref.params.is_empty() {
        if sort_vars.iter().any(|v| v.name == sref.name) {
            return Sort::variable(encode_sort_name(&sref.name));
        }
        return Sort::concrete(encode_sort_name(&sref.name));
    }
    let args: Vec<Sort> = sref
        .params
        .iter()
        .map(|p| encode_sort_ref_with_vars(p, sort_vars))
        .collect();
    Sort::actual(encode_sort_name(&sref.name), args)
}

fn encode_kore_sort(raw_name: &str) -> Sort {
    if let Some(open) = raw_name.find('{')
        && raw_name.ends_with('}')
    {
        let base = raw_name[..open].trim();
        let inner = &raw_name[open + 1..raw_name.len() - 1];
        let args = split_top_level_commas(inner)
            .into_iter()
            .map(|a| encode_kore_sort(a.trim()))
            .collect::<Vec<_>>();
        return Sort::actual(encode_sort_name(base), args);
    }
    Sort::concrete(encode_sort_name(raw_name))
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (i, b) in s.bytes().enumerate() {
        match b {
            b'{' => depth += 1,
            b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn derive_parametric_default_label(
    module_name: &str,
    lhs_base_sort: &str,
    items: &[SyntaxItem],
) -> Option<String> {
    let mut out = String::new();
    let mut has_terminal = false;
    let mut arg_sorts: Vec<&str> = Vec::new();
    for item in items {
        match item {
            SyntaxItem::Terminal(lit) => {
                out.push_str(lit);
                has_terminal = true;
            }
            SyntaxItem::NonTerminal { sort, .. } => {
                out.push('_');
                arg_sorts.push(sort.name.as_str());
            }
            SyntaxItem::Regex(_) | SyntaxItem::UserList { .. } => return None,
        }
    }
    if !has_terminal && items.len() < 2 {
        return None;
    }
    out.push('_');
    out.push_str(module_name);
    out.push('_');
    out.push_str(lhs_base_sort);
    for arg in arg_sorts {
        out.push('_');
        out.push_str(arg);
    }
    Some(out)
}

fn parse_param_inst_sort_args(attrs: &[OuterAttribute]) -> Vec<Sort> {
    let Some(csv) = extract_outer_attr(attrs, PARAM_INST_ATTR) else {
        return Vec::new();
    };
    csv.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(encode_kore_sort)
        .collect()
}

fn finalize_user_sort_dag(
    user_sort_dag: &mut SortDag,
    user_sort_names: &[String],
    config_cells: &[String],
    needs_bool: bool,
) -> Result<Vec<String>, FrontendError> {
    for sort_name in user_sort_names {
        let _ = user_sort_dag.intern(sort_name);
    }
    for cell_name in config_cells {
        let _ = user_sort_dag.intern(&cell_sort_name(cell_name));
    }
    if needs_bool {
        let _ = user_sort_dag.intern("Bool");
    }
    user_sort_dag.compute_closure()?;

    let mut top_sort_subsorts: Vec<String> = Vec::new();
    let mut edges_to_add: Vec<SortId> = Vec::new();
    if let Some(kitem_id) = user_sort_dag.get("KItem") {
        let k_id = user_sort_dag.get("K");
        for sort_name in user_sort_names {
            if let Some(sort_id) = user_sort_dag.get(sort_name)
                && sort_id != kitem_id
                && k_id != Some(sort_id)
                && !user_sort_dag.is_subsort(kitem_id, sort_id)
                && !user_sort_dag.is_subsort(sort_id, kitem_id)
            {
                edges_to_add.push(sort_id);
                top_sort_subsorts.push(sort_name.clone());
            }
        }
        if !edges_to_add.is_empty() {
            for sort_id in edges_to_add {
                user_sort_dag.add_subsort(sort_id, kitem_id);
            }
            user_sort_dag.compute_closure()?;
        }
    }
    Ok(top_sort_subsorts)
}

fn visible_declares_ite(visible: &[IndexedModule]) -> bool {
    for indexed in visible {
        for sentence in &indexed.module.sentences {
            let OuterSentence::Syntax(decl) = sentence else {
                continue;
            };
            let SyntaxBody::Productions(blocks) = &decl.body else {
                continue;
            };
            for block in blocks {
                for prod in &block.productions {
                    if extract_outer_attr(&prod.attributes, "hook") == Some("KEQUAL.ite")
                        || extract_outer_attr(&prod.attributes, "symbol") == Some("ite")
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn collect_sort_synonyms(visible: &[IndexedModule]) -> FxHashMap<String, String> {
    let mut synonyms = FxHashMap::default();
    for indexed in visible {
        for sentence in &indexed.module.sentences {
            if let OuterSentence::Syntax(SyntaxDecl {
                sort,
                body: SyntaxBody::Synonym { target, .. },
                ..
            }) = sentence
            {
                synonyms.insert(sort.canonical_name(), target.canonical_name());
            }
        }
    }
    synonyms
}

fn resolve_synonym<'a>(synonyms: &'a FxHashMap<String, String>, raw: &'a str) -> &'a str {
    let mut current = raw;
    let mut hops = 0_usize;
    while let Some(next) = synonyms.get(current) {
        current = next.as_str();
        hops += 1;
        if hops > synonyms.len() {
            break;
        }
    }
    current
}

fn collect_sort_metadata(
    visible: &[IndexedModule],
    synonyms: &FxHashMap<String, String>,
) -> BTreeMap<String, SortDeclMeta> {
    let mut meta: BTreeMap<String, SortDeclMeta> = BTreeMap::new();
    for indexed in visible {
        for sentence in &indexed.module.sentences {
            let OuterSentence::Syntax(decl) = sentence else {
                continue;
            };
            if !decl.params.is_empty() {
                continue;
            }
            let raw_name = decl.sort.canonical_name();
            if is_internal_sort_name(&raw_name) {
                continue;
            }
            let canonical = resolve_synonym(synonyms, &raw_name).to_owned();
            let entry = meta.entry(canonical).or_default();
            match &decl.body {
                SyntaxBody::Sort(attrs) | SyntaxBody::Synonym { attributes: attrs, .. } => {
                    merge_sort_attributes(entry, attrs);
                }
                SyntaxBody::Productions(_) => {}
            }
        }
    }
    meta
}

fn merge_sort_attributes(entry: &mut SortDeclMeta, attrs: &[OuterAttribute]) {
    for attr in attrs {
        if attr.key == "hook"
            && let Some(val) = &attr.value
        {
            entry.hook = Some(val.clone());
        } else if !entry.attributes.contains(attr) {
            entry.attributes.push(attr.clone());
        }
    }
}

fn strip_k_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0_usize;
    let mut in_string = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push_str(&src[i..i + 2]);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            let ch_len = src[i..].chars().next().map_or(1, char::len_utf8);
            out.push_str(&src[i..i + ch_len]);
            i += ch_len;
            continue;
        }
        if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
            continue;
        }
        let ch_len = src[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&src[i..i + ch_len]);
        i += ch_len;
    }
    out
}

fn find_matching_xml_close(src: &str, body_start: usize, tag_name: &str) -> Option<(usize, usize)> {
    let bytes = src.as_bytes();
    let mut depth = 1_usize;
    let mut scan = body_start;
    let mut in_str = false;
    while scan < bytes.len() {
        let b = bytes[scan];
        if in_str {
            if b == b'\\' {
                scan = (scan + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            scan += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            scan += 1;
            continue;
        }
        if b == b'<' && scan + 1 < bytes.len() {
            if bytes[scan + 1] == b'/' {
                let c_start = scan + 2;
                let mut c_end = c_start;
                while c_end < bytes.len() && is_xml_tag_char(bytes[c_end]) {
                    c_end += 1;
                }
                if c_end < bytes.len() && bytes[c_end] == b'>' && src[c_start..c_end] == *tag_name {
                    depth -= 1;
                    if depth == 0 {
                        return Some((scan, c_end + 1));
                    }
                    scan = c_end + 1;
                    continue;
                }
            } else if bytes[scan + 1].is_ascii_alphabetic() {
                let o_start = scan + 1;
                let mut o_end = o_start;
                while o_end < bytes.len() && is_xml_tag_char(bytes[o_end]) {
                    o_end += 1;
                }
                if src[o_start..o_end] == *tag_name
                    && o_end < bytes.len()
                    && (bytes[o_end] == b'>' || bytes[o_end].is_ascii_whitespace())
                {
                    depth += 1;
                }
            }
        }
        scan += 1;
    }
    None
}

const fn is_xml_tag_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'-' || b == b'_'
}

fn parse_xml_cell_elements(src: &str) -> Option<Vec<(String, String)>> {
    parse_xml_cell_elements_with_attrs(src)
        .map(|cells| cells.into_iter().map(|(name, _, body)| (name, body)).collect())
}

fn parse_xml_cell_elements_with_attrs(src: &str) -> Option<Vec<(String, String, String)>> {
    let bytes = src.as_bytes();
    let mut idx = 0_usize;
    let mut cells = Vec::new();
    while idx < bytes.len() {
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if idx >= bytes.len() {
            break;
        }
        if bytes[idx] != b'<' || idx + 1 >= bytes.len() || !bytes[idx + 1].is_ascii_alphabetic() {
            return None;
        }
        let tag_start = idx + 1;
        let mut tag_end = tag_start;
        while tag_end < bytes.len() && is_xml_tag_char(bytes[tag_end]) {
            tag_end += 1;
        }
        let tag_name = src[tag_start..tag_end].to_owned();
        let mut open_close = tag_end;
        let mut in_str = false;
        while open_close < bytes.len() {
            let b = bytes[open_close];
            if in_str {
                if b == b'\\' {
                    open_close = (open_close + 2).min(bytes.len());
                    continue;
                }
                if b == b'"' {
                    in_str = false;
                }
            } else if b == b'"' {
                in_str = true;
            } else if b == b'>' {
                break;
            }
            open_close += 1;
        }
        if open_close >= bytes.len() {
            return None;
        }
        let body_start = open_close + 1;
        let (cs, ce) = find_matching_xml_close(src, body_start, &tag_name)?;
        let attrs = src[tag_end..open_close].to_owned();
        cells.push((tag_name, attrs, src[body_start..cs].trim().to_owned()));
        idx = ce;
    }
    (!cells.is_empty()).then_some(cells)
}

fn contains_config_var(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0_usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i = (i + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'$' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_uppercase() {
            return true;
        }
        i += 1;
    }
    false
}

fn is_signed_int_literal(text: &str) -> bool {
    let digits = text
        .strip_prefix('-')
        .or_else(|| text.strip_prefix('+'))
        .unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

fn is_quoted_string_literal(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return false;
    }
    let mut idx = 1_usize;
    while idx < bytes.len() - 1 {
        if bytes[idx] == b'\\' {
            if idx + 1 >= bytes.len() - 1 {
                return false;
            }
            idx += 2;
        } else if bytes[idx] == b'"' {
            return false;
        } else {
            idx += 1;
        }
    }
    true
}

enum LazyLeafExprParser {
    Uninitialized,
    Ready(Box<(Grammar, Lexer, SortId)>),
    Unavailable,
}

struct LeafInitSortInferrer<'a> {
    base_grammar: &'a Grammar,
    user_outer_modules: &'a [OuterModule],
    sort_meta: &'a BTreeMap<String, SortDeclMeta>,
    has_ite: bool,
    expr_parser: LazyLeafExprParser,
}

impl<'a> LeafInitSortInferrer<'a> {
    const fn new(
        base_grammar: &'a Grammar,
        user_outer_modules: &'a [OuterModule],
        sort_meta: &'a BTreeMap<String, SortDeclMeta>,
        has_ite: bool,
    ) -> Self {
        Self {
            base_grammar,
            user_outer_modules,
            sort_meta,
            has_ite,
            expr_parser: LazyLeafExprParser::Uninitialized,
        }
    }

    fn infer(&mut self, cell_name: &str, init_expr: &str) -> String {
        if let Some(fast) = infer_leaf_cell_sort_fast(cell_name, init_expr, self.base_grammar) {
            return fast;
        }
        if let Some(parsed_sort) = self.infer_by_grammar_parse(init_expr.trim()) {
            return parsed_sort;
        }
        if self.base_grammar.sort_dag.get("K").is_some() {
            "K".to_owned()
        } else {
            "KItem".to_owned()
        }
    }

    fn infer_by_grammar_parse(&mut self, trimmed: &str) -> Option<String> {
        if trimmed.is_empty() {
            return None;
        }
        if matches!(self.expr_parser, LazyLeafExprParser::Uninitialized) {
            self.expr_parser = match build_leaf_init_expr_parser(
                self.base_grammar,
                self.user_outer_modules,
                self.sort_meta,
                self.has_ite,
            ) {
                Some(built) => LazyLeafExprParser::Ready(Box::new(built)),
                None => LazyLeafExprParser::Unavailable,
            };
        }
        let LazyLeafExprParser::Ready(ref parser) = self.expr_parser else {
            return None;
        };
        let (expr_grammar, expr_lexer, root_sort) = parser.as_ref();
        let (rewritten, _) = rewrite_config_vars_for_parse(trimmed);
        let mut cache = expr_lexer.create_cache();
        let mut tokens = Vec::new();
        expr_lexer
            .tokenize_into(&rewritten, &mut cache, &mut tokens)
            .ok()?;
        let tree =
            parse_tokens_with_fallback(expr_grammar, &tokens, &rewritten, *root_sort).ok()?;
        let core_id = unwrap_rule_root_and_injections(expr_grammar, &tree, tree.root);
        let TreeNodeKind::Apply { sort, .. } = &tree.node(core_id).kind else {
            return None;
        };
        let sort_name = expr_grammar.sort_dag.name(*sort);
        if is_internal_sort_name(sort_name) {
            None
        } else {
            Some(sort_name.to_owned())
        }
    }
}

fn build_leaf_init_expr_parser(
    base_grammar: &Grammar,
    user_outer_modules: &[OuterModule],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
    has_ite: bool,
) -> Option<(Grammar, Lexer, SortId)> {
    let mut local_meta = sort_meta.clone();
    let (user_sort_names, _) =
        collect_user_sorts_and_meta(base_grammar, &[], false, false, &mut local_meta);
    let mut user_sort_dag = base_grammar.sort_dag.clone();
    let top_sort_subsorts =
        finalize_user_sort_dag(&mut user_sort_dag, &user_sort_names, &[], false).ok()?;
    let synthetic_mod = build_rule_syntax_module(
        base_grammar,
        &user_sort_dag,
        &user_sort_names,
        &local_meta,
        &top_sort_subsorts,
        &[],
        None,
        &FxHashSet::default(),
        has_ite,
    );
    let mut modules = user_outer_modules.to_vec();
    modules.push(synthetic_mod);
    let expr_grammar = Grammar::from_flat_modules(&modules).ok()?;
    let expr_lexer = Lexer::from_grammar(&expr_grammar).ok()?;
    let root_sort = expr_grammar.sort_dag.get(RULE_ROOT_SORT)?;
    Some((expr_grammar, expr_lexer, root_sort))
}

fn unwrap_rule_root_and_injections(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    mut current: TreeNodeId,
) -> TreeNodeId {
    loop {
        let TreeNodeKind::Apply { prod, children, .. } = &tree.node(current).kind else {
            return current;
        };
        let prod_def = &grammar.productions[prod.index()];
        if (prod_def.label.as_deref() == Some(RULE_ROOT_LABEL)
            || prod_def.flags.is_subsort_injection())
            && children.len() == 1
        {
            current = children[0];
            continue;
        }
        if prod_def.flags.is_bracket()
            && let Some(child_id) = prod_def
                .items
                .iter()
                .enumerate()
                .find_map(|(i, it)| matches!(it, GrammarItem::NonTerminal(_)).then_some(children[i]))
        {
            current = child_id;
            continue;
        }
        return current;
    }
}

fn infer_leaf_cell_sort_fast(
    cell_name: &str,
    init_expr: &str,
    base_grammar: &Grammar,
) -> Option<String> {
    if cell_name == "k" {
        return Some("K".to_owned());
    }
    if cell_name == "generatedCounter" {
        return Some("Int".to_owned());
    }
    let trimmed = init_expr.trim();
    match trimmed {
        ".K" => return Some("K".to_owned()),
        ".Map" => return Some("Map".to_owned()),
        ".List" => return Some("List".to_owned()),
        ".Set" => return Some("Set".to_owned()),
        "true" | "false" if base_grammar.sort_dag.get("Bool").is_some() => {
            return Some("Bool".to_owned());
        }
        _ => {}
    }
    if let Some(rest) = trimmed.strip_prefix('$')
        && let Some((_, sort_part)) = rest.split_once(':')
    {
        let sort_name = sort_part.trim().trim_start_matches(':').trim();
        if base_grammar.sort_dag.get(sort_name).is_some() {
            return Some(sort_name.to_owned());
        }
    }
    if is_signed_int_literal(trimmed) && base_grammar.sort_dag.get("Int").is_some() {
        return Some("Int".to_owned());
    }
    if is_quoted_string_literal(trimmed) && base_grammar.sort_dag.get("String").is_some() {
        return Some("String".to_owned());
    }
    for prod in &base_grammar.productions {
        if prod.arity == 0
            && prod.items.len() == 1
            && let GrammarItem::Terminal(tok_id) = prod.items[0]
            && let crate::grammar::TokenPattern::Literal(lit) =
                &base_grammar.tokens[tok_id.index()].pattern
            && lit == trimmed
        {
            let lhs = base_grammar.sort_dag.name(prod.lhs);
            if !is_internal_sort_name(lhs) {
                return Some(lhs.to_owned());
            }
        }
    }
    None
}

fn build_config_cell(
    name: String,
    body: String,
    inferrer: &mut LeafInitSortInferrer<'_>,
) -> Result<ConfigCell, FrontendError> {
    let sort_name = cell_sort_name(&name);
    if let Some(child_pairs) = parse_xml_cell_elements(&body) {
        let children: Vec<ConfigCell> = child_pairs
            .into_iter()
            .map(|(cname, cbody)| build_config_cell(cname, cbody, inferrer))
            .collect::<Result<_, _>>()?;
        let has_config_var = children.iter().any(|c| c.has_config_var);
        return Ok(ConfigCell {
            name,
            sort_name,
            kind: ConfigCellKind::Container { children },
            has_config_var,
        });
    }
    let bytes = body.trim_start().as_bytes();
    if bytes.first() == Some(&b'<') && bytes.get(1).is_some_and(u8::is_ascii_alphabetic) {
        return Err(FrontendError::Lowering(format!(
            "malformed configuration cell `<{name}>`: nested XML cells are not well-formed"
        )));
    }
    if body.trim().is_empty() {
        return Err(FrontendError::Lowering(format!(
            "configuration cell `<{name}>` has an empty initializer"
        )));
    }
    let content_sort_name = inferrer.infer(&name, &body);
    let has_config_var = contains_config_var(&body);
    Ok(ConfigCell {
        name,
        sort_name,
        kind: ConfigCellKind::Leaf {
            init_expr: body,
            content_sort_name,
        },
        has_config_var,
    })
}

fn register_config_cell_meta(
    cell: &ConfigCell,
    by_name: &mut FxHashMap<String, ConfigCellMeta>,
    ordered: &mut Vec<String>,
) {
    let (content_sort_name, children) = match &cell.kind {
        ConfigCellKind::Container { children } => (
            None,
            children.iter().map(|c| c.name.clone()).collect(),
        ),
        ConfigCellKind::Leaf {
            content_sort_name, ..
        } => (Some(content_sort_name.clone()), Vec::new()),
    };
    ordered.push(cell.name.clone());
    by_name.insert(
        cell.name.clone(),
        ConfigCellMeta {
            sort_name: cell.sort_name.clone(),
            content_sort_name,
            children,
        },
    );
    if let ConfigCellKind::Container { children } = &cell.kind {
        for child in children {
            register_config_cell_meta(child, by_name, ordered);
        }
    }
}

fn parse_configuration_tree(
    bubbles: &[BubbleWorkItem],
    base_grammar: &Grammar,
    user_outer_modules: &[OuterModule],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
    has_ite: bool,
    default_configuration: bool,
) -> Result<Option<ConfigTree>, FrontendError> {
    let mut config_bubbles = bubbles
        .iter()
        .filter(|b| b.bubble.kind == BubbleKind::Configuration);
    let stripped = match (config_bubbles.next(), config_bubbles.next()) {
        (Some(_), Some(_)) => {
            return Err(FrontendError::Lowering(
                "multiple `configuration` declarations are not supported (kayo-k-frontend fails closed)"
                    .to_owned(),
            ));
        }
        (Some(config_bubble), None) => strip_k_comments(&config_bubble.bubble.body),
        (None, _) if default_configuration => DEFAULT_CONFIGURATION_BODY.to_owned(),
        (None, _) => return Ok(None),
    };
    reject_unsupported_configuration_xml_attrs(stripped.trim())?;
    let Some(top_cells) = parse_xml_cell_elements(stripped.trim()) else {
        return Err(FrontendError::Lowering(format!(
            "malformed `configuration` declaration: expected well-formed XML cells, found `{}`",
            stripped.trim()
        )));
    };
    let mut inferrer =
        LeafInitSortInferrer::new(base_grammar, user_outer_modules, sort_meta, has_ite);
    let mut user_children: Vec<ConfigCell> = top_cells
        .into_iter()
        .map(|(name, body)| build_config_cell(name, body, &mut inferrer))
        .collect::<Result<_, _>>()?;
    if base_grammar.sort_dag.get("Int").is_some() {
        user_children.push(ConfigCell {
            name: "generatedCounter".to_owned(),
            sort_name: cell_sort_name("generatedCounter"),
            kind: ConfigCellKind::Leaf {
                init_expr: "0".to_owned(),
                content_sort_name: "Int".to_owned(),
            },
            has_config_var: false,
        });
    }
    let has_config_var = user_children.iter().any(|c| c.has_config_var);
    let root = ConfigCell {
        name: "generatedTop".to_owned(),
        sort_name: cell_sort_name("generatedTop"),
        kind: ConfigCellKind::Container {
            children: user_children,
        },
        has_config_var,
    };
    let mut cells_by_name = FxHashMap::default();
    let mut ordered_cells = Vec::new();
    register_config_cell_meta(&root, &mut cells_by_name, &mut ordered_cells);
    Ok(Some(ConfigTree {
        root,
        cells_by_name,
        ordered_cells,
    }))
}

const DEFAULT_CONFIGURATION_BODY: &str = "<k> $PGM:K </k>";
const SUPPORTED_CONFIGURATION_XML_ATTRS: [&str; 2] = ["color", "colors"];

fn parse_configuration_xml_attr_keys<'s>(
    tag_name: &str,
    attrs: &'s str,
) -> Result<Vec<&'s str>, FrontendError> {
    let malformed = || {
        FrontendError::Lowering(format!(
            "malformed attribute list `{}` on configuration cell `<{tag_name}>`",
            attrs.trim()
        ))
    };
    let bytes = attrs.as_bytes();
    let mut keys = Vec::new();
    let mut idx = 0_usize;
    loop {
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if idx >= bytes.len() {
            return Ok(keys);
        }
        let key_start = idx;
        while idx < bytes.len() && is_xml_tag_char(bytes[idx]) {
            idx += 1;
        }
        if idx == key_start {
            return Err(malformed());
        }
        let key = &attrs[key_start..idx];
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if bytes.get(idx) != Some(&b'=') {
            return Err(malformed());
        }
        idx += 1;
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if bytes.get(idx) != Some(&b'"') {
            return Err(malformed());
        }
        idx += 1;
        loop {
            match bytes.get(idx) {
                None => return Err(malformed()),
                Some(b'\\') => idx += 2,
                Some(b'"') => {
                    idx += 1;
                    break;
                }
                Some(_) => idx += 1,
            }
        }
        keys.push(key);
    }
}

fn reject_unsupported_configuration_xml_attrs(src: &str) -> Result<(), FrontendError> {
    let Some(cells) = parse_xml_cell_elements_with_attrs(src) else {
        return Ok(());
    };
    for (tag_name, attrs, body) in cells {
        for key in parse_configuration_xml_attr_keys(&tag_name, &attrs)? {
            if !SUPPORTED_CONFIGURATION_XML_ATTRS.contains(&key) {
                return Err(FrontendError::Lowering(format!(
                    "unsupported K configuration cell attribute `{key}` on `<{tag_name}>` (kayo-k-frontend fails closed)"
                )));
            }
        }
        reject_unsupported_configuration_xml_attrs(&body)?;
    }
    Ok(())
}

fn extract_config_cells(bubbles: &[BubbleWorkItem]) -> Vec<String> {
    let mut seen = FxHashSet::default();
    let mut cells = Vec::new();
    for item in bubbles {
        if item.bubble.kind != BubbleKind::Configuration {
            continue;
        }
        let bytes = item.bubble.body.as_bytes();
        let mut idx = 0_usize;
        while idx < bytes.len() {
            if bytes[idx] == b'<'
                && idx + 1 < bytes.len()
                && bytes[idx + 1] != b'/'
                && bytes[idx + 1].is_ascii_alphabetic()
            {
                let start = idx + 1;
                let mut end = start;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'-' || bytes[end] == b'_')
                {
                    end += 1;
                }
                if end < bytes.len() && bytes[end] == b'>' {
                    let tag = &item.bubble.body[start..end];
                    if seen.insert(tag.to_owned()) {
                        cells.push(tag.to_owned());
                    }
                    idx = end + 1;
                    continue;
                }
            }
            idx += 1;
        }
    }
    cells
}

#[expect(
    clippy::too_many_arguments,
    reason = "assembles the synthetic rule-parsing syntax module from resolved user grammar metadata"
)]
fn build_rule_syntax_module(
    base_grammar: &Grammar,
    user_sort_dag: &SortDag,
    user_sort_names: &[String],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
    top_sort_subsorts: &[String],
    config_cells: &[String],
    config_tree: Option<&ConfigTree>,
    referenced_backticks: &FxHashSet<String>,
    has_ite: bool,
) -> OuterModule {
    let mut sentences = Vec::new();
    push_top_sort_injections(&mut sentences, top_sort_subsorts);
    push_kseq_syntax(&mut sentences, base_grammar, user_sort_names);
    push_user_list_rule_syntax(&mut sentences, base_grammar);
    push_sort_predicates_and_projections(&mut sentences, base_grammar, user_sort_names);
    push_backtick_klabel_syntax(&mut sentences, base_grammar, referenced_backticks);
    push_hash_token_syntax(&mut sentences, base_grammar, user_sort_names, sort_meta);
    push_cast_syntax(&mut sentences, user_sort_names);
    push_proj_brace_syntax(&mut sentences, user_sort_names);
    push_default_brackets(&mut sentences, base_grammar, user_sort_names);
    if has_ite && user_sort_names.iter().any(|s| s == "Bool") {
        push_ite_syntax(&mut sentences, user_sort_names);
    }
    push_variable_syntax(&mut sentences, user_sort_names);
    push_krewrite_syntax(&mut sentences, user_sort_names);
    push_cell_syntax(&mut sentences, config_cells, config_tree);
    push_rule_root_syntax(&mut sentences, user_sort_dag, user_sort_names);

    OuterModule {
        name: RULE_GRAMMAR_MODULE.to_owned(),
        attributes: Vec::new(),
        imports: Vec::new(),
        sentences,
        span: Span::default(),
    }
}

fn push_top_sort_injections(sentences: &mut Vec<OuterSentence>, subsorts: &[String]) {
    if subsorts.is_empty() {
        return;
    }
    let productions: Vec<SyntaxProduction> = subsorts
        .iter()
        .map(|sub| SyntaxProduction {
            items: vec![SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(sub.clone()),
            }],
            attributes: Vec::new(),
            span: Span::default(),
        })
        .collect();
    sentences.push(OuterSentence::Syntax(SyntaxDecl {
        name: None,
        params: Vec::new(),
        sort: SortRef::simple("KItem"),
        body: SyntaxBody::Productions(vec![PriorityBlock {
            associativity: Associativity::Unspecified,
            productions,
            span: Span::default(),
        }]),
        span: Span::default(),
    }));
}

fn push_kseq_syntax(
    sentences: &mut Vec<OuterSentence>,
    base_grammar: &Grammar,
    user_sort_names: &[String],
) {
    if !user_sort_names.iter().any(|s| s == "K") {
        return;
    }
    let mut prods = Vec::new();
    if base_grammar.productions_for_label("#EmptyK").is_empty() {
        prods.push(SyntaxProduction {
            items: vec![SyntaxItem::Terminal(".K".to_owned())],
            attributes: vec![OuterAttribute {
                key: "symbol".to_owned(),
                value: Some("#EmptyK".to_owned()),
            }],
            span: Span::default(),
        });
    }
    if base_grammar.productions_for_label("#KSequence").is_empty() {
        prods.push(SyntaxProduction {
            items: vec![
                SyntaxItem::NonTerminal {
                    name: None,
                    sort: SortRef::simple("K"),
                },
                SyntaxItem::Terminal("~>".to_owned()),
                SyntaxItem::NonTerminal {
                    name: None,
                    sort: SortRef::simple("K"),
                },
            ],
            attributes: vec![
                OuterAttribute {
                    key: "symbol".to_owned(),
                    value: Some("#KSequence".to_owned()),
                },
                OuterAttribute {
                    key: "left".to_owned(),
                    value: None,
                },
            ],
            span: Span::default(),
        });
    }
    if !prods.is_empty() {
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple("K"),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: prods,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_user_list_rule_syntax(sentences: &mut Vec<OuterSentence>, base_grammar: &Grammar) {
    let mut seen_list_sorts: FxHashSet<&str> = FxHashSet::default();
    for ul in &base_grammar.user_lists {
        let list_name = base_grammar.sort_dag.name(ul.list_sort);
        if is_internal_sort_name(list_name) || !seen_list_sorts.insert(list_name) {
            continue;
        }
        let elem_name = base_grammar.sort_dag.name(ul.elem_sort);
        let mut prods = Vec::new();
        prods.push(SyntaxProduction {
            items: vec![SyntaxItem::Terminal(format!(".{list_name}"))],
            attributes: vec![OuterAttribute {
                key: "klabel".to_owned(),
                value: Some(format!("{LIST_NIL_LABEL_PREFIX}{list_name}")),
            }],
            span: Span::default(),
        });
        if !ul.non_empty {
            let mut items = vec![SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(elem_name.to_owned()),
            }];
            if !ul.separator.is_empty() {
                items.push(SyntaxItem::Terminal(ul.separator.clone()));
            }
            items.push(SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(list_name.to_owned()),
            });
            prods.push(SyntaxProduction {
                items,
                attributes: vec![
                    OuterAttribute {
                        key: "klabel".to_owned(),
                        value: Some(format!("{LIST_CONS_LABEL_PREFIX}{list_name}")),
                    },
                    OuterAttribute {
                        key: "avoid".to_owned(),
                        value: None,
                    },
                ],
                span: Span::default(),
            });
        }
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(list_name.to_owned()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: prods,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_sort_predicates_and_projections(
    sentences: &mut Vec<OuterSentence>,
    base_grammar: &Grammar,
    user_sort_names: &[String],
) {
    if !user_sort_names.iter().any(|s| s == "Bool") || !user_sort_names.iter().any(|s| s == "K") {
        return;
    }
    let mut is_prods = Vec::new();
    for sort_name in user_sort_names {
        if sort_name.contains('{') {
            continue;
        }
        let is_lbl = format!("is{sort_name}");
        if base_grammar.productions_for_label(&is_lbl).is_empty() {
            is_prods.push(SyntaxProduction {
                items: vec![
                    SyntaxItem::Terminal(is_lbl.clone()),
                    SyntaxItem::Terminal("(".to_owned()),
                    SyntaxItem::NonTerminal {
                        name: None,
                        sort: SortRef::simple("K"),
                    },
                    SyntaxItem::Terminal(")".to_owned()),
                ],
                attributes: vec![
                    OuterAttribute {
                        key: "function".to_owned(),
                        value: None,
                    },
                    OuterAttribute {
                        key: "total".to_owned(),
                        value: None,
                    },
                    OuterAttribute {
                        key: "symbol".to_owned(),
                        value: Some(is_lbl),
                    },
                ],
                span: Span::default(),
            });
        }

        let proj_lbl = format!("project:{sort_name}");
        if base_grammar.productions_for_label(&proj_lbl).is_empty() {
            sentences.push(OuterSentence::Syntax(SyntaxDecl {
                name: None,
                params: Vec::new(),
                sort: SortRef::simple(sort_name.clone()),
                body: SyntaxBody::Productions(vec![PriorityBlock {
                    associativity: Associativity::Unspecified,
                    productions: vec![SyntaxProduction {
                        items: vec![
                            SyntaxItem::Terminal(proj_lbl.clone()),
                            SyntaxItem::Terminal("(".to_owned()),
                            SyntaxItem::NonTerminal {
                                name: None,
                                sort: SortRef::simple("K"),
                            },
                            SyntaxItem::Terminal(")".to_owned()),
                        ],
                        attributes: vec![
                            OuterAttribute {
                                key: "function".to_owned(),
                                value: None,
                            },
                            OuterAttribute {
                                key: "symbol".to_owned(),
                                value: Some(proj_lbl),
                            },
                        ],
                        span: Span::default(),
                    }],
                    span: Span::default(),
                }]),
                span: Span::default(),
            }));
        }
    }
    if !is_prods.is_empty() {
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple("Bool"),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: is_prods,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

pub(crate) fn collect_backtick_labels_in_text(raw: &str, labels: &mut FxHashSet<String>) {
    let text = raw.as_bytes();
    let mut i = 0_usize;
    let mut in_str = false;
    while i < text.len() {
        let b = text[i];
        if in_str {
            if b == b'\\' {
                i = (i + 2).min(text.len());
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'`' {
            let start = i + 1;
            let mut end = start;
            while end < text.len() && text[end] != b'`' && text[end] != b'\n' {
                end += 1;
            }
            if end < text.len() && text[end] == b'`' && end > start {
                labels.insert(raw[start..end].to_owned());
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn collect_referenced_backtick_labels(bubbles: &[BubbleWorkItem]) -> FxHashSet<String> {
    let mut labels = FxHashSet::default();
    for item in bubbles {
        collect_backtick_labels_in_text(&item.bubble.raw_content, &mut labels);
    }
    labels
}

fn is_plain_functional_production(grammar: &Grammar, prod: &crate::grammar::Production, label: &str) -> bool {
    if prod.flags.is_only_label() || extract_outer_attr(&prod.attributes, PARAM_INST_ATTR).is_some() {
        return false;
    }
    let Some(GrammarItem::Terminal(head_tok)) = prod.items.first() else {
        return false;
    };
    let crate::grammar::TokenPattern::Literal(head_lit) = &grammar.tokens[head_tok.index()].pattern
    else {
        return false;
    };
    if head_lit != label {
        return false;
    }
    if prod.arity == 0 {
        return prod.items.len() == 1 || prod.items.len() == 3;
    }
    prod.items.len() == usize::from(prod.arity) * 2 + 2
        && matches!(
            prod.items.get(1),
            Some(GrammarItem::Terminal(t))
                if matches!(&grammar.tokens[t.index()].pattern, crate::grammar::TokenPattern::Literal(l) if l == "(")
        )
        && matches!(
            prod.items.last(),
            Some(GrammarItem::Terminal(t))
                if matches!(&grammar.tokens[t.index()].pattern, crate::grammar::TokenPattern::Literal(l) if l == ")")
        )
}

fn push_backtick_entry(
    seen: &mut FxHashSet<(String, String, Vec<String>)>,
    by_lhs: &mut BTreeMap<String, Vec<SyntaxProduction>>,
    lhs_name: String,
    label: &str,
    arg_sorts: Vec<String>,
    param_inst: Option<String>,
) {
    if !seen.insert((lhs_name.clone(), label.to_owned(), arg_sorts.clone())) {
        return;
    }
    let tok_lit = format!("`{label}`");
    let klabel_val = format!("{BACKTICK_LABEL_PREFIX}{label}");
    let mut base_attrs = vec![OuterAttribute {
        key: "klabel".to_owned(),
        value: Some(klabel_val),
    }];
    if let Some(p_csv) = param_inst {
        base_attrs.push(OuterAttribute {
            key: PARAM_INST_ATTR.to_owned(),
            value: Some(p_csv),
        });
    }
    if arg_sorts.is_empty() {
        by_lhs.entry(lhs_name.clone()).or_default().push(SyntaxProduction {
            items: vec![
                SyntaxItem::Terminal(tok_lit.clone()),
                SyntaxItem::Terminal("(".to_owned()),
                SyntaxItem::Terminal(")".to_owned()),
            ],
            attributes: base_attrs.clone(),
            span: Span::default(),
        });
        by_lhs.entry(lhs_name).or_default().push(SyntaxProduction {
            items: vec![
                SyntaxItem::Terminal(tok_lit),
                SyntaxItem::Terminal("(".to_owned()),
                SyntaxItem::Terminal(".KList".to_owned()),
                SyntaxItem::Terminal(")".to_owned()),
            ],
            attributes: base_attrs,
            span: Span::default(),
        });
    } else {
        let mut items = Vec::with_capacity(arg_sorts.len() * 2 + 2);
        items.push(SyntaxItem::Terminal(tok_lit));
        items.push(SyntaxItem::Terminal("(".to_owned()));
        for (idx, arg_sort) in arg_sorts.into_iter().enumerate() {
            if idx > 0 {
                items.push(SyntaxItem::Terminal(",".to_owned()));
            }
            items.push(SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(arg_sort),
            });
        }
        items.push(SyntaxItem::Terminal(")".to_owned()));
        by_lhs.entry(lhs_name).or_default().push(SyntaxProduction {
            items,
            attributes: base_attrs,
            span: Span::default(),
        });
    }
}

fn push_backtick_klabel_syntax(
    sentences: &mut Vec<OuterSentence>,
    base_grammar: &Grammar,
    referenced_backticks: &FxHashSet<String>,
) {
    let mut seen: FxHashSet<(String, String, Vec<String>)> = FxHashSet::default();
    let mut by_lhs: BTreeMap<String, Vec<SyntaxProduction>> = BTreeMap::new();

    for ul in &base_grammar.user_lists {
        let list_name = base_grammar.sort_dag.name(ul.list_sort);
        if is_internal_sort_name(list_name) {
            continue;
        }
        let elem_name = base_grammar.sort_dag.name(ul.elem_sort);
        push_backtick_entry(
            &mut seen,
            &mut by_lhs,
            list_name.to_owned(),
            &ul.cons_label,
            vec![elem_name.to_owned(), list_name.to_owned()],
            None,
        );
    }

    for prod in &base_grammar.productions {
        let lhs_name = base_grammar.sort_dag.name(prod.lhs);
        if is_internal_sort_name(lhs_name)
            || prod.flags.is_bracket()
            || prod.flags.is_subsort_injection()
            || prod.flags.is_token()
            || prod.flags.is_user_list_cons()
            || prod.flags.is_user_list_nil()
            || prod.flags.is_user_list_single()
            || is_synthetic_production_label(prod.label.as_deref())
        {
            continue;
        }
        let Some(label) = prod.label.as_deref() else {
            continue;
        };
        if label.contains('`') || label.is_empty() {
            continue;
        }
        if is_plain_functional_production(base_grammar, prod, label)
            && !referenced_backticks.contains(label)
        {
            continue;
        }
        let arg_sorts: Vec<String> = prod
            .items
            .iter()
            .filter_map(|item| match item {
                GrammarItem::NonTerminal(nt) => Some(base_grammar.sort_dag.name(*nt).to_owned()),
                GrammarItem::Terminal(_) => None,
            })
            .collect();
        let param_inst = extract_outer_attr(&prod.attributes, PARAM_INST_ATTR).map(str::to_owned);
        push_backtick_entry(
            &mut seen,
            &mut by_lhs,
            lhs_name.to_owned(),
            label,
            arg_sorts,
            param_inst,
        );
    }

    for (lhs_name, productions) in by_lhs {
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(lhs_name),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_hash_token_syntax(
    sentences: &mut Vec<OuterSentence>,
    base_grammar: &Grammar,
    user_sort_names: &[String],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
) {
    let mut token_sorts: FxHashSet<&str> = FxHashSet::default();
    for prod in &base_grammar.productions {
        if prod.flags.is_token() {
            token_sorts.insert(base_grammar.sort_dag.name(prod.lhs));
        }
    }
    for sort_name in user_sort_names {
        let is_domain_sort = token_sorts.contains(sort_name.as_str())
            || sort_meta
                .get(sort_name)
                .is_some_and(|m| m.hook.is_some())
            || sort_name == "KConfigVar"
            || sort_name.starts_with("MInt{");
        if !is_domain_sort {
            continue;
        }
        let escaped = escape_regex_literal(sort_name);
        let regex = format!(
            r#"#token[ \t\r\n]*\([ \t\r\n]*"(?:[^"\\]|\\.)*"[ \t\r\n]*,[ \t\r\n]*"{escaped}"[ \t\r\n]*\)"#
        );
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![SyntaxProduction {
                    items: vec![SyntaxItem::Regex(regex)],
                    attributes: vec![
                        OuterAttribute {
                            key: "token".to_owned(),
                            value: None,
                        },
                        OuterAttribute {
                            key: "klabel".to_owned(),
                            value: Some(format!("{HASH_TOKEN_LABEL_PREFIX}{sort_name}")),
                        },
                    ],
                    span: Span::default(),
                }],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_cast_syntax(sentences: &mut Vec<OuterSentence>, user_sort_names: &[String]) {
    for sort_name in user_sort_names {
        let klabel = format!("{CAST_EXACT_LABEL_PREFIX}{sort_name}");
        let prods = vec![
            SyntaxProduction {
                items: vec![
                    SyntaxItem::NonTerminal {
                        name: None,
                        sort: SortRef::simple(sort_name.clone()),
                    },
                    SyntaxItem::Terminal(format!("::{sort_name}")),
                ],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(klabel.clone()),
                }],
                span: Span::default(),
            },
            SyntaxProduction {
                items: vec![
                    SyntaxItem::NonTerminal {
                        name: None,
                        sort: SortRef::simple(sort_name.clone()),
                    },
                    SyntaxItem::Terminal(format!(":{sort_name}")),
                ],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(klabel),
                }],
                span: Span::default(),
            },
        ];
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: prods,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_proj_brace_syntax(sentences: &mut Vec<OuterSentence>, user_sort_names: &[String]) {
    if !user_sort_names.iter().any(|s| s == "K") {
        return;
    }
    for sort_name in user_sort_names {
        let klabel = format!("{PROJ_BRACE_LABEL_PREFIX}{sort_name}");
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![SyntaxProduction {
                    items: vec![
                        SyntaxItem::Terminal("{".to_owned()),
                        SyntaxItem::NonTerminal {
                            name: None,
                            sort: SortRef::simple("K"),
                        },
                        SyntaxItem::Terminal("}".to_owned()),
                        SyntaxItem::Terminal(format!(":>{sort_name}")),
                    ],
                    attributes: vec![OuterAttribute {
                        key: "klabel".to_owned(),
                        value: Some(klabel),
                    }],
                    span: Span::default(),
                }],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_default_brackets(
    sentences: &mut Vec<OuterSentence>,
    base_grammar: &Grammar,
    user_sort_names: &[String],
) {
    for sort_name in user_sort_names {
        if sort_has_paren_bracket(base_grammar, sort_name) {
            continue;
        }
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![SyntaxProduction {
                    items: vec![
                        SyntaxItem::Terminal("(".to_owned()),
                        SyntaxItem::NonTerminal {
                            name: None,
                            sort: SortRef::simple(sort_name.clone()),
                        },
                        SyntaxItem::Terminal(")".to_owned()),
                    ],
                    attributes: vec![OuterAttribute {
                        key: "bracket".to_owned(),
                        value: None,
                    }],
                    span: Span::default(),
                }],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn sort_has_paren_bracket(grammar: &Grammar, sort_name: &str) -> bool {
    let Some(sort_id) = grammar.sort_dag.get(sort_name) else {
        return false;
    };
    grammar.productions_for_lhs(sort_id).iter().any(|&prod_id| {
        let prod = &grammar.productions[prod_id.index()];
        if !prod.flags.is_bracket() || prod.items.len() != 3 {
            return false;
        }
        matches!(
            (prod.items[0], prod.items[1], prod.items[2]),
            (
                GrammarItem::Terminal(open),
                GrammarItem::NonTerminal(inner),
                GrammarItem::Terminal(close),
            ) if inner == sort_id
                && matches!(
                    &grammar.tokens[open.index()].pattern,
                    crate::grammar::TokenPattern::Literal(l) if l == "("
                )
                && matches!(
                    &grammar.tokens[close.index()].pattern,
                    crate::grammar::TokenPattern::Literal(r) if r == ")"
                )
        )
    })
}

fn push_ite_syntax(sentences: &mut Vec<OuterSentence>, user_sort_names: &[String]) {
    for sort_name in user_sort_names {
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![SyntaxProduction {
                    items: vec![
                        SyntaxItem::Terminal("#if".to_owned()),
                        SyntaxItem::NonTerminal {
                            name: None,
                            sort: SortRef::simple("Bool"),
                        },
                        SyntaxItem::Terminal("#then".to_owned()),
                        SyntaxItem::NonTerminal {
                            name: None,
                            sort: SortRef::simple(sort_name.clone()),
                        },
                        SyntaxItem::Terminal("#else".to_owned()),
                        SyntaxItem::NonTerminal {
                            name: None,
                            sort: SortRef::simple(sort_name.clone()),
                        },
                        SyntaxItem::Terminal("#fi".to_owned()),
                    ],
                    attributes: vec![
                        OuterAttribute {
                            key: "function".to_owned(),
                            value: None,
                        },
                        OuterAttribute {
                            key: "total".to_owned(),
                            value: None,
                        },
                        OuterAttribute {
                            key: "klabel".to_owned(),
                            value: Some(format!("{ITE_LABEL_PREFIX}{sort_name}")),
                        },
                    ],
                    span: Span::default(),
                }],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn variable_token_precedence() -> OuterAttribute {
    OuterAttribute {
        key: "prec".to_owned(),
        value: Some("1".to_owned()),
    }
}

fn push_krewrite_syntax(sentences: &mut Vec<OuterSentence>, user_sort_names: &[String]) {
    for sort_name in user_sort_names {
        if sort_name.contains('{') {
            continue;
        }
        let operand = || SyntaxItem::NonTerminal {
            name: None,
            sort: SortRef::simple(sort_name.clone()),
        };
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![SyntaxProduction {
                    items: vec![
                        operand(),
                        SyntaxItem::Terminal("=>".to_owned()),
                        operand(),
                    ],
                    attributes: vec![
                        OuterAttribute {
                            key: "klabel".to_owned(),
                            value: Some(format!("{KREWRITE_LABEL_PREFIX}{sort_name}")),
                        },
                        OuterAttribute {
                            key: "non-assoc".to_owned(),
                            value: None,
                        },
                    ],
                    span: Span::default(),
                }],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_variable_syntax(sentences: &mut Vec<OuterSentence>, user_sort_names: &[String]) {
    sentences.push(OuterSentence::Syntax(SyntaxDecl {
        name: None,
        params: Vec::new(),
        sort: SortRef::simple(VAR_NAME_SORT),
        body: SyntaxBody::Productions(vec![PriorityBlock {
            associativity: Associativity::Unspecified,
            productions: vec![SyntaxProduction {
                items: vec![SyntaxItem::Regex(
                    r"(?:[!?_]?[A-Z][A-Za-z0-9_']*|_)"
                        .to_owned(),
                )],
                attributes: vec![
                    OuterAttribute {
                        key: "token".to_owned(),
                        value: None,
                    },
                    OuterAttribute {
                        key: "klabel".to_owned(),
                        value: Some("$kvar_name".to_owned()),
                    },
                    variable_token_precedence(),
                ],
                span: Span::default(),
            }],
            span: Span::default(),
        }]),
        span: Span::default(),
    }));

    for sort_name in user_sort_names {
        let escaped_sort = escape_regex_literal(sort_name);
        let typed_regex =
            format!(r"(?:[!?_]?[A-Z][A-Za-z0-9_']*|_)[ \t]*::?[ \t]*{escaped_sort}");
        let typed_prod = SyntaxProduction {
            items: vec![SyntaxItem::Regex(typed_regex)],
            attributes: vec![
                OuterAttribute {
                    key: "token".to_owned(),
                    value: None,
                },
                OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(format!("{TYPED_VAR_LABEL_PREFIX}{sort_name}")),
                },
                variable_token_precedence(),
            ],
            span: Span::default(),
        };
        let untyped_prod = SyntaxProduction {
            items: vec![SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(VAR_NAME_SORT),
            }],
            attributes: vec![
                OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(UNTYPED_VAR_LABEL.to_owned()),
                },
                OuterAttribute {
                    key: "avoid".to_owned(),
                    value: None,
                },
            ],
            span: Span::default(),
        };
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(sort_name.clone()),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: vec![typed_prod, untyped_prod],
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

fn push_container_cell_syntax(
    sentences: &mut Vec<OuterSentence>,
    cell_name: &str,
    meta: &ConfigCellMeta,
) {
    let bag_sort = format!("$KCellBag_{cell_name}");
    let mut bag_prods = Vec::with_capacity(meta.children.len() + 2);
    for child_name in &meta.children {
        bag_prods.push(SyntaxProduction {
            items: vec![SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(cell_sort_name(child_name)),
            }],
            attributes: vec![OuterAttribute {
                key: "klabel".to_owned(),
                value: Some(format!("{CELLBAG_ITEM_PREFIX}{cell_name}:{child_name}")),
            }],
            span: Span::default(),
        });
    }
    bag_prods.push(SyntaxProduction {
        items: vec![SyntaxItem::Terminal("...".to_owned())],
        attributes: vec![OuterAttribute {
            key: "klabel".to_owned(),
            value: Some(format!("{CELLBAG_DOTS_PREFIX}{cell_name}")),
        }],
        span: Span::default(),
    });
    bag_prods.push(SyntaxProduction {
        items: vec![
            SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(bag_sort.clone()),
            },
            SyntaxItem::NonTerminal {
                name: None,
                sort: SortRef::simple(bag_sort.clone()),
            },
        ],
        attributes: vec![
            OuterAttribute {
                key: "left".to_owned(),
                value: None,
            },
            OuterAttribute {
                key: "klabel".to_owned(),
                value: Some(format!("{CELLBAG_SEQ_PREFIX}{cell_name}")),
            },
        ],
        span: Span::default(),
    });
    sentences.push(OuterSentence::Syntax(SyntaxDecl {
        name: None,
        params: Vec::new(),
        sort: SortRef::simple(bag_sort.clone()),
        body: SyntaxBody::Productions(vec![PriorityBlock {
            associativity: Associativity::Unspecified,
            productions: bag_prods,
            span: Span::default(),
        }]),
        span: Span::default(),
    }));
    sentences.push(OuterSentence::Syntax(SyntaxDecl {
        name: None,
        params: Vec::new(),
        sort: SortRef::simple(meta.sort_name.clone()),
        body: SyntaxBody::Productions(vec![PriorityBlock {
            associativity: Associativity::Unspecified,
            productions: vec![SyntaxProduction {
                items: vec![
                    SyntaxItem::Terminal(format!("<{cell_name}>")),
                    SyntaxItem::NonTerminal {
                        name: None,
                        sort: SortRef::simple(bag_sort),
                    },
                    SyntaxItem::Terminal(format!("</{cell_name}>")),
                ],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(format!("{CONTAINER_LABEL_PREFIX}{cell_name}")),
                }],
                span: Span::default(),
            }],
            span: Span::default(),
        }]),
        span: Span::default(),
    }));
}

fn push_leaf_cell_syntax(
    sentences: &mut Vec<OuterSentence>,
    cell_name: &str,
    cell_sort: String,
    content_sort: String,
) {
    sentences.push(OuterSentence::Syntax(SyntaxDecl {
        name: None,
        params: Vec::new(),
        sort: SortRef::simple(cell_sort),
        body: SyntaxBody::Productions(vec![PriorityBlock {
            associativity: Associativity::Unspecified,
            productions: vec![SyntaxProduction {
                items: vec![
                    SyntaxItem::Terminal(format!("<{cell_name}>")),
                    SyntaxItem::NonTerminal {
                        name: None,
                        sort: SortRef::simple(content_sort),
                    },
                    SyntaxItem::Terminal(format!("</{cell_name}>")),
                ],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(format!("{CELL_LABEL_PREFIX}{cell_name}")),
                }],
                span: Span::default(),
            }],
            span: Span::default(),
        }]),
        span: Span::default(),
    }));
}

fn push_cell_syntax(
    sentences: &mut Vec<OuterSentence>,
    config_cells: &[String],
    config_tree: Option<&ConfigTree>,
) {
    if let Some(tree) = config_tree {
        for cell_name in &tree.ordered_cells {
            let meta = &tree.cells_by_name[cell_name];
            if let Some(content_sort) = &meta.content_sort_name {
                push_leaf_cell_syntax(
                    sentences,
                    cell_name,
                    meta.sort_name.clone(),
                    content_sort.clone(),
                );
            } else if !meta.children.is_empty() {
                push_container_cell_syntax(sentences, cell_name, meta);
            }
        }
        return;
    }

    for cell_name in config_cells {
        push_leaf_cell_syntax(
            sentences,
            cell_name,
            cell_sort_name(cell_name),
            RULE_ROOT_SORT.to_owned(),
        );
    }
}

fn push_rule_root_syntax(
    sentences: &mut Vec<OuterSentence>,
    user_sort_dag: &SortDag,
    user_sort_names: &[String],
) {
    let mut root_prods = Vec::new();
    for sort_name in user_sort_names {
        let is_maximal = user_sort_dag
            .get(sort_name)
            .is_some_and(|id| user_sort_dag.direct_supersorts(id).is_empty());
        if is_maximal {
            root_prods.push(SyntaxProduction {
                items: vec![SyntaxItem::NonTerminal {
                    name: None,
                    sort: SortRef::simple(sort_name.clone()),
                }],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(RULE_ROOT_LABEL.to_owned()),
                }],
                span: Span::default(),
            });
        }
    }
    if root_prods.is_empty() {
        for sort_name in user_sort_names {
            root_prods.push(SyntaxProduction {
                items: vec![SyntaxItem::NonTerminal {
                    name: None,
                    sort: SortRef::simple(sort_name.clone()),
                }],
                attributes: vec![OuterAttribute {
                    key: "klabel".to_owned(),
                    value: Some(RULE_ROOT_LABEL.to_owned()),
                }],
                span: Span::default(),
            });
        }
    }
    if !root_prods.is_empty() {
        sentences.push(OuterSentence::Syntax(SyntaxDecl {
            name: None,
            params: Vec::new(),
            sort: SortRef::simple(RULE_ROOT_SORT),
            body: SyntaxBody::Productions(vec![PriorityBlock {
                associativity: Associativity::Unspecified,
                productions: root_prods,
                span: Span::default(),
            }]),
            span: Span::default(),
        }));
    }
}

type KoreDeclarationsOutput = (
    Vec<Sentence>,
    FxHashMap<ProductionId, SymbolInfo>,
    FxHashMap<String, SymbolInfo>,
    FxHashMap<SortId, LoweredUserList>,
    Vec<HookId>,
);

#[expect(
    clippy::too_many_arguments,
    reason = "top-level declaration emission coordinating sorts, subsorts, symbols, and initializers"
)]
fn emit_kore_declarations(
    grammar: &Grammar,
    user_sort_dag: &SortDag,
    user_sort_names: &[String],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
    config_cells: &[String],
    config_tree: Option<&ConfigTree>,
    has_ite: bool,
    param_expansion: &ParametricExpansion,
) -> KoreDeclarationsOutput {
    let mut sentences = vec![Sentence::Import {
        module: Identifier::new("K"),
        attributes: Attributes::new(),
    }];
    let mut used_hooks: Vec<HookId> = Vec::new();
    emit_sort_declarations(
        &mut sentences,
        &mut used_hooks,
        grammar,
        user_sort_names,
        sort_meta,
        param_expansion,
    );
    emit_subsort_axioms(&mut sentences, user_sort_dag, param_expansion);
    let (prod_symbols, symbols_by_kore_name, user_lists_by_sort) = emit_symbol_declarations(
        &mut sentences,
        &mut used_hooks,
        grammar,
        config_cells,
        config_tree,
        has_ite,
        param_expansion,
    );

    used_hooks.sort_unstable();
    used_hooks.dedup();
    (
        sentences,
        prod_symbols,
        symbols_by_kore_name,
        user_lists_by_sort,
        used_hooks,
    )
}

fn emit_subsort_axioms(
    sentences: &mut Vec<Sentence>,
    user_sort_dag: &SortDag,
    param_expansion: &ParametricExpansion,
) {
    let param_bases: FxHashSet<&str> = param_expansion
        .parametric_sorts
        .iter()
        .map(|p| p.name.as_str())
        .collect();
    let r_sort = Sort::variable("R");

    for child_id in user_sort_dag.iter_ids() {
        let child_name = user_sort_dag.name(child_id);
        if is_internal_sort_name(child_name)
            || (!child_name.contains('{') && param_bases.contains(child_name))
        {
            continue;
        }
        let from_sort = encode_kore_sort(child_name);
        for &parent_id in user_sort_dag.direct_supersorts(child_id) {
            let parent_name = user_sort_dag.name(parent_id);
            if parent_name == "K"
                || is_internal_sort_name(parent_name)
                || (!parent_name.contains('{') && param_bases.contains(parent_name))
            {
                continue;
            }
            let to_sort = encode_kore_sort(parent_name);
            let val_var = Variable::element("Val", to_sort.clone());
            let from_var = Pattern::ElementVariable {
                name: Identifier::new("From"),
                sort: from_sort.clone(),
            };
            let subsort_attr = Pattern::Application {
                symbol: Identifier::new("subsort"),
                sort_args: Box::new([from_sort.clone(), to_sort.clone()]),
                args: Box::new([]),
            };
            sentences.push(Sentence::Axiom {
                sort_vars: Box::new([Identifier::new("R")]),
                pattern: Box::new(Pattern::Exists {
                    sort: r_sort.clone(),
                    variable: Box::new(val_var.clone()),
                    body: Box::new(Pattern::Equals {
                        operand_sort: Box::new(to_sort.clone()),
                        result_sort: r_sort.clone(),
                        left: Box::new(Pattern::ElementVariable {
                            name: val_var.name,
                            sort: val_var.sort,
                        }),
                        right: Box::new(Pattern::Application {
                            symbol: Identifier::new("inj"),
                            sort_args: Box::new([from_sort.clone(), to_sort]),
                            args: Box::new([from_var]),
                        }),
                    }),
                }),
                attributes: Attributes(vec![subsort_attr]),
            });
        }
    }
}

struct AxiomSymbol {
    symbol: Identifier,
    sort_vars: Box<[Identifier]>,
    arg_sorts: Box<[Sort]>,
    result_sort: Sort,
}

impl AxiomSymbol {
    fn apply(&self, prefix: &str) -> Pattern {
        Pattern::Application {
            symbol: self.symbol.clone(),
            sort_args: self.sort_vars.iter().cloned().map(Sort::Variable).collect(),
            args: self
                .arg_sorts
                .iter()
                .enumerate()
                .map(|(index, sort)| Pattern::ElementVariable {
                    name: Identifier::new(format!("{prefix}{index}")),
                    sort: sort.clone(),
                })
                .collect(),
        }
    }

    fn bind_arguments(&self, prefix: &str, sort: &Sort, body: Pattern) -> Pattern {
        self.arg_sorts
            .iter()
            .enumerate()
            .rev()
            .fold(body, |body, (index, arg_sort)| Pattern::Exists {
                sort: sort.clone(),
                variable: Box::new(Variable::element(
                    format!("{prefix}{index}"),
                    arg_sort.clone(),
                )),
                body: Box::new(body),
            })
    }
}

#[expect(clippy::too_many_lines, reason = "emits functional, no-confusion, and subsort constructor axioms")]
fn emit_constructor_axioms(sentences: &mut Vec<Sentence>) {
    let mut functional: Vec<AxiomSymbol> = Vec::new();
    let mut constructors: Vec<AxiomSymbol> = Vec::new();
    let mut plain_sorts: Vec<Sort> = Vec::new();
    let mut subsorts_by_super: FxHashMap<Sort, Vec<Sort>> = FxHashMap::default();
    for sentence in sentences.iter() {
        match sentence {
            Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            }
            | Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            } => {
                let entry = || AxiomSymbol {
                    symbol: symbol.clone(),
                    sort_vars: sort_vars.clone(),
                    arg_sorts: arg_sorts.clone(),
                    result_sort: result_sort.clone(),
                };
                if attributes.find_by_symbol("functional").is_some()
                    || attributes.find_by_symbol("total").is_some()
                {
                    functional.push(entry());
                }
                if matches!(sentence, Sentence::SymbolDecl { .. })
                    && sort_vars.is_empty()
                    && attributes.find_by_symbol("constructor").is_some()
                {
                    constructors.push(entry());
                }
            }
            Sentence::SortDecl {
                name,
                sort_vars,
                attributes,
            } if sort_vars.is_empty()
                && attributes.find_by_symbol("hook").is_none()
                && attributes.find_by_symbol("token").is_none() =>
            {
                plain_sorts.push(Sort::concrete(name.clone()));
            }
            Sentence::Axiom { attributes, .. } => {
                if let Some(Pattern::Application { sort_args, .. }) =
                    attributes.find_by_symbol("subsort")
                    && let [sub, sup] = &**sort_args
                {
                    subsorts_by_super
                        .entry(sup.clone())
                        .or_default()
                        .push(sub.clone());
                }
            }
            _ => {}
        }
    }

    let constructor_attrs = || Attributes(vec![attr_unit("constructor")]);
    for entry in &functional {
        let result_var = if entry.sort_vars.iter().any(|var| var.as_str() == "R") {
            "R0"
        } else {
            "R"
        };
        let r_sort = Sort::variable(result_var);
        let mut sort_vars = vec![Identifier::new(result_var)];
        sort_vars.extend(entry.sort_vars.iter().cloned());
        sentences.push(Sentence::Axiom {
            sort_vars: sort_vars.into_boxed_slice(),
            pattern: Box::new(Pattern::Exists {
                sort: r_sort.clone(),
                variable: Box::new(Variable::element("Val", entry.result_sort.clone())),
                body: Box::new(Pattern::Equals {
                    operand_sort: Box::new(entry.result_sort.clone()),
                    result_sort: r_sort,
                    left: Box::new(Pattern::ElementVariable {
                        name: Identifier::new("Val"),
                        sort: entry.result_sort.clone(),
                    }),
                    right: Box::new(entry.apply("K")),
                }),
            }),
            attributes: Attributes(vec![attr_unit("functional")]),
        });
    }

    for entry in constructors.iter().filter(|entry| !entry.arg_sorts.is_empty()) {
        let sort = entry.result_sort.clone();
        let merged_args: Box<[Pattern]> = entry
            .arg_sorts
            .iter()
            .enumerate()
            .map(|(index, arg_sort)| Pattern::And {
                sort: arg_sort.clone(),
                args: Box::new([
                    Pattern::ElementVariable {
                        name: Identifier::new(format!("X{index}")),
                        sort: arg_sort.clone(),
                    },
                    Pattern::ElementVariable {
                        name: Identifier::new(format!("Y{index}")),
                        sort: arg_sort.clone(),
                    },
                ]),
            })
            .collect();
        sentences.push(Sentence::Axiom {
            sort_vars: Box::new([]),
            pattern: Box::new(Pattern::Implies {
                sort: sort.clone(),
                left: Box::new(Pattern::And {
                    sort,
                    args: Box::new([entry.apply("X"), entry.apply("Y")]),
                }),
                right: Box::new(Pattern::Application {
                    symbol: entry.symbol.clone(),
                    sort_args: Box::new([]),
                    args: merged_args,
                }),
            }),
            attributes: constructor_attrs(),
        });
    }

    for (index, left) in constructors.iter().enumerate() {
        for right in constructors[index + 1..]
            .iter()
            .filter(|right| right.result_sort == left.result_sort)
        {
            sentences.push(Sentence::Axiom {
                sort_vars: Box::new([]),
                pattern: Box::new(Pattern::Not {
                    sort: left.result_sort.clone(),
                    arg: Box::new(Pattern::And {
                        sort: left.result_sort.clone(),
                        args: Box::new([left.apply("X"), right.apply("Y")]),
                    }),
                }),
                attributes: constructor_attrs(),
            });
        }
    }

    for sort in &plain_sorts {
        let mut disjuncts: Vec<Pattern> = constructors
            .iter()
            .filter(|entry| entry.result_sort == *sort)
            .map(|entry| entry.bind_arguments("X", sort, entry.apply("X")))
            .collect();
        for sub in subsorts_by_super.get(sort).into_iter().flatten() {
            disjuncts.push(Pattern::Exists {
                sort: sort.clone(),
                variable: Box::new(Variable::element("Val", sub.clone())),
                body: Box::new(Pattern::Application {
                    symbol: Identifier::new("inj"),
                    sort_args: Box::new([sub.clone(), sort.clone()]),
                    args: Box::new([Pattern::ElementVariable {
                        name: Identifier::new("Val"),
                        sort: sub.clone(),
                    }]),
                }),
            });
        }
        if disjuncts.is_empty() {
            continue;
        }
        disjuncts.push(Pattern::Bottom { sort: sort.clone() });
        sentences.push(Sentence::Axiom {
            sort_vars: Box::new([]),
            pattern: Box::new(Pattern::Or {
                sort: sort.clone(),
                args: disjuncts.into_boxed_slice(),
            }),
            attributes: constructor_attrs(),
        });
    }
}

fn hook_has_domain_values(hook_name: &str) -> bool {
    matches!(
        hook_name,
        "BOOL.Bool"
            | "BYTES.Bytes"
            | "FLOAT.Float"
            | "INT.Int"
            | "KVAR.KVar"
            | "MINT.MInt"
            | "STRING.String"
    )
}

fn push_unit_attr_once(out: &mut Vec<Pattern>, name: &str) {
    let exists = out.iter().any(|p| {
        matches!(
            p,
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } if symbol.as_str() == name && sort_args.is_empty() && args.is_empty()
        )
    });
    if !exists {
        out.push(attr_unit(name));
    }
}

fn build_sort_sentence(
    encoded_name: String,
    sort_vars: Box<[Identifier]>,
    raw_name: &str,
    hook: Option<&str>,
    outer_attrs: &[OuterAttribute],
    is_token_sort: bool,
    used_hooks: &mut Vec<HookId>,
) -> Sentence {
    if let Some(hook_name) = hook {
        if let Some(desc) = lookup_hook(hook_name) {
            used_hooks.push(desc.id);
        }
        let mut attrs = vec![attr_string("hook", hook_name)];
        if hook_has_domain_values(hook_name) {
            push_unit_attr_once(&mut attrs, "hasDomainValues");
        }
        append_extra_outer_attrs(&mut attrs, outer_attrs);
        Sentence::HookedSortDecl {
            name: Identifier::new(encoded_name),
            sort_vars,
            attributes: Attributes(attrs),
        }
    } else {
        let mut attrs = Vec::new();
        let has_token_attr = outer_attrs.iter().any(|a| a.key == "token");
        append_extra_outer_attrs(&mut attrs, outer_attrs);
        if raw_name == "KConfigVar" {
            push_unit_attr_once(&mut attrs, "hasDomainValues");
            push_unit_attr_once(&mut attrs, "token");
        } else if has_token_attr || is_token_sort {
            push_unit_attr_once(&mut attrs, "hasDomainValues");
        }
        Sentence::SortDecl {
            name: Identifier::new(encoded_name),
            sort_vars,
            attributes: Attributes(attrs),
        }
    }
}

fn emit_sort_declarations(
    sentences: &mut Vec<Sentence>,
    used_hooks: &mut Vec<HookId>,
    grammar: &Grammar,
    user_sort_names: &[String],
    sort_meta: &BTreeMap<String, SortDeclMeta>,
    param_expansion: &ParametricExpansion,
) {
    let mut declared_sorts: FxHashSet<String> = FxHashSet::default();
    declared_sorts.insert("SortK".to_owned());
    declared_sorts.insert("SortKItem".to_owned());

    let mut token_sorts: FxHashSet<&str> = FxHashSet::default();
    let mut collection_attrs = FxHashMap::default();
    for prod in &grammar.productions {
        if prod.flags.is_token() {
            token_sorts.insert(grammar.sort_dag.name(prod.lhs));
        }
        // Reference K exposes the collection constructors on the sort as well
        // as on the concat production. Keep explicit sort attributes authoritative.
        if let Some(hook) = extract_outer_attr(&prod.attributes, "hook")
            && let Some(domain) = hook.strip_suffix(".concat")
            && matches!(domain, "LIST" | "MAP" | "SET" | "RANGEMAP")
            && let Some(label) = &prod.label
        {
            let name = grammar.sort_dag.name(prod.lhs);
            let Some(meta) = sort_meta.get(name) else {
                continue;
            };
            if meta.hook.as_deref().and_then(|h| h.split_once('.')).map(|h| h.0)
                != Some(domain)
            {
                continue;
            }
            let attrs = collection_attrs
                .entry(name)
                .or_insert_with(|| meta.attributes.clone());
            for (key, value) in [
                ("concat", Some(label.as_str())),
                ("unit", extract_outer_attr(&prod.attributes, "unit")),
                ("element", extract_outer_attr(&prod.attributes, "element")),
                ("update", extract_outer_attr(&prod.attributes, "update")),
            ] {
                if let Some(value) = value
                    && !has_outer_attr(attrs, key)
                {
                    attrs.push(OuterAttribute {
                        key: key.to_owned(),
                        value: Some(value.to_owned()),
                    });
                }
            }
        }
    }

    for nat in &param_expansion.nat_sorts {
        let encoded = encode_sort_name(nat);
        if declared_sorts.insert(encoded.clone()) {
            sentences.push(Sentence::SortDecl {
                name: Identifier::new(encoded),
                sort_vars: Box::new([]),
                attributes: Attributes(vec![attr_string("nat", nat)]),
            });
        }
    }

    for psort in &param_expansion.parametric_sorts {
        let encoded = encode_sort_name(&psort.name);
        if !declared_sorts.insert(encoded.clone()) {
            continue;
        }
        let sort_vars: Box<[Identifier]> = psort
            .params
            .iter()
            .map(|p| Identifier::new(encode_sort_name(p)))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        sentences.push(build_sort_sentence(
            encoded,
            sort_vars,
            &psort.name,
            psort.hook.as_deref(),
            &psort.attributes,
            token_sorts.contains(psort.name.as_str()),
            used_hooks,
        ));
    }

    for sort_name in user_sort_names {
        if sort_name.contains('{') {
            continue;
        }
        let encoded_sort = encode_sort_name(sort_name);
        if !declared_sorts.insert(encoded_sort.clone()) {
            continue;
        }
        let meta = sort_meta.get(sort_name);
        let hook = meta.and_then(|m| m.hook.as_deref());
        let attrs = collection_attrs.get(sort_name.as_str()).map_or_else(
            || meta.map_or(&[][..], |m| m.attributes.as_slice()),
            Vec::as_slice,
        );
        sentences.push(build_sort_sentence(
            encoded_sort,
            Box::new([]),
            sort_name,
            hook,
            attrs,
            token_sorts.contains(sort_name.as_str()),
            used_hooks,
        ));
    }
}

type SymbolDeclarationsOutput = (
    FxHashMap<ProductionId, SymbolInfo>,
    FxHashMap<String, SymbolInfo>,
    FxHashMap<SortId, LoweredUserList>,
);

fn emit_user_list_symbols(
    sentences: &mut Vec<Sentence>,
    used_hooks: &mut Vec<HookId>,
    grammar: &Grammar,
    declared_symbols: &mut FxHashSet<String>,
    prod_symbols: &mut FxHashMap<ProductionId, SymbolInfo>,
    symbols_by_kore_name: &mut FxHashMap<String, SymbolInfo>,
    user_lists_by_sort: &mut FxHashMap<SortId, LoweredUserList>,
) {
    for ul in &grammar.user_lists {
        let list_name = grammar.sort_dag.name(ul.list_sort);
        if is_internal_sort_name(list_name) {
            continue;
        }
        let elem_name = grammar.sort_dag.name(ul.elem_sort);
        let list_kore_sort = encode_kore_sort(list_name);
        let elem_kore_sort = encode_kore_sort(elem_name);
        let cons_kore_name = encode_symbol_name(&ul.cons_label);
        let nil_kore_name = encode_symbol_name(&ul.nil_label);

        let cons_info = SymbolInfo {
            kore_name: cons_kore_name.clone(),
            sort_args: Vec::new(),
            arg_sorts: vec![elem_kore_sort.clone(), list_kore_sort.clone()],
            result_sort: list_kore_sort.clone(),
            result_sort_id: ul.list_sort,
            is_function: false,
        };
        prod_symbols.insert(ul.cons_prod, cons_info.clone());
        symbols_by_kore_name
            .entry(cons_kore_name.clone())
            .or_insert(cons_info);
        if declared_symbols.insert(cons_kore_name.clone()) {
            sentences.push(build_symbol_sentence(
                cons_kore_name.clone(),
                &ul.cons_label,
                vec![elem_kore_sort, list_kore_sort.clone()],
                list_kore_sort.clone(),
                None,
                false,
                true,
                &[],
                used_hooks,
            ));
        }

        let nil_info = SymbolInfo {
            kore_name: nil_kore_name.clone(),
            sort_args: Vec::new(),
            arg_sorts: Vec::new(),
            result_sort: list_kore_sort.clone(),
            result_sort_id: ul.list_sort,
            is_function: false,
        };
        symbols_by_kore_name
            .entry(nil_kore_name.clone())
            .or_insert(nil_info);
        if declared_symbols.insert(nil_kore_name.clone()) {
            sentences.push(build_symbol_sentence(
                nil_kore_name.clone(),
                &ul.nil_label,
                Vec::new(),
                list_kore_sort,
                None,
                false,
                true,
                &[],
                used_hooks,
            ));
        }

        let lowered_ul = LoweredUserList {
            list_sort: ul.list_sort,
            elem_sort: ul.elem_sort,
            cons_kore_name,
            nil_kore_name,
        };
        user_lists_by_sort.insert(ul.list_sort, lowered_ul.clone());
        user_lists_by_sort.insert(ul.ne_sort, lowered_ul);
    }
}

fn emit_production_symbol_declarations(
    sentences: &mut Vec<Sentence>,
    used_hooks: &mut Vec<HookId>,
    grammar: &Grammar,
    declared_symbols: &mut FxHashSet<String>,
    prod_symbols: &mut FxHashMap<ProductionId, SymbolInfo>,
    symbols_by_kore_name: &mut FxHashMap<String, SymbolInfo>,
) {
    for prod in &grammar.productions {
        let lhs_name = grammar.sort_dag.name(prod.lhs);
        if is_internal_sort_name(lhs_name)
            || prod.flags.is_bracket()
            || prod.flags.is_subsort_injection()
            || prod.flags.is_token()
            || prod.flags.is_user_list_cons()
            || prod.flags.is_user_list_nil()
            || prod.flags.is_user_list_single()
            || is_synthetic_production_label(prod.label.as_deref())
        {
            continue;
        }
        let Some(raw_label) = prod.label.as_deref() else {
            continue;
        };

        let kore_name = encode_symbol_name(raw_label);
        let sort_args = parse_param_inst_sort_args(&prod.attributes);
        let result_sort = encode_kore_sort(lhs_name);
        let arg_sorts: Vec<Sort> = prod
            .items
            .iter()
            .filter_map(|item| match item {
                GrammarItem::NonTerminal(nt) => {
                    let nt_name = grammar.sort_dag.name(*nt);
                    let resolved = if nt_name == RULE_ROOT_SORT {
                        "KItem"
                    } else {
                        nt_name
                    };
                    Some(encode_kore_sort(resolved))
                }
                GrammarItem::Terminal(_) => None,
            })
            .collect();

        let hook_name = extract_outer_attr(&prod.attributes, "hook");
        let is_function = prod.flags.is_function() || hook_name.is_some();
        let is_functional = prod.flags.is_total()
            || has_outer_attr(&prod.attributes, "total")
            || has_outer_attr(&prod.attributes, "functional");

        let info = SymbolInfo {
            kore_name: kore_name.clone(),
            sort_args,
            arg_sorts: arg_sorts.clone(),
            result_sort: result_sort.clone(),
            result_sort_id: prod.lhs,
            is_function,
        };
        prod_symbols.insert(prod.id, info.clone());
        symbols_by_kore_name.entry(kore_name.clone()).or_insert(info);

        if !declared_symbols.insert(kore_name.clone()) {
            continue;
        }

        sentences.push(build_symbol_sentence(
            kore_name,
            raw_label,
            arg_sorts,
            result_sort,
            hook_name,
            is_function,
            is_functional,
            &prod.attributes,
            used_hooks,
        ));
    }
}

fn emit_symbol_declarations(
    sentences: &mut Vec<Sentence>,
    used_hooks: &mut Vec<HookId>,
    grammar: &Grammar,
    config_cells: &[String],
    config_tree: Option<&ConfigTree>,
    has_ite: bool,
    param_expansion: &ParametricExpansion,
) -> SymbolDeclarationsOutput {
    let mut prod_symbols: FxHashMap<ProductionId, SymbolInfo> = FxHashMap::default();
    let mut symbols_by_kore_name: FxHashMap<String, SymbolInfo> = FxHashMap::default();
    let mut user_lists_by_sort: FxHashMap<SortId, LoweredUserList> = FxHashMap::default();
    let mut declared_symbols: FxHashSet<String> = FxHashSet::default();

    for psym in &param_expansion.parametric_symbols {
        if !declared_symbols.insert(psym.kore_name.clone()) {
            continue;
        }
        sentences.push(build_symbol_sentence_with_vars(
            psym.kore_name.clone(),
            &psym.raw_label,
            psym.sort_vars
                .iter()
                .map(|v| Identifier::new(v.clone()))
                .collect(),
            psym.arg_sorts.clone(),
            psym.result_sort.clone(),
            psym.hook_name.as_deref(),
            psym.is_function,
            psym.is_functional,
            &psym.attributes,
            used_hooks,
        ));
    }

    emit_user_list_symbols(
        sentences,
        used_hooks,
        grammar,
        &mut declared_symbols,
        &mut prod_symbols,
        &mut symbols_by_kore_name,
        &mut user_lists_by_sort,
    );

    emit_production_symbol_declarations(
        sentences,
        used_hooks,
        grammar,
        &mut declared_symbols,
        &mut prod_symbols,
        &mut symbols_by_kore_name,
    );

    if let Some(tree) = config_tree {
        if tree.root.has_config_var {
            emit_config_value_box_symbols_and_axioms(sentences, &mut declared_symbols);
        }
        emit_config_tree_symbols_and_initializers(sentences, &tree.root, &mut declared_symbols);
    } else {
        for cell_name in config_cells {
            let cell_label = format!("<{cell_name}>");
            let kore_name = encode_symbol_name(&cell_label);
            if !declared_symbols.insert(kore_name.clone()) {
                continue;
            }
            let result_sort = Sort::concrete(encode_sort_name(&cell_sort_name(cell_name)));
            sentences.push(Sentence::SymbolDecl {
                symbol: Identifier::new(kore_name),
                sort_vars: Box::new([]),
                arg_sorts: Box::new([Sort::concrete("SortKItem")]),
                result_sort,
                attributes: Attributes(vec![
                    attr_unit("constructor"),
                    attr_unit("functional"),
                    attr_unit("injective"),
                    attr_unit("cell"),
                ]),
            });
        }
    }

    if has_ite {
        emit_ite_symbol_declaration(sentences, used_hooks, &mut declared_symbols);
    }

    (prod_symbols, symbols_by_kore_name, user_lists_by_sort)
}

fn emit_config_value_box_symbols_and_axioms(
    sentences: &mut Vec<Sentence>,
    declared_symbols: &mut FxHashSet<String>,
) {
    let box_sym = encode_symbol_name("#KConfigValue");
    let unbox_sym = encode_symbol_name("#unboxKConfigValue");
    let sort_k = Sort::concrete("SortK");
    let sort_kitem = Sort::concrete("SortKItem");

    if declared_symbols.insert(box_sym.clone()) {
        sentences.push(Sentence::SymbolDecl {
            symbol: Identifier::new(box_sym.clone()),
            sort_vars: Box::new([]),
            arg_sorts: Box::new([sort_k.clone()]),
            result_sort: sort_kitem.clone(),
            attributes: Attributes(vec![
                attr_unit("constructor"),
                attr_unit("functional"),
                attr_unit("injective"),
                attr_string("symbol'Kywd'", "#KConfigValue"),
            ]),
        });
    }

    if declared_symbols.insert(unbox_sym.clone()) {
        sentences.push(Sentence::SymbolDecl {
            symbol: Identifier::new(unbox_sym.clone()),
            sort_vars: Box::new([]),
            arg_sorts: Box::new([sort_kitem.clone()]),
            result_sort: sort_k.clone(),
            attributes: Attributes(vec![
                attr_unit("function"),
                attr_string("symbol'Kywd'", "#unboxKConfigValue"),
            ]),
        });
        emit_unbox_config_value_axioms(sentences, &box_sym, &unbox_sym, &sort_k, &sort_kitem);
    }
}

fn emit_unbox_config_value_axioms(
    sentences: &mut Vec<Sentence>,
    box_sym: &str,
    unbox_sym: &str,
    sort_k: &Sort,
    sort_kitem: &Sort,
) {
    let pred_sort = Sort::variable("R");
    let x0 = Pattern::ElementVariable {
        name: Identifier::new("X0"),
        sort: sort_kitem.clone(),
    };
    let var_ks = Pattern::ElementVariable {
        name: Identifier::new("VarKS"),
        sort: sort_k.clone(),
    };
    let boxed_ks = Pattern::Application {
        symbol: Identifier::new(box_sym),
        sort_args: Box::new([]),
        args: Box::new([var_ks.clone()]),
    };
    let wrap_match = |pat: Pattern| {
        let top = || Pattern::Top { sort: pred_sort.clone() };
        let in_pat = Pattern::In {
            operand_sort: Box::new(sort_kitem.clone()),
            result_sort: pred_sort.clone(),
            left: Box::new(x0.clone()),
            right: Box::new(pat),
        };
        Pattern::And {
            sort: pred_sort.clone(),
            args: Box::new([
                top(),
                Pattern::And {
                    sort: pred_sort.clone(),
                    args: Box::new([in_pat, top()]),
                },
            ]),
        }
    };
    let pos_premise = wrap_match(boxed_ks);
    let make_unbox_eq = |rhs: Pattern| Pattern::Equals {
        operand_sort: Box::new(sort_k.clone()),
        result_sort: pred_sort.clone(),
        left: Box::new(Pattern::Application {
            symbol: Identifier::new(unbox_sym),
            sort_args: Box::new([]),
            args: Box::new([x0.clone()]),
        }),
        right: Box::new(Pattern::And {
            sort: sort_k.clone(),
            args: Box::new([rhs, Pattern::Top { sort: sort_k.clone() }]),
        }),
    };

    sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(pos_premise.clone()),
            right: Box::new(make_unbox_eq(var_ks)),
        }),
        attributes: Attributes::new(),
    });

    let var_raw = Pattern::ElementVariable {
        name: Identifier::new("VarRaw"),
        sort: sort_kitem.clone(),
    };
    let owise_neg = Pattern::Not {
        sort: pred_sort.clone(),
        arg: Box::new(Pattern::Or {
            sort: pred_sort.clone(),
            args: Box::new([
                Pattern::Exists {
                    sort: pred_sort.clone(),
                    variable: Box::new(Variable::element("VarKS", sort_k.clone())),
                    body: Box::new(pos_premise),
                },
                Pattern::Bottom {
                    sort: pred_sort.clone(),
                },
            ]),
        }),
    };
    let owise_premise = Pattern::And {
        sort: pred_sort.clone(),
        args: Box::new([owise_neg, wrap_match(var_raw.clone())]),
    };
    let fallback_kseq = Pattern::Application {
        symbol: Identifier::new("kseq"),
        sort_args: Box::new([]),
        args: Box::new([
            var_raw,
            Pattern::Application { symbol: Identifier::new("dotk"), sort_args: Box::new([]), args: Box::new([]) },
        ]),
    };
    sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(owise_premise),
            right: Box::new(make_unbox_eq(fallback_kseq)),
        }),
        attributes: Attributes(vec![attr_unit("owise")]),
    });
}

fn build_cell_initializer_axiom(
    init_name: String,
    result_sort: Sort,
    rhs_cell: Pattern,
    has_config_var: bool,
) -> Sentence {
    let pred_sort = Sort::variable("R");
    let (lhs_app, premise) = if has_config_var {
        let x0 = Pattern::ElementVariable {
            name: Identifier::new("X0"),
            sort: Sort::concrete("SortMap"),
        };
        let init_var = Pattern::ElementVariable {
            name: Identifier::new("VarInit"),
            sort: Sort::concrete("SortMap"),
        };
        (
            Pattern::Application {
                symbol: Identifier::new(init_name),
                sort_args: Box::new([]),
                args: Box::new([x0.clone()]),
            },
            Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([
                    Pattern::Top {
                        sort: pred_sort.clone(),
                    },
                    Pattern::And {
                        sort: pred_sort.clone(),
                        args: Box::new([
                            Pattern::In {
                                operand_sort: Box::new(Sort::concrete("SortMap")),
                                result_sort: pred_sort.clone(),
                                left: Box::new(x0),
                                right: Box::new(init_var),
                            },
                            Pattern::Top {
                                sort: pred_sort.clone(),
                            },
                        ]),
                    },
                ]),
            },
        )
    } else {
        (
            Pattern::Application {
                symbol: Identifier::new(init_name),
                sort_args: Box::new([]),
                args: Box::new([]),
            },
            Pattern::Top {
                sort: pred_sort.clone(),
            },
        )
    };
    Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(premise),
            right: Box::new(Pattern::Equals {
                operand_sort: Box::new(result_sort.clone()),
                result_sort: pred_sort,
                left: Box::new(lhs_app),
                right: Box::new(Pattern::And {
                    sort: result_sort.clone(),
                    args: Box::new([rhs_cell, Pattern::Top { sort: result_sort }]),
                }),
            }),
        }),
        attributes: Attributes(vec![attr_unit("initializer")]),
    }
}

fn emit_config_tree_symbols_and_initializers(
    sentences: &mut Vec<Sentence>,
    cell: &ConfigCell,
    declared_symbols: &mut FxHashSet<String>,
) {
    if let ConfigCellKind::Container { children } = &cell.kind {
        for child in children {
            emit_config_tree_symbols_and_initializers(sentences, child, declared_symbols);
        }
    }

    let cell_label = format!("<{}>", cell.name);
    let kore_name = encode_symbol_name(&cell_label);
    let result_sort = Sort::concrete(encode_sort_name(&cell.sort_name));
    let arg_sorts: Vec<Sort> = match &cell.kind {
        ConfigCellKind::Container { children } => children
            .iter()
            .map(|c| Sort::concrete(encode_sort_name(&c.sort_name)))
            .collect(),
        ConfigCellKind::Leaf {
            content_sort_name, ..
        } => vec![encode_kore_sort(content_sort_name)],
    };

    if declared_symbols.insert(kore_name.clone()) {
        let mut attrs = vec![
            attr_unit("constructor"),
            attr_unit("functional"),
            attr_unit("injective"),
            attr_unit("cell"),
        ];
        if cell.name == "generatedTop" {
            attrs.push(attr_unit("topcell"));
        }
        sentences.push(Sentence::SymbolDecl {
            symbol: Identifier::new(kore_name.clone()),
            sort_vars: Box::new([]),
            arg_sorts: arg_sorts.into_boxed_slice(),
            result_sort: result_sort.clone(),
            attributes: Attributes(attrs),
        });
    }

    let init_name = format!("Lblinit{}", cell.sort_name);
    if declared_symbols.insert(init_name.clone()) {
        let (init_args, init_attrs) = if cell.has_config_var {
            (vec![Sort::concrete("SortMap")], vec![attr_unit("function")])
        } else {
            (
                Vec::new(),
                vec![attr_unit("function"), attr_unit("functional")],
            )
        };
        sentences.push(Sentence::SymbolDecl {
            symbol: Identifier::new(init_name.clone()),
            sort_vars: Box::new([]),
            arg_sorts: init_args.into_boxed_slice(),
            result_sort: result_sort.clone(),
            attributes: Attributes(init_attrs),
        });

        if let ConfigCellKind::Container { children } = &cell.kind {
            let init_var = Pattern::ElementVariable {
                name: Identifier::new("VarInit"),
                sort: Sort::concrete("SortMap"),
            };
            let child_inits: Vec<Pattern> = children
                .iter()
                .map(|c| {
                    let c_init = format!("Lblinit{}", c.sort_name);
                    let c_args = if c.has_config_var {
                        vec![init_var.clone()]
                    } else {
                        Vec::new()
                    };
                    Pattern::Application {
                        symbol: Identifier::new(c_init),
                        sort_args: Box::new([]),
                        args: c_args.into_boxed_slice(),
                    }
                })
                .collect();
            let rhs_cell = Pattern::Application {
                symbol: Identifier::new(kore_name),
                sort_args: Box::new([]),
                args: child_inits.into_boxed_slice(),
            };
            sentences.push(build_cell_initializer_axiom(
                init_name,
                result_sort,
                rhs_cell,
                cell.has_config_var,
            ));
        }
    }
}

fn emit_leaf_config_initializers(
    sentences: &mut Vec<Sentence>,
    root: &ConfigCell,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
) -> Result<(), FrontendError> {
    let mut cache = lexer.create_cache();
    let mut token_buf = Vec::new();
    emit_leaf_config_initializers_rec(sentences, root, grammar, lexer, context, &mut cache, &mut token_buf)
}

fn initializer_axiom_head(sentence: &Sentence) -> Option<&str> {
    let Sentence::Axiom {
        pattern,
        attributes,
        ..
    } = sentence
    else {
        return None;
    };
    attributes.find_by_symbol("initializer")?;
    let Pattern::Implies { right, .. } = pattern.as_ref() else {
        return None;
    };
    let Pattern::Equals { left, .. } = right.as_ref() else {
        return None;
    };
    let Pattern::Application { symbol, .. } = left.as_ref() else {
        return None;
    };
    Some(symbol.as_str())
}

fn assert_unique_cell_initializers(
    sentences: &[Sentence],
    tree: &ConfigTree,
) -> Result<(), FrontendError> {
    let mut counts: FxHashMap<&str, usize> = FxHashMap::default();
    for head in sentences.iter().filter_map(initializer_axiom_head) {
        *counts.entry(head).or_default() += 1;
    }
    for cell_name in &tree.ordered_cells {
        let Some(meta) = tree.cells_by_name.get(cell_name) else {
            return Err(FrontendError::Lowering(format!(
                "configuration cell `<{cell_name}>` is missing from the configuration tree"
            )));
        };
        let init_name = format!("Lblinit{}", meta.sort_name);
        let found = counts.get(init_name.as_str()).copied().unwrap_or(0);
        if found != 1 {
            return Err(FrontendError::Lowering(format!(
                "configuration cell `<{cell_name}>` must have exactly one `{init_name}` initializer axiom, found {found}"
            )));
        }
    }
    Ok(())
}

fn emit_leaf_config_initializers_rec(
    sentences: &mut Vec<Sentence>,
    cell: &ConfigCell,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<(), FrontendError> {
    match &cell.kind {
        ConfigCellKind::Container { children } => {
            for child in children {
                emit_leaf_config_initializers_rec(
                    sentences, child, grammar, lexer, context, cache, token_buf,
                )?;
            }
        }
        ConfigCellKind::Leaf {
            init_expr,
            content_sort_name,
        } => {
            let content_sort_id = grammar.sort_dag.get(content_sort_name).ok_or_else(|| {
                FrontendError::Lowering(format!(
                    "configuration cell `<{}>` has unknown content sort `{content_sort_name}`",
                    cell.name
                ))
            })?;
            let (rewritten_expr, config_var_map) = rewrite_config_vars_for_parse(init_expr);
            let mut wildcard_counter = 0_u32;
            let term = parse_and_lower_term(
                &rewritten_expr,
                content_sort_id,
                grammar,
                lexer,
                context,
                cache,
                token_buf,
                &mut wildcard_counter,
                None,
            )
            .map_err(|err| {
                FrontendError::Lowering(format!(
                    "failed to lower initializer `{}` of configuration cell `<{}>`: {err}",
                    init_expr.trim(),
                    cell.name
                ))
            })?;
            let aligned = wrap_sort_injection(term.pattern, term.sort_id, content_sort_id, grammar);
            let substituted = substitute_config_var_placeholders(&aligned, &config_var_map, grammar);
            let cell_kore_name = encode_symbol_name(&format!("<{}>", cell.name));
            let init_name = format!("Lblinit{}", cell.sort_name);
            let result_sort = Sort::concrete(encode_sort_name(&cell.sort_name));
            let rhs_cell = Pattern::Application {
                symbol: Identifier::new(cell_kore_name),
                sort_args: Box::new([]),
                args: Box::new([substituted]),
            };
            sentences.push(build_cell_initializer_axiom(
                init_name,
                result_sort,
                rhs_cell,
                cell.has_config_var,
            ));
        }
    }
    Ok(())
}

fn rewrite_config_vars_for_parse(expr: &str) -> (String, FxHashMap<String, (String, String)>) {
    let bytes = expr.as_bytes();
    let mut out = String::with_capacity(expr.len());
    let mut map: FxHashMap<String, (String, String)> = FxHashMap::default();
    let mut idx = 0_usize;
    let mut in_str = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_str {
            if b == b'\\' && idx + 1 < bytes.len() {
                out.push_str(&expr[idx..idx + 2]);
                idx += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            let ch_len = expr[idx..].chars().next().map_or(1, char::len_utf8);
            out.push_str(&expr[idx..idx + ch_len]);
            idx += ch_len;
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            idx += 1;
            continue;
        }
        if b == b'$' && idx + 1 < bytes.len() && bytes[idx + 1].is_ascii_uppercase() {
            let start = idx;
            idx += 1;
            while idx < bytes.len() && is_var_tail(bytes[idx]) {
                idx += 1;
            }
            let cfg_name = &expr[start..idx]; // e.g. `$DEF`
            let mut scan = idx;
            while scan < bytes.len() && matches!(bytes[scan], b' ' | b'\t') {
                scan += 1;
            }
            let sort_name = if scan < bytes.len() && bytes[scan] == b':' {
                scan += 1;
                if scan < bytes.len() && bytes[scan] == b':' {
                    scan += 1;
                }
                while scan < bytes.len() && matches!(bytes[scan], b' ' | b'\t') {
                    scan += 1;
                }
                let s_start = scan;
                while scan < bytes.len() && is_sort_ident_char(bytes[scan]) {
                    scan += 1;
                }
                idx = scan;
                expr[s_start..scan].to_owned()
            } else {
                "KItem".to_owned()
            };
            let placeholder = format!("CfgVar{}", &cfg_name[1..]);
            let kore_placeholder = encode_variable_name(&placeholder);
            map.insert(kore_placeholder, (cfg_name.to_owned(), sort_name.clone()));
            out.push_str(&placeholder);
            out.push(':');
            out.push_str(&sort_name);
            continue;
        }
        let ch_len = expr[idx..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&expr[idx..idx + ch_len]);
        idx += ch_len;
    }
    (out, map)
}

fn substitute_config_var_placeholders(
    pattern: &Pattern,
    map: &FxHashMap<String, (String, String)>,
    grammar: &Grammar,
) -> Pattern {
    if map.is_empty() {
        return pattern.clone();
    }
    match pattern {
        Pattern::ElementVariable { name, .. } => {
            if let Some((cfg_name, sort_name)) = map.get(name.as_str()) {
                let lookup_sym = if grammar.productions_for_label("Map:lookup").is_empty() {
                    "LblMap'Coln'lookup".to_owned()
                } else {
                    encode_symbol_name("Map:lookup")
                };
                let lookup = Pattern::Application {
                    symbol: Identifier::new(lookup_sym),
                    sort_args: Box::new([]),
                    args: Box::new([
                        Pattern::ElementVariable {
                            name: Identifier::new("VarInit"),
                            sort: Sort::concrete("SortMap"),
                        },
                        Pattern::Application {
                            symbol: Identifier::new("inj"),
                            sort_args: Box::new([
                                Sort::concrete("SortKConfigVar"),
                                Sort::concrete("SortKItem"),
                            ]),
                            args: Box::new([Pattern::DomainValue {
                                sort: Sort::concrete("SortKConfigVar"),
                                value: cfg_name.clone(),
                            }]),
                        },
                    ]),
                };
                let lookup_k = Pattern::Application {
                    symbol: Identifier::new(encode_symbol_name("#unboxKConfigValue")),
                    sort_args: Box::new([]),
                    args: Box::new([lookup]),
                };
                Pattern::Application {
                    symbol: Identifier::new(encode_symbol_name(&format!("project:{sort_name}"))),
                    sort_args: Box::new([]),
                    args: Box::new([lookup_k]),
                }
            } else {
                pattern.clone()
            }
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: args
                .iter()
                .map(|a| substitute_config_var_placeholders(a, map, grammar))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        other => other.clone(),
    }
}

fn build_sort_predicate_equals(
    is_sym: String,
    x0: &Pattern,
    bool_literal: &str,
    sort_bool: &Sort,
    pred_sort: &Sort,
) -> Pattern {
    Pattern::Equals {
        operand_sort: Box::new(sort_bool.clone()),
        result_sort: pred_sort.clone(),
        left: Box::new(Pattern::Application {
            symbol: Identifier::new(is_sym),
            sort_args: Box::new([]),
            args: Box::new([x0.clone()]),
        }),
        right: Box::new(Pattern::And {
            sort: sort_bool.clone(),
            args: Box::new([
                Pattern::DomainValue {
                    sort: sort_bool.clone(),
                    value: bool_literal.to_owned(),
                },
                Pattern::Top {
                    sort: sort_bool.clone(),
                },
            ]),
        }),
    }
}

fn emit_sort_predicate_axioms(
    sentences: &mut Vec<Sentence>,
    is_sym: String,
    target_sort: &Sort,
    match_pat: &Pattern,
    x0: &Pattern,
) {
    let sort_k = Sort::concrete("SortK");
    let sort_bool = Sort::concrete("SortBool");
    let pred_sort = Sort::variable("R");

    let in_match = Pattern::In {
        operand_sort: Box::new(sort_k),
        result_sort: pred_sort.clone(),
        left: Box::new(x0.clone()),
        right: Box::new(match_pat.clone()),
    };
    let pos_premise = Pattern::And {
        sort: pred_sort.clone(),
        args: Box::new([
            Pattern::Top {
                sort: pred_sort.clone(),
            },
            Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([
                    in_match,
                    Pattern::Top {
                        sort: pred_sort.clone(),
                    },
                ]),
            },
        ]),
    };
    sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(pos_premise.clone()),
            right: Box::new(build_sort_predicate_equals(
                is_sym.clone(),
                x0,
                "true",
                &sort_bool,
                &pred_sort,
            )),
        }),
        attributes: Attributes::new(),
    });

    let owise_neg = Pattern::Not {
        sort: pred_sort.clone(),
        arg: Box::new(Pattern::Or {
            sort: pred_sort.clone(),
            args: Box::new([
                Pattern::Exists {
                    sort: pred_sort.clone(),
                    variable: Box::new(Variable::element("VarVal", target_sort.clone())),
                    body: Box::new(pos_premise),
                },
                Pattern::Bottom {
                    sort: pred_sort.clone(),
                },
            ]),
        }),
    };
    sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([
                    owise_neg,
                    Pattern::Top {
                        sort: pred_sort.clone(),
                    },
                ]),
            }),
            right: Box::new(build_sort_predicate_equals(
                is_sym,
                x0,
                "false",
                &sort_bool,
                &pred_sort,
            )),
        }),
        attributes: Attributes(vec![attr_unit("owise")]),
    });
}

fn emit_sort_projection_axiom(
    sentences: &mut Vec<Sentence>,
    proj_sym: String,
    target_sort: Sort,
    match_pat: Pattern,
    val_var: Pattern,
    x0: Pattern,
) {
    let sort_k = Sort::concrete("SortK");
    let pred_sort = Sort::variable("R");
    let proj_premise = Pattern::And {
        sort: pred_sort.clone(),
        args: Box::new([
            Pattern::Top {
                sort: pred_sort.clone(),
            },
            Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([
                    Pattern::In {
                        operand_sort: Box::new(sort_k),
                        result_sort: pred_sort.clone(),
                        left: Box::new(x0.clone()),
                        right: Box::new(match_pat),
                    },
                    Pattern::Top {
                        sort: pred_sort.clone(),
                    },
                ]),
            },
        ]),
    };
    sentences.push(Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(proj_premise),
            right: Box::new(Pattern::Equals {
                operand_sort: Box::new(target_sort.clone()),
                result_sort: pred_sort,
                left: Box::new(Pattern::Application {
                    symbol: Identifier::new(proj_sym),
                    sort_args: Box::new([]),
                    args: Box::new([x0]),
                }),
                right: Box::new(Pattern::And {
                    sort: target_sort.clone(),
                    args: Box::new([val_var, Pattern::Top { sort: target_sort }]),
                }),
            }),
        }),
        attributes: Attributes::new(),
    });
}

fn emit_sort_predicate_and_projection_axioms(
    sentences: &mut Vec<Sentence>,
    grammar: &Grammar,
    user_sort_names: &[String],
) {
    if !user_sort_names.iter().any(|s| s == "Bool") || !user_sort_names.iter().any(|s| s == "K") {
        return;
    }
    let sort_k = Sort::concrete("SortK");
    let sort_kitem = Sort::concrete("SortKItem");

    for sort_name in user_sort_names {
        if sort_name.contains('{') {
            continue;
        }
        let target_sort = Sort::concrete(encode_sort_name(sort_name));
        let val_var = Pattern::ElementVariable {
            name: Identifier::new("VarVal"),
            sort: target_sort.clone(),
        };
        let match_pat = if sort_name == "K" {
            val_var.clone()
        } else if sort_name == "KItem" {
            Pattern::Application {
                symbol: Identifier::new("kseq"),
                sort_args: Box::new([]),
                args: Box::new([
                    val_var.clone(),
                    Pattern::Application {
                        symbol: Identifier::new("dotk"),
                        sort_args: Box::new([]),
                        args: Box::new([]),
                    },
                ]),
            }
        } else {
            Pattern::Application {
                symbol: Identifier::new("kseq"),
                sort_args: Box::new([]),
                args: Box::new([
                    Pattern::Application {
                        symbol: Identifier::new("inj"),
                        sort_args: Box::new([target_sort.clone(), sort_kitem.clone()]),
                        args: Box::new([val_var.clone()]),
                    },
                    Pattern::Application {
                        symbol: Identifier::new("dotk"),
                        sort_args: Box::new([]),
                        args: Box::new([]),
                    },
                ]),
            }
        };

        let x0 = Pattern::ElementVariable {
            name: Identifier::new("X0"),
            sort: sort_k.clone(),
        };

        let is_lbl = format!("is{sort_name}");
        if !grammar.productions_for_label(&is_lbl).is_empty() {
            emit_sort_predicate_axioms(
                sentences,
                encode_symbol_name(&is_lbl),
                &target_sort,
                &match_pat,
                &x0,
            );
        }

        let proj_lbl = format!("project:{sort_name}");
        if !grammar.productions_for_label(&proj_lbl).is_empty() {
            emit_sort_projection_axiom(
                sentences,
                encode_symbol_name(&proj_lbl),
                target_sort,
                match_pat,
                val_var,
                x0,
            );
        }
    }
}

fn emit_ite_symbol_declaration(
    sentences: &mut Vec<Sentence>,
    used_hooks: &mut Vec<HookId>,
    declared_symbols: &mut FxHashSet<String>,
) {
    if !declared_symbols.insert("Lblite".to_owned()) {
        return;
    }
    if let Some(desc) = lookup_hook("KEQUAL.ite") {
        used_hooks.push(desc.id);
    }
    let sort_var = Sort::variable("S");
    sentences.push(Sentence::HookedSymbolDecl {
        symbol: Identifier::new("Lblite"),
        sort_vars: Box::new([Identifier::new("S")]),
        arg_sorts: Box::new([
            Sort::concrete("SortBool"),
            sort_var.clone(),
            sort_var.clone(),
        ]),
        result_sort: sort_var,
        attributes: Attributes(vec![
            attr_string("hook", "KEQUAL.ite"),
            attr_unit("function"),
            attr_unit("functional"),
            attr_unit("total"),
            attr_string("symbol'Kywd'", "ite"),
        ]),
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper constructing one KORE symbol or hooked-symbol declaration sentence"
)]
fn build_symbol_sentence(
    kore_name: String,
    raw_label: &str,
    arg_sorts: Vec<Sort>,
    result_sort: Sort,
    hook_name: Option<&str>,
    is_function: bool,
    is_functional: bool,
    outer_attrs: &[OuterAttribute],
    used_hooks: &mut Vec<HookId>,
) -> Sentence {
    build_symbol_sentence_with_vars(
        kore_name,
        raw_label,
        Vec::new(),
        arg_sorts,
        result_sort,
        hook_name,
        is_function,
        is_functional,
        outer_attrs,
        used_hooks,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper constructing one polymorphic or monomorphic KORE symbol declaration"
)]
fn build_symbol_sentence_with_vars(
    kore_name: String,
    raw_label: &str,
    sort_vars: Vec<Identifier>,
    arg_sorts: Vec<Sort>,
    result_sort: Sort,
    hook_name: Option<&str>,
    is_function: bool,
    is_functional: bool,
    outer_attrs: &[OuterAttribute],
    used_hooks: &mut Vec<HookId>,
) -> Sentence {
    let mut kore_attrs = Vec::new();
    if let Some(hook) = hook_name {
        if let Some(desc) = lookup_hook(hook) {
            used_hooks.push(desc.id);
        }
        kore_attrs.push(attr_string("hook", hook));
    }
    let is_algebraic = has_outer_attr(outer_attrs, "comm")
        || has_outer_attr(outer_attrs, "assoc")
        || has_outer_attr(outer_attrs, "idem");
    if is_function {
        kore_attrs.push(attr_unit("function"));
        if is_functional {
            kore_attrs.push(attr_unit("functional"));
            kore_attrs.push(attr_unit("total"));
        }
    } else if !has_outer_attr(outer_attrs, "macro") && !has_outer_attr(outer_attrs, "macro-rec") {
        kore_attrs.push(attr_unit("functional"));
        if !is_algebraic {
            kore_attrs.push(attr_unit("constructor"));
            kore_attrs.push(attr_unit("injective"));
        }
    }
    for key in [
        "comm",
        "assoc",
        "idem",
        "overload",
        "macro",
        "macro-rec",
        "alias",
        "alias-rec",
    ] {
        if has_outer_attr(outer_attrs, key) {
            kore_attrs.push(attr_unit(&encode_attribute_key(key)));
        }
    }
    kore_attrs.push(attr_string("symbol'Kywd'", raw_label));

    if hook_name.is_some() {
        Sentence::HookedSymbolDecl {
            symbol: Identifier::new(kore_name),
            sort_vars: sort_vars.into_boxed_slice(),
            arg_sorts: arg_sorts.into_boxed_slice(),
            result_sort,
            attributes: Attributes(kore_attrs),
        }
    } else {
        Sentence::SymbolDecl {
            symbol: Identifier::new(kore_name),
            sort_vars: sort_vars.into_boxed_slice(),
            arg_sorts: arg_sorts.into_boxed_slice(),
            result_sort,
            attributes: Attributes(kore_attrs),
        }
    }
}

fn lower_bubbles_in_parallel(
    bubbles: &[BubbleWorkItem],
    base_sentence_index: u32,
    flat_grammar: &Grammar,
    views: &ModuleGrammarViews,
    lexer: &Lexer,
    context: &LoweringContext,
) -> Result<Vec<RuleLoweringRecord>, FrontendError> {
    let lower_item = |sentence_index: u32,
                      item: &BubbleWorkItem,
                      cache: &mut LexerCache,
                      token_buf: &mut Vec<LexToken>|
     -> Result<RuleLoweringRecord, FrontendError> {
        let grammar = views.resolve(flat_grammar, item.grammar_slot);
        let mut record = lower_single_bubble(
            sentence_index,
            item.file_index,
            &item.bubble,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
        )?;
        record.grammar_slot = item.grammar_slot;
        Ok(record)
    };
    if bubbles.is_empty() {
        return Ok(Vec::new());
    }
    #[cfg(not(target_arch = "wasm32"))]
    let results: Vec<Result<RuleLoweringRecord, FrontendError>> = kayo_par::install(|| {
        bubbles
            .par_iter()
            .enumerate()
            .map_init(
                || (lexer.create_cache(), Vec::<LexToken>::new()),
                |(cache, token_buf), (idx, item)| {
                    let sentence_index = base_sentence_index
                        .checked_add(u32::try_from(idx).map_err(|_| {
                            FrontendError::Lowering("rule index exceeds u32::MAX".to_owned())
                        })?)
                        .ok_or_else(|| {
                            FrontendError::Lowering("sentence index overflow".to_owned())
                        })?;
                    lower_item(sentence_index, item, cache, token_buf)
                },
            )
            .collect()
    });
    #[cfg(target_arch = "wasm32")]
    let results: Vec<Result<RuleLoweringRecord, FrontendError>> = {
        let mut cache = lexer.create_cache();
        let mut token_buf = Vec::<LexToken>::new();
        bubbles
            .iter()
            .enumerate()
            .map(|(idx, item)| {
                let sentence_index = base_sentence_index
                    .checked_add(u32::try_from(idx).map_err(|_| {
                        FrontendError::Lowering("rule index exceeds u32::MAX".to_owned())
                    })?)
                    .ok_or_else(|| {
                        FrontendError::Lowering("sentence index overflow".to_owned())
                    })?;
                lower_item(sentence_index, item, &mut cache, &mut token_buf)
            })
            .collect()
    };

    let mut lowered = Vec::with_capacity(results.len());
    for res in results {
        lowered.push(res?);
    }
    Ok(lowered)
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "reusable per-rule lowering entrypoint shared by parallel lowering and incremental patching"
)]
pub(crate) fn lower_single_bubble(
    sentence_index: u32,
    file_index: u32,
    bubble: &RuleBubble,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<RuleLoweringRecord, FrontendError> {
    let global_attributes =
        RuleGlobalFlags::from_attributes_and_text(&bubble.attributes, &bubble.raw_content);
    let has_hash_fun = contains_identifier_outside_strings(&bubble.raw_content, "#fun");
    let is_otherwise = global_attributes.is_owise();
    let label = bubble.label.clone().or_else(|| {
        extract_outer_attr(&bubble.attributes, "label").map(str::to_owned)
    });
    let kore_attributes = build_kore_rule_attributes(bubble, label.as_deref());

    if matches!(bubble.kind, BubbleKind::Context | BubbleKind::ContextAlias) {
        return Err(FrontendError::Lowering(
            "unsupported K `context` / `context alias` declaration (kayo-k-frontend fails closed)"
                .to_owned(),
        ));
    }
    for unsupported in ["macro", "macro-rec", "alias", "alias-rec"] {
        if has_outer_attr(&bubble.attributes, unsupported) {
            return Err(FrontendError::Lowering(format!(
                "unsupported K rule attribute `{unsupported}` (kayo-k-frontend does not perform macro/alias expansion)"
            )));
        }
    }

    let opaque_kind = match bubble.kind {
        BubbleKind::Configuration => Some(RuleKind::Initializer),
        BubbleKind::Context | BubbleKind::ContextAlias => unreachable!("rejected above"),
        BubbleKind::Rule | BubbleKind::Claim => None,
    };
    if let Some(kind) = opaque_kind {
        return Ok(build_opaque_bubble_record(
            sentence_index,
            file_index,
            bubble,
            label,
            kind,
            global_attributes,
            kore_attributes,
        ));
    }

    let meta = RuleRecordMeta {
        sentence_index,
        file_index,
        span: bubble.span,
        label,
        bubble_kind: bubble.kind,
        is_otherwise,
        global_attributes,
        has_hash_fun,
        kore_attributes,
        all_path: has_outer_attr(&bubble.attributes, "all-path"),
    };

    let clean_body = strip_k_comments(&bubble.body);
    let split_result = split_top_level_arrow(clean_body.trim());
    if split_result.is_none()
        && let Some(config_tree) = &context.config_tree
        && let Some(cell_pairs) = parse_xml_cell_elements(clean_body.trim())
    {
        return lower_cell_rewrite_bubble(
            meta,
            &cell_pairs,
            bubble.requires.as_deref(),
            bubble.ensures.as_deref(),
            config_tree,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
        );
    }

    let (raw_lhs, raw_rhs) = match split_result {
        Some(pair) => pair,
        None => match split_rewrite_body(&clean_body) {
            Ok(pair) => pair,
            Err(err) => split_nested_rewrites(
                clean_body.trim(),
                context.rule_root_sort,
                grammar,
                lexer,
                cache,
                token_buf,
            )
            .ok()
            .flatten()
            .ok_or(err)?,
        },
    };
    let record = lower_standard_rewrite_bubble(
        meta.clone(),
        &raw_lhs,
        &raw_rhs,
        bubble.requires.as_deref(),
        bubble.ensures.as_deref(),
        grammar,
        lexer,
        context,
        cache,
        token_buf,
    )?;
    let Some(config_tree) = implicit_k_cell_target(&record, &raw_lhs, &raw_rhs, context) else {
        return Ok(record);
    };
    let k_body = format!("{} => {} ...", raw_lhs.trim(), raw_rhs.trim());
    lower_cell_rewrite_bubble(
        meta,
        &[("k".to_owned(), k_body)],
        bubble.requires.as_deref(),
        bubble.ensures.as_deref(),
        config_tree,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
    )
}

fn implicit_k_cell_target<'c>(
    record: &RuleLoweringRecord,
    raw_lhs: &str,
    raw_rhs: &str,
    context: &'c LoweringContext,
) -> Option<&'c ConfigTree> {
    if !context.profile.default_configuration
        || !matches!(record.kind, RuleKind::Rewrite | RuleKind::Claim)
        || record.global_attributes.is_initializer()
    {
        return None;
    }
    let config_tree = context.config_tree.as_ref()?;
    if !config_tree.cells_by_name.contains_key("k") {
        return None;
    }
    let mentions_cell = |text: &str| {
        config_tree
            .ordered_cells
            .iter()
            .any(|cell| text.contains(&format!("</{cell}>")))
    };
    (!mentions_cell(raw_lhs) && !mentions_cell(raw_rhs)).then_some(config_tree)
}

#[expect(
    clippy::too_many_arguments,
    reason = "standard LHS => RHS lowering helper sharing reusable lexer buffers"
)]
fn lower_standard_rewrite_bubble(
    meta: RuleRecordMeta,
    raw_lhs: &str,
    raw_rhs: &str,
    requires: Option<&str>,
    ensures: Option<&str>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<RuleLoweringRecord, FrontendError> {
    let var_sorts = discover_declared_variable_sorts(
        &[raw_lhs, raw_rhs, requires.unwrap_or(""), ensures.unwrap_or("")],
        context,
    )?;

    let lhs_annotated = annotate_known_variables(raw_lhs, &var_sorts);

    let mut wildcard_counter = 0_u32;
    let mut hash_fun_state = HashFunLoweringState::new(meta.sentence_index);
    let mut lhs_inferred_vars: FxHashMap<String, String> = FxHashMap::default();
    let lhs_term = parse_and_lower_term(
        &lhs_annotated,
        context.rule_root_sort,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        Some(&mut lhs_inferred_vars),
    )?;

    let mut enriched_var_sorts = var_sorts.clone();
    for (vname, vsort) in lhs_inferred_vars {
        enriched_var_sorts.entry(vname).or_insert(vsort);
    }

    let rhs_term = lower_rhs_expr_with_hash_fun(
        raw_rhs,
        lhs_term.sort_id,
        &enriched_var_sorts,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        &mut hash_fun_state,
    )?;

    let (common_sort_id, mut lhs_pat, mut rhs_pat) = align_rewrite_sorts(
        lhs_term,
        rhs_term,
        grammar,
        &meta,
        raw_lhs,
        raw_rhs,
        context,
    )?;
    let common_sort = encode_kore_sort(grammar.sort_dag.name(common_sort_id));

    let mut req_pat = lower_optional_condition(
        requires,
        &enriched_var_sorts,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        &mut hash_fun_state,
    )?;
    let mut ens_pat = lower_optional_condition(
        ensures,
        &enriched_var_sorts,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        &mut hash_fun_state,
    )?;
    unify_record_parts(
        &mut lhs_pat,
        &mut rhs_pat,
        &mut req_pat,
        &mut ens_pat,
        grammar,
        &meta,
        context,
    )?;

    Ok(classify_and_build_record(
        meta,
        common_sort,
        lhs_pat,
        rhs_pat,
        req_pat,
        ens_pat,
        context,
        hash_fun_state.extra_decls,
        hash_fun_state.extra_axioms,
    ))
}

struct UnifiedVariable {
    sort: Sort,
    sort_id: SortId,
    occurrences: Vec<(Sort, SortId)>,
}

fn kore_sort_to_sort_id(grammar: &Grammar, sort: &Sort) -> Option<SortId> {
    grammar.sort_dag.iter_ids().find(|&id| {
        let name = grammar.sort_dag.name(id);
        !is_internal_sort_name(name) && encode_kore_sort(name) == *sort
    })
}

fn sort_le_for_unification(dag: &SortDag, sub: SortId, sup: SortId) -> bool {
    if dag.is_subsort(sub, sup) {
        return true;
    }
    dag.name(sup) == "K" && dag.get("KItem").is_some_and(|kitem| dag.is_subsort(sub, kitem))
}

fn greatest_common_subsorts(dag: &SortDag, sorts: &[SortId]) -> Vec<SortId> {
    let candidates: Vec<SortId> = dag
        .iter_ids()
        .filter(|&cand| {
            !is_internal_sort_name(dag.name(cand))
                && sorts.iter().all(|&s| sort_le_for_unification(dag, cand, s))
        })
        .collect();
    candidates
        .iter()
        .copied()
        .filter(|&cand| {
            !candidates
                .iter()
                .any(|&other| other != cand && sort_le_for_unification(dag, cand, other))
        })
        .collect()
}

fn collect_free_variable_sorts(pattern: &Pattern, out: &mut BTreeMap<String, Vec<Sort>>) {
    match pattern {
        Pattern::ElementVariable { name, sort } => {
            let sorts = out.entry(name.as_str().to_owned()).or_default();
            if !sorts.contains(sort) {
                sorts.push(sort.clone());
            }
        }
        Pattern::Exists { .. } | Pattern::Forall { .. } | Pattern::Mu { .. } | Pattern::Nu { .. } => {}
        _ => {
            let mut children = Vec::new();
            pattern.direct_children(&mut children);
            for child in children {
                collect_free_variable_sorts(child, out);
            }
        }
    }
}

fn collapse_singleton_append(pattern: &Pattern) -> Option<Pattern> {
    let Pattern::Application { symbol, args, .. } = pattern else {
        return None;
    };
    if symbol.as_str() != "append" || args.len() != 2 {
        return None;
    }
    let Pattern::Application {
        symbol: inner_symbol,
        args: inner_args,
        ..
    } = &args[0]
    else {
        return None;
    };
    let is_dotk = |p: &Pattern| {
        matches!(p, Pattern::Application { symbol, args, .. } if symbol.as_str() == "dotk" && args.is_empty())
    };
    if inner_symbol.as_str() != "kseq" || inner_args.len() != 2 || !is_dotk(&inner_args[1]) {
        return None;
    }
    Some(Pattern::Application {
        symbol: Identifier::new("kseq"),
        sort_args: Box::new([]),
        args: Box::new([inner_args[0].clone(), args[1].clone()]),
    })
}

fn replace_unified_variables(
    pattern: &mut Pattern,
    unified: &BTreeMap<String, UnifiedVariable>,
    grammar: &Grammar,
) {
    let replacement = match &*pattern {
        Pattern::ElementVariable { name, sort } => {
            let Some(var) = unified.get(name.as_str()) else {
                return;
            };
            if *sort == var.sort {
                return;
            }
            let Some(&(_, target)) = var.occurrences.iter().find(|(s, _)| s == sort) else {
                return;
            };
            let unified_var = Pattern::ElementVariable {
                name: name.clone(),
                sort: var.sort.clone(),
            };
            Some(wrap_sort_injection(unified_var, var.sort_id, target, grammar))
        }
        Pattern::Exists { .. } | Pattern::Forall { .. } | Pattern::Mu { .. } | Pattern::Nu { .. } => {
            return;
        }
        _ => None,
    };
    if let Some(new_pattern) = replacement {
        *pattern = new_pattern;
        return;
    }
    let mut children = Vec::new();
    pattern.direct_children_mut(&mut children);
    for child in children {
        replace_unified_variables(child, unified, grammar);
    }
    if let Some(collapsed) = collapse_singleton_append(pattern) {
        *pattern = collapsed;
    }
}

fn display_kore_variable(name: &str) -> &str {
    name.strip_prefix("Var").filter(|rest| !rest.is_empty()).unwrap_or(name)
}

fn unify_rule_variable_sorts(
    patterns: &mut [&mut Pattern],
    grammar: &Grammar,
    rule_name: &str,
) -> Result<(), FrontendError> {
    let mut occurrences: BTreeMap<String, Vec<Sort>> = BTreeMap::new();
    for pattern in patterns.iter() {
        collect_free_variable_sorts(pattern, &mut occurrences);
    }
    let mut unified: BTreeMap<String, UnifiedVariable> = BTreeMap::new();
    for (name, sorts) in occurrences {
        if sorts.len() < 2 {
            continue;
        }
        let Some(resolved) = sorts
            .iter()
            .map(|sort| kore_sort_to_sort_id(grammar, sort).map(|id| (sort.clone(), id)))
            .collect::<Option<Vec<(Sort, SortId)>>>()
        else {
            continue;
        };
        let ids: Vec<SortId> = resolved.iter().map(|&(_, id)| id).collect();
        let sort_list = ids
            .iter()
            .map(|&id| format!("`{}`", grammar.sort_dag.name(id)))
            .collect::<Vec<_>>()
            .join(", ");
        let glbs = greatest_common_subsorts(&grammar.sort_dag, &ids);
        let display = display_kore_variable(&name);
        let glb = match glbs.as_slice() {
            [single] => *single,
            [] => {
                return Err(FrontendError::Lowering(format!(
                    "variable `{display}` in {rule_name} is used at sorts {sort_list} which have no common subsort"
                )));
            }
            many => {
                let names = many
                    .iter()
                    .map(|&id| format!("`{}`", grammar.sort_dag.name(id)))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(FrontendError::Lowering(format!(
                    "variable `{display}` in {rule_name} is used at sorts {sort_list} whose greatest common subsort is ambiguous ({names}); add an explicit sort annotation"
                )));
            }
        };
        unified.insert(
            name,
            UnifiedVariable {
                sort: encode_kore_sort(grammar.sort_dag.name(glb)),
                sort_id: glb,
                occurrences: resolved,
            },
        );
    }
    if unified.is_empty() {
        return Ok(());
    }
    for pattern in patterns.iter_mut() {
        replace_unified_variables(pattern, &unified, grammar);
    }
    Ok(())
}

fn describe_rule(meta: &RuleRecordMeta, context: &LoweringContext) -> String {
    let kind_word = match meta.bubble_kind {
        BubbleKind::Claim => "claim",
        _ => "rule",
    };
    let named = match &meta.label {
        Some(label) => format!("{kind_word} [{label}]"),
        None => kind_word.to_owned(),
    };
    let loc = context
        .source_locations
        .get(meta.file_index as usize)
        .map(|tbl| format!(" ({})", tbl.format_location(meta.span.start)))
        .unwrap_or_default();
    format!("{named}{loc}")
}

fn unify_record_parts(
    lhs: &mut Pattern,
    rhs: &mut Pattern,
    requires: &mut Option<Pattern>,
    ensures: &mut Option<Pattern>,
    grammar: &Grammar,
    meta: &RuleRecordMeta,
    context: &LoweringContext,
) -> Result<(), FrontendError> {
    let mut parts: Vec<&mut Pattern> = vec![lhs, rhs];
    parts.extend(requires.as_mut());
    parts.extend(ensures.as_mut());
    unify_rule_variable_sorts(&mut parts, grammar, &describe_rule(meta, context))
}

struct HashFunLoweringState {
    sentence_index: u32,
    next_fun_id: u32,
    next_placeholder_id: u32,
    extra_decls: Vec<Sentence>,
    extra_axioms: Vec<Sentence>,
}

impl HashFunLoweringState {
    const fn new(sentence_index: u32) -> Self {
        Self {
            sentence_index,
            next_fun_id: 0,
            next_placeholder_id: 0,
            extra_decls: Vec::new(),
            extra_axioms: Vec::new(),
        }
    }
}

struct HashFunOccurrence<'a> {
    start: usize,
    end: usize,
    body: &'a str,
    arg: &'a str,
}

struct LoweredHashFunClause {
    lhs_term: LoweredTerm,
    rhs_term: LoweredTerm,
    bound_kore_vars: FxHashSet<String>,
}

fn find_matching_paren(text: &str, open_idx: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if open_idx >= bytes.len() || bytes[open_idx] != b'(' {
        return None;
    }
    let mut depth = 0_usize;
    let mut idx = open_idx;
    let mut in_string = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_string = true;
                idx += 1;
            }
            b'`' => {
                idx += 1;
                while idx < bytes.len() && bytes[idx] != b'`' {
                    idx += 1;
                }
                if idx < bytes.len() {
                    idx += 1;
                }
            }
            b'(' => {
                depth += 1;
                idx += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
                idx += 1;
            }
            _ => idx += 1,
        }
    }
    None
}

fn is_hash_fun_keyword_at(bytes: &[u8], idx: usize) -> bool {
    if !bytes[idx..].starts_with(b"#fun") {
        return false;
    }
    let prev_ok = idx == 0
        || !(bytes[idx - 1].is_ascii_alphanumeric() || matches!(bytes[idx - 1], b'_' | b'#'));
    let after = idx + 4;
    let next_ok =
        after >= bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
    prev_ok && next_ok
}

fn skip_hash_fun_body_at(text: &str, idx: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if !is_hash_fun_keyword_at(bytes, idx) {
        return None;
    }
    let mut scan = idx + 4;
    while scan < bytes.len() && bytes[scan].is_ascii_whitespace() {
        scan += 1;
    }
    let body_close = find_matching_paren(text, scan)?;
    Some(body_close + 1)
}

fn find_next_hash_fun(text: &str, start_from: usize) -> Result<Option<HashFunOccurrence<'_>>, FrontendError> {
    let bytes = text.as_bytes();
    let mut idx = start_from;
    let mut in_string = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx += 1;
            continue;
        }
        if b == b'`' {
            idx += 1;
            while idx < bytes.len() && bytes[idx] != b'`' {
                idx += 1;
            }
            if idx < bytes.len() {
                idx += 1;
            }
            continue;
        }
        if is_hash_fun_keyword_at(bytes, idx) {
            let mut scan = idx + 4;
            while scan < bytes.len() && bytes[scan].is_ascii_whitespace() {
                scan += 1;
            }
            if scan >= bytes.len() || bytes[scan] != b'(' {
                return Err(FrontendError::Parse(
                    "malformed `#fun`: expected `(` after `#fun`".to_owned(),
                ));
            }
            let body_open = scan;
            let body_close = find_matching_paren(text, body_open).ok_or_else(|| {
                FrontendError::Parse("malformed `#fun`: unclosed body `(...)`".to_owned())
            })?;
            let mut arg_scan = body_close + 1;
            while arg_scan < bytes.len() && bytes[arg_scan].is_ascii_whitespace() {
                arg_scan += 1;
            }
            if arg_scan >= bytes.len() || bytes[arg_scan] != b'(' {
                return Err(FrontendError::Parse(
                    "malformed `#fun`: expected argument `(...)` after `#fun(...)`".to_owned(),
                ));
            }
            let arg_open = arg_scan;
            let arg_close = find_matching_paren(text, arg_open).ok_or_else(|| {
                FrontendError::Parse("malformed `#fun`: unclosed argument `(...)`".to_owned())
            })?;
            return Ok(Some(HashFunOccurrence {
                start: idx,
                end: arg_close + 1,
                body: &text[body_open + 1..body_close],
                arg: &text[arg_open + 1..arg_close],
            }));
        }
        idx += 1;
    }
    Ok(None)
}

fn find_top_level_pipe_splits(body: &str) -> Vec<usize> {
    let bytes = body.as_bytes();
    let mut split_points = Vec::new();
    let mut in_string = false;
    let mut paren = 0_usize;
    let mut bracket = 0_usize;
    let mut brace = 0_usize;
    let mut idx = 0_usize;

    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_string = true;
                idx += 1;
            }
            b'`' => {
                idx += 1;
                while idx < bytes.len() && bytes[idx] != b'`' {
                    idx += 1;
                }
                if idx < bytes.len() {
                    idx += 1;
                }
            }
            b'(' => {
                paren += 1;
                idx += 1;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                idx += 1;
            }
            b'[' => {
                bracket += 1;
                idx += 1;
            }
            b']' => {
                bracket = bracket.saturating_sub(1);
                idx += 1;
            }
            b'{' => {
                brace += 1;
                idx += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                idx += 1;
            }
            b'|' if paren == 0 && bracket == 0 && brace == 0 => {
                let prev_is_op = idx > 0
                    && (bytes[idx - 1] == b'|' || bytes[idx - 1].is_ascii_alphabetic());
                let next_is_op = idx + 1 < bytes.len()
                    && (matches!(bytes[idx + 1], b'|' | b'-' | b'=')
                        || bytes[idx + 1].is_ascii_alphabetic());
                if !prev_is_op && !next_is_op {
                    split_points.push(idx);
                }
                idx += 1;
            }
            _ => idx += 1,
        }
    }
    split_points
}

fn split_hash_fun_clauses(body: &str) -> Result<Vec<(String, String)>, FrontendError> {
    let split_points = find_top_level_pipe_splits(body);
    if !split_points.is_empty() {
        let mut segments = Vec::with_capacity(split_points.len() + 1);
        let mut start = 0_usize;
        for pos in split_points {
            segments.push(body[start..pos].trim());
            start = pos + 1;
        }
        segments.push(body[start..].trim());

        let mut clauses = Vec::with_capacity(segments.len());
        let mut all_have_arrows = true;
        for seg in segments {
            if let Some(pair) = split_top_level_arrow(seg) {
                clauses.push(pair);
            } else {
                all_have_arrows = false;
                break;
            }
        }
        if all_have_arrows && !clauses.is_empty() {
            return Ok(clauses);
        }
    }

    let trimmed = body.trim();
    if let Some(pair) = split_top_level_arrow(trimmed) {
        return Ok(vec![pair]);
    }
    let pair = split_rewrite_body(trimmed).map_err(|_| {
        FrontendError::Parse(format!(
            "malformed `#fun` body `{trimmed}`: expected `LHS => RHS`"
        ))
    })?;
    Ok(vec![pair])
}

fn common_super_sort(a: SortId, b: SortId, grammar: &Grammar) -> Result<SortId, FrontendError> {
    if a == b {
        return Ok(a);
    }
    if grammar.sort_dag.is_subsort(b, a) {
        return Ok(a);
    }
    if grammar.sort_dag.is_subsort(a, b) {
        return Ok(b);
    }
    grammar.sort_dag.least_upper_bound(a, b).ok_or_else(|| {
        FrontendError::Lowering(format!(
            "incompatible `#fun` sorts `{}` and `{}`",
            grammar.sort_dag.name(a),
            grammar.sort_dag.name(b),
        ))
    })
}

fn collect_free_vars_with_sorts(
    pattern: &Pattern,
    bound: &FxHashSet<String>,
    out: &mut BTreeMap<String, Sort>,
) {
    match pattern {
        Pattern::ElementVariable { name, sort } => {
            if !bound.contains(name.as_str()) {
                out.entry(name.as_str().to_owned())
                    .or_insert_with(|| sort.clone());
            }
        }
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            for arg in args {
                collect_free_vars_with_sorts(arg, bound, out);
            }
        }
        Pattern::Not { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. }
        | Pattern::Next { arg, .. } => collect_free_vars_with_sorts(arg, bound, out),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            collect_free_vars_with_sorts(left, bound, out);
            collect_free_vars_with_sorts(right, bound, out);
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            let mut inner_bound = bound.clone();
            inner_bound.insert(variable.name.as_str().to_owned());
            collect_free_vars_with_sorts(body, &inner_bound, out);
        }
        Pattern::Mu { body, .. } | Pattern::Nu { body, .. } => {
            collect_free_vars_with_sorts(body, bound, out);
        }
        Pattern::SetVariable { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. }
        | Pattern::StringLiteral(_) => {}
    }
}

fn substitute_pattern_placeholders(
    pattern: &Pattern,
    placeholders: &FxHashMap<String, Pattern>,
) -> Pattern {
    if placeholders.is_empty() {
        return pattern.clone();
    }
    match pattern {
        Pattern::ElementVariable { name, .. } => placeholders
            .get(name.as_str())
            .cloned()
            .unwrap_or_else(|| pattern.clone()),
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: args
                .iter()
                .map(|a| substitute_pattern_placeholders(a, placeholders))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::And { sort, args } => Pattern::And {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| substitute_pattern_placeholders(a, placeholders))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::Or { sort, args } => Pattern::Or {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| substitute_pattern_placeholders(a, placeholders))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::Not { sort, arg } => Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(substitute_pattern_placeholders(arg, placeholders)),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(substitute_pattern_placeholders(left, placeholders)),
            right: Box::new(substitute_pattern_placeholders(right, placeholders)),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(substitute_pattern_placeholders(left, placeholders)),
            right: Box::new(substitute_pattern_placeholders(right, placeholders)),
        },
        Pattern::Implies { sort, left, right } => Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(substitute_pattern_placeholders(left, placeholders)),
            right: Box::new(substitute_pattern_placeholders(right, placeholders)),
        },
        Pattern::Iff { sort, left, right } => Pattern::Iff {
            sort: sort.clone(),
            left: Box::new(substitute_pattern_placeholders(left, placeholders)),
            right: Box::new(substitute_pattern_placeholders(right, placeholders)),
        },
        Pattern::Exists {
            sort,
            variable,
            body,
        } => Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(substitute_pattern_placeholders(body, placeholders)),
        },
        Pattern::Forall {
            sort,
            variable,
            body,
        } => Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(substitute_pattern_placeholders(body, placeholders)),
        },
        other => other.clone(),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers an RHS expression that may contain nested `#fun` local functions"
)]
fn lower_rhs_expr_with_hash_fun(
    raw_rhs: &str,
    preferred_sort: SortId,
    enriched_var_sorts: &FxHashMap<String, String>,
    explicit_var_sorts: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<LoweredTerm, FrontendError> {
    let (rewritten, placeholders) = desugar_hash_funs_in_expr(
        raw_rhs,
        enriched_var_sorts,
        explicit_var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        hash_fun_state,
    )?;
    let rhs_enriched = annotate_known_variables(&rewritten, enriched_var_sorts);
    let mut term = parse_and_lower_rhs(
        &rhs_enriched,
        preferred_sort,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
    )?;
    if !placeholders.is_empty() {
        term.pattern = substitute_pattern_placeholders(&term.pattern, &placeholders);
    }
    Ok(term)
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites all `#fun(...)(...)` occurrences in an expression into typed placeholders"
)]
fn desugar_hash_funs_in_expr(
    expr: &str,
    outer_enriched_vars: &FxHashMap<String, String>,
    outer_explicit_vars: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<(String, FxHashMap<String, Pattern>), FrontendError> {
    if !contains_identifier_outside_strings(expr, "#fun") {
        return Ok((expr.to_owned(), FxHashMap::default()));
    }
    let mut out = String::with_capacity(expr.len());
    let mut placeholders: FxHashMap<String, Pattern> = FxHashMap::default();
    let mut cursor = 0_usize;

    while let Some(occ) = find_next_hash_fun(expr, cursor)? {
        out.push_str(&expr[cursor..occ.start]);
        let (replacement_text, placeholder_kore, call_pattern) = lower_single_hash_fun(
            &occ,
            outer_enriched_vars,
            outer_explicit_vars,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
            wildcard_counter,
            hash_fun_state,
        )?;
        out.push_str(&replacement_text);
        placeholders.insert(placeholder_kore, call_pattern);
        cursor = occ.end;
    }
    out.push_str(&expr[cursor..]);
    Ok((out, placeholders))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers one `#fun(P1 => B1 | ...)(ARG)` into a helper function symbol and axioms"
)]
fn lower_single_hash_fun(
    occ: &HashFunOccurrence<'_>,
    outer_enriched_vars: &FxHashMap<String, String>,
    outer_explicit_vars: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<(String, String, Pattern), FrontendError> {
    let arg_term = lower_rhs_expr_with_hash_fun(
        occ.arg.trim(),
        context.rule_root_sort,
        outer_enriched_vars,
        outer_explicit_vars,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        hash_fun_state,
    )?;

    let raw_clauses = split_hash_fun_clauses(occ.body)?;
    let mut lowered_clauses = Vec::with_capacity(raw_clauses.len());
    let mut captured_vars: BTreeMap<String, Sort> = BTreeMap::new();
    let mut preferred_body_sort = context.rule_root_sort;

    for (raw_lhs, raw_rhs) in &raw_clauses {
        let clause = lower_hash_fun_clause(
            raw_lhs,
            raw_rhs,
            arg_term.sort_id,
            preferred_body_sort,
            outer_enriched_vars,
            outer_explicit_vars,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
            wildcard_counter,
            hash_fun_state,
        )?;
        collect_free_vars_with_sorts(
            &clause.rhs_term.pattern,
            &clause.bound_kore_vars,
            &mut captured_vars,
        );
        preferred_body_sort = clause.rhs_term.sort_id;
        lowered_clauses.push(clause);
    }

    let mut param_sort_id = arg_term.sort_id;
    let mut body_sort_id = lowered_clauses[0].rhs_term.sort_id;
    for clause in &lowered_clauses {
        param_sort_id = common_super_sort(param_sort_id, clause.lhs_term.sort_id, grammar)?;
        body_sort_id = common_super_sort(body_sort_id, clause.rhs_term.sort_id, grammar)?;
    }

    let aligned_arg =
        wrap_sort_injection(arg_term.pattern, arg_term.sort_id, param_sort_id, grammar);
    let (kore_sym, body_sort_name) = emit_hash_fun_symbol_and_axioms(
        param_sort_id,
        body_sort_id,
        &captured_vars,
        lowered_clauses,
        grammar,
        hash_fun_state,
    );

    let mut call_args = Vec::with_capacity(captured_vars.len() + 1);
    for (var_name, var_sort) in &captured_vars {
        call_args.push(Pattern::ElementVariable {
            name: Identifier::new(var_name.clone()),
            sort: var_sort.clone(),
        });
    }
    call_args.push(aligned_arg);
    let call_pattern = Pattern::Application {
        symbol: Identifier::new(kore_sym),
        sort_args: Box::new([]),
        args: call_args.into_boxed_slice(),
    };

    let placeholder_id = hash_fun_state.next_placeholder_id;
    hash_fun_state.next_placeholder_id += 1;
    let placeholder_raw = format!("KayoHashFunCall{placeholder_id}");
    let placeholder_kore = encode_variable_name(&placeholder_raw);
    let replacement = format!(" {placeholder_raw}:{body_sort_name} ");
    Ok((replacement, placeholder_kore, call_pattern))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers one `LHS => RHS` clause inside `#fun(...)` with proper local variable shadowing"
)]
fn lower_hash_fun_clause(
    raw_lhs: &str,
    raw_rhs: &str,
    arg_sort_id: SortId,
    preferred_body_sort: SortId,
    outer_enriched_vars: &FxHashMap<String, String>,
    outer_explicit_vars: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<LoweredHashFunClause, FrontendError> {
    let clause_declared_vars = discover_declared_variable_sorts(&[raw_lhs, raw_rhs], context)?;
    let lhs_annotated = annotate_known_variables(raw_lhs, &clause_declared_vars);
    let mut lhs_inferred_vars: FxHashMap<String, String> = FxHashMap::default();
    let lhs_term = match parse_and_lower_term(
        &lhs_annotated,
        arg_sort_id,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        Some(&mut lhs_inferred_vars),
    ) {
        Ok(term) => term,
        Err(first_err) if arg_sort_id != context.rule_root_sort => {
            lhs_inferred_vars.clear();
            parse_and_lower_term(
                &lhs_annotated,
                context.rule_root_sort,
                grammar,
                lexer,
                context,
                cache,
                token_buf,
                wildcard_counter,
                Some(&mut lhs_inferred_vars),
            )
            .map_err(|_| first_err)?
        }
        Err(err) => return Err(err),
    };

    let mut bound_kore_vars = FxHashSet::default();
    collect_free_var_names(&lhs_term.pattern, &mut bound_kore_vars);

    let mut clause_enriched_vars = outer_enriched_vars.clone();
    let mut clause_explicit_vars = outer_explicit_vars.clone();
    for (name, sort) in &lhs_inferred_vars {
        clause_enriched_vars.insert(name.clone(), sort.clone());
        clause_explicit_vars.remove(name);
    }
    for (name, sort) in &clause_declared_vars {
        clause_enriched_vars.insert(name.clone(), sort.clone());
        clause_explicit_vars.insert(name.clone(), sort.clone());
    }

    let rhs_term = lower_rhs_expr_with_hash_fun(
        raw_rhs,
        preferred_body_sort,
        &clause_enriched_vars,
        &clause_explicit_vars,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        hash_fun_state,
    )?;

    Ok(LoweredHashFunClause {
        lhs_term,
        rhs_term,
        bound_kore_vars,
    })
}

fn build_hash_fun_clause_args(
    captured_vars: &BTreeMap<String, Sort>,
    clauses: Vec<LoweredHashFunClause>,
    param_sort_id: SortId,
    body_sort_id: SortId,
    grammar: &Grammar,
) -> Vec<(Vec<Pattern>, Pattern)> {
    let mut clause_args_list: Vec<(Vec<Pattern>, Pattern)> = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut arg_pats = Vec::with_capacity(captured_vars.len() + 1);
        for (cap_idx, (cap_name, cap_sort)) in captured_vars.iter().enumerate() {
            let pat = if clause.bound_kore_vars.contains(cap_name.as_str()) {
                Pattern::ElementVariable {
                    name: Identifier::new(format!("Var'Unds'Shadow{cap_idx}")),
                    sort: cap_sort.clone(),
                }
            } else {
                Pattern::ElementVariable {
                    name: Identifier::new(cap_name.clone()),
                    sort: cap_sort.clone(),
                }
            };
            arg_pats.push(pat);
        }
        let aligned_lhs = wrap_sort_injection(
            clause.lhs_term.pattern,
            clause.lhs_term.sort_id,
            param_sort_id,
            grammar,
        );
        arg_pats.push(aligned_lhs);
        let aligned_rhs = wrap_sort_injection(
            clause.rhs_term.pattern,
            clause.rhs_term.sort_id,
            body_sort_id,
            grammar,
        );
        clause_args_list.push((arg_pats, aligned_rhs));
    }
    clause_args_list
}

fn emit_hash_fun_symbol_and_axioms(
    param_sort_id: SortId,
    body_sort_id: SortId,
    captured_vars: &BTreeMap<String, Sort>,
    clauses: Vec<LoweredHashFunClause>,
    grammar: &Grammar,
    hash_fun_state: &mut HashFunLoweringState,
) -> (String, String) {
    let fun_id = hash_fun_state.next_fun_id;
    hash_fun_state.next_fun_id += 1;
    let raw_sym = format!("#fun_{}_{fun_id}", hash_fun_state.sentence_index);
    let kore_sym = encode_symbol_name(&raw_sym);

    let param_kore_sort = encode_kore_sort(grammar.sort_dag.name(param_sort_id));
    let body_sort_name = grammar.sort_dag.name(body_sort_id).to_owned();
    let body_kore_sort = encode_kore_sort(&body_sort_name);

    let mut arg_sorts = Vec::with_capacity(captured_vars.len() + 1);
    for var_sort in captured_vars.values() {
        arg_sorts.push(var_sort.clone());
    }
    arg_sorts.push(param_kore_sort);

    hash_fun_state.extra_decls.push(Sentence::SymbolDecl {
        symbol: Identifier::new(kore_sym.clone()),
        sort_vars: Box::new([]),
        arg_sorts: arg_sorts.clone().into_boxed_slice(),
        result_sort: body_kore_sort.clone(),
        attributes: Attributes(vec![attr_unit("function")]),
    });

    let clause_args_list =
        build_hash_fun_clause_args(captured_vars, clauses, param_sort_id, body_sort_id, grammar);

    let pred_sort = Sort::variable("R");
    let param_vars: Vec<Variable> = arg_sorts
        .iter()
        .enumerate()
        .map(|(i, sort)| Variable::element(format!("X{i}"), sort.clone()))
        .collect();
    let head_app = Pattern::Application {
        symbol: Identifier::new(kore_sym.clone()),
        sort_args: Box::new([]),
        args: param_vars
            .iter()
            .map(|v| Pattern::ElementVariable {
                name: v.name.clone(),
                sort: v.sort.clone(),
            })
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    };

    let clause_count = clause_args_list.len();
    for (c_idx, (arg_pats, rhs_pat)) in clause_args_list.iter().enumerate() {
        let own_matches = build_argument_matches(&param_vars, arg_pats, &arg_sorts, &pred_sort);
        let own_premise = Pattern::And {
            sort: pred_sort.clone(),
            args: Box::new([
                Pattern::Top {
                    sort: pred_sort.clone(),
                },
                own_matches,
            ]),
        };

        let (antecedent, attrs) = if c_idx == 0 {
            (own_premise, Attributes::new())
        } else {
            let neg_earlier = build_earlier_clause_negation(
                &clause_args_list[..c_idx],
                arg_pats,
                rhs_pat,
                &param_vars,
                &arg_sorts,
                &pred_sort,
            );
            let combined = Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([neg_earlier, own_premise]),
            };
            let clause_attrs = if c_idx + 1 == clause_count {
                Attributes(vec![attr_unit("owise")])
            } else {
                Attributes(vec![attr_string("priority", &(50 + c_idx).to_string())])
            };
            (combined, clause_attrs)
        };

        let rhs_and_top = Pattern::And {
            sort: body_kore_sort.clone(),
            args: Box::new([
                rhs_pat.clone(),
                Pattern::Top {
                    sort: body_kore_sort.clone(),
                },
            ]),
        };
        let pattern = Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(antecedent),
            right: Box::new(Pattern::Equals {
                operand_sort: Box::new(body_kore_sort.clone()),
                result_sort: pred_sort.clone(),
                left: Box::new(head_app.clone()),
                right: Box::new(rhs_and_top),
            }),
        };
        hash_fun_state.extra_axioms.push(Sentence::Axiom {
            sort_vars: Box::new([Identifier::new("R")]),
            pattern: Box::new(pattern),
            attributes: attrs,
        });
    }

    (kore_sym, body_sort_name)
}

fn build_earlier_clause_negation(
    earlier_clauses: &[(Vec<Pattern>, Pattern)],
    own_args: &[Pattern],
    own_rhs: &Pattern,
    param_vars: &[Variable],
    arg_sorts: &[Sort],
    pred_sort: &Sort,
) -> Pattern {
    let mut reserved: FxHashSet<String> = FxHashSet::default();
    for var in param_vars {
        reserved.insert(var.name.as_str().to_owned());
    }
    for pat in own_args {
        collect_free_var_names(pat, &mut reserved);
    }
    collect_free_var_names(own_rhs, &mut reserved);

    let mut comp_terms = Vec::with_capacity(earlier_clauses.len());
    for (earlier_args, _) in earlier_clauses {
        let mut rename_map: FxHashMap<String, Variable> = FxHashMap::default();
        let mut ordered_vars: Vec<Variable> = Vec::new();
        let refreshed: Vec<Pattern> = earlier_args
            .iter()
            .map(|p| refresh_pattern_vars(p, &mut reserved, &mut rename_map, &mut ordered_vars))
            .collect();
        let matches = build_argument_matches(param_vars, &refreshed, arg_sorts, pred_sort);
        let mut candidate = Pattern::And {
            sort: pred_sort.clone(),
            args: Box::new([
                Pattern::Top {
                    sort: pred_sort.clone(),
                },
                matches,
            ]),
        };
        for var in ordered_vars.into_iter().rev() {
            candidate = Pattern::Exists {
                sort: pred_sort.clone(),
                variable: Box::new(var),
                body: Box::new(candidate),
            };
        }
        comp_terms.push(candidate);
    }

    let mut disjunction = Pattern::Bottom {
        sort: pred_sort.clone(),
    };
    for term in comp_terms.into_iter().rev() {
        disjunction = Pattern::Or {
            sort: pred_sort.clone(),
            args: Box::new([term, disjunction]),
        };
    }
    Pattern::Not {
        sort: pred_sort.clone(),
        arg: Box::new(disjunction),
    }
}

struct PreparedCellSpec {
    name: String,
    content_sort_id: SortId,
    lhs_expr: String,
    rhs_expr: String,
    unchanged: bool,
}

#[expect(
    clippy::too_many_arguments,
    reason = "cell spec preparation parses nested rewrites with the shared lexer buffers"
)]
fn prepare_cell_specs(
    top_cells: &[(String, String)],
    requires: Option<&str>,
    ensures: Option<&str>,
    config_tree: &ConfigTree,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<(Vec<PreparedCellSpec>, Vec<String>), FrontendError> {
    let mut flat_cells: Vec<(String, String)> = Vec::new();
    flatten_rule_cells(top_cells, config_tree, &mut flat_cells)?;

    let mut dot_counter = 0_u32;
    let mut wild_counter = 0_u32;
    let mut prepared: Vec<PreparedCellSpec> = Vec::with_capacity(flat_cells.len());
    let mut all_slices: Vec<String> = Vec::with_capacity(flat_cells.len() * 2 + 2);

    for (cell_name, raw_inner) in flat_cells {
        let Some(cell_meta) = config_tree.cells_by_name.get(&cell_name) else {
            return Err(FrontendError::Lowering(format!(
                "unknown configuration cell `<{cell_name}>` in rule"
            )));
        };
        let content_sort_name = cell_meta.content_sort_name.as_deref().unwrap_or("K");
        let content_sort_id = grammar
            .sort_dag
            .get(content_sort_name)
            .unwrap_or(context.rule_root_sort);

        let (lead_dots, core, trail_dots) = strip_cell_ellipses(raw_inner.trim());
        let (lhs_expr, rhs_expr, unchanged) =
            if let Some((c_lhs, c_rhs)) = split_top_level_arrow(core) {
                let (l, r) = apply_cell_ellipses(
                    &c_lhs,
                    &c_rhs,
                    content_sort_name,
                    lead_dots,
                    trail_dots,
                    &mut dot_counter,
                );
                (l, r, false)
            } else {
                let named = name_bare_wildcards(core, &mut wild_counter);
                let nested = if contains_rewrite_arrow(&named) {
                    split_nested_rewrites(&named, content_sort_id, grammar, lexer, cache, token_buf)?
                } else {
                    None
                };
                let unchanged = nested.is_none();
                let (c_lhs, c_rhs) = nested.unwrap_or_else(|| (named.clone(), named));
                let (l, r) = apply_cell_ellipses(
                    &c_lhs,
                    &c_rhs,
                    content_sort_name,
                    lead_dots,
                    trail_dots,
                    &mut dot_counter,
                );
                (l, r, unchanged)
            };
        all_slices.push(lhs_expr.clone());
        if !unchanged {
            all_slices.push(rhs_expr.clone());
        }
        prepared.push(PreparedCellSpec {
            name: cell_name,
            content_sort_id,
            lhs_expr,
            rhs_expr,
            unchanged,
        });
    }
    if let Some(req) = requires {
        all_slices.push(req.to_owned());
    }
    if let Some(ens) = ensures {
        all_slices.push(ens.to_owned());
    }
    Ok((prepared, all_slices))
}

#[expect(
    clippy::too_many_arguments,
    reason = "parses and lowers a single RHS cell expression with enriched/plain variable sort fallback"
)]
fn lower_cell_rhs_pattern(
    spec: &PreparedCellSpec,
    enriched_var_sorts: &FxHashMap<String, String>,
    var_sorts: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<Pattern, FrontendError> {
    let (expr_rewritten, placeholders) = desugar_hash_funs_in_expr(
        &spec.rhs_expr,
        enriched_var_sorts,
        var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        hash_fun_state,
    )?;
    let ann_enriched = annotate_known_variables(&expr_rewritten, enriched_var_sorts);
    let mut term = parse_and_lower_term(
        &ann_enriched,
        spec.content_sort_id,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        None,
    )?;
    if !placeholders.is_empty() {
        term.pattern = substitute_pattern_placeholders(&term.pattern, &placeholders);
    }
    let aligned = wrap_sort_injection(term.pattern, term.sort_id, spec.content_sort_id, grammar);
    let cell_sym = encode_symbol_name(&format!("<{}>", spec.name));
    Ok(Pattern::Application {
        symbol: Identifier::new(cell_sym),
        sort_args: Box::new([]),
        args: Box::new([aligned]),
    })
}

type CellLhsLoweringOutput = (FxHashMap<String, Pattern>, FxHashMap<String, String>);

#[expect(
    clippy::too_many_arguments,
    reason = "lowers all LHS cell patterns and accumulates inferred LHS variable sorts"
)]
fn lower_cell_lhs_patterns(
    prepared: &[PreparedCellSpec],
    var_sorts: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
) -> Result<CellLhsLoweringOutput, FrontendError> {
    let mut lhs_inferred_vars: FxHashMap<String, String> = FxHashMap::default();
    let mut lhs_cell_pats: FxHashMap<String, Pattern> = FxHashMap::default();
    for spec in prepared {
        let ann = annotate_known_variables(&spec.lhs_expr, var_sorts);
        let term = parse_and_lower_term(
            &ann,
            spec.content_sort_id,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
            wildcard_counter,
            Some(&mut lhs_inferred_vars),
        )?;
        let aligned = wrap_sort_injection(term.pattern, term.sort_id, spec.content_sort_id, grammar);
        let cell_sym = encode_symbol_name(&format!("<{}>", spec.name));
        if lhs_cell_pats
            .insert(
                spec.name.clone(),
                Pattern::Application {
                    symbol: Identifier::new(cell_sym),
                    sort_args: Box::new([]),
                    args: Box::new([aligned]),
                },
            )
            .is_some()
        {
            return Err(FrontendError::Lowering(format!(
                "duplicate cell `<{}>` in rule pattern (kayo-k-frontend fails closed)",
                spec.name
            )));
        }
    }
    Ok((lhs_cell_pats, lhs_inferred_vars))
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "configuration-concretizing lowering path for multi-cell and local-rewrite K rules"
)]
fn lower_cell_rewrite_bubble(
    meta: RuleRecordMeta,
    top_cells: &[(String, String)],
    requires: Option<&str>,
    ensures: Option<&str>,
    config_tree: &ConfigTree,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<RuleLoweringRecord, FrontendError> {
    let (prepared, all_slices) = prepare_cell_specs(
        top_cells,
        requires,
        ensures,
        config_tree,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
    )?;
    let slice_refs: Vec<&str> = all_slices.iter().map(String::as_str).collect();
    let var_sorts = discover_declared_variable_sorts(&slice_refs, context)?;

    let mut wildcard_counter = 0_u32;
    let mut hash_fun_state = HashFunLoweringState::new(meta.sentence_index);
    let (lhs_cell_pats, lhs_inferred_vars) = lower_cell_lhs_patterns(
        &prepared,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
    )?;

    let mut enriched_var_sorts = var_sorts.clone();
    for (k, v) in lhs_inferred_vars {
        enriched_var_sorts.entry(k).or_insert(v);
    }

    let mut rhs_cell_pats: FxHashMap<String, Pattern> = FxHashMap::default();
    for spec in &prepared {
        if spec.unchanged {
            if let Some(pat) = lhs_cell_pats.get(&spec.name) {
                rhs_cell_pats.insert(spec.name.clone(), pat.clone());
            }
            continue;
        }
        let pat = lower_cell_rhs_pattern(
            spec,
            &enriched_var_sorts,
            &var_sorts,
            grammar,
            lexer,
            context,
            cache,
            token_buf,
            &mut wildcard_counter,
            &mut hash_fun_state,
        )?;
        rhs_cell_pats.insert(spec.name.clone(), pat);
    }

    let mut shared_gen_counter = 0_u32;
    let (mut lhs_top, mut rhs_top) = concretize_config_pair(
        &config_tree.root,
        &lhs_cell_pats,
        &rhs_cell_pats,
        &mut shared_gen_counter,
    );
    let top_sort = Sort::concrete(encode_sort_name(&config_tree.root.sort_name));

    let mut req_pat = lower_optional_condition(
        requires,
        &enriched_var_sorts,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        &mut hash_fun_state,
    )?;
    let mut ens_pat = lower_optional_condition(
        ensures,
        &enriched_var_sorts,
        &var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        &mut wildcard_counter,
        &mut hash_fun_state,
    )?;
    unify_record_parts(
        &mut lhs_top,
        &mut rhs_top,
        &mut req_pat,
        &mut ens_pat,
        grammar,
        &meta,
        context,
    )?;

    Ok(classify_and_build_record(
        meta,
        top_sort,
        lhs_top,
        rhs_top,
        req_pat,
        ens_pat,
        context,
        hash_fun_state.extra_decls,
        hash_fun_state.extra_axioms,
    ))
}

fn flatten_rule_cells(
    cells: &[(String, String)],
    config_tree: &ConfigTree,
    out: &mut Vec<(String, String)>,
) -> Result<(), FrontendError> {
    for (name, body) in cells {
        let is_container = config_tree
            .cells_by_name
            .get(name)
            .is_some_and(|m| !m.children.is_empty());
        if is_container {
            let trimmed = body
                .trim()
                .trim_start_matches("...")
                .trim_end_matches("...")
                .trim();
            if let Some(sub) = parse_xml_cell_elements(trimmed) {
                flatten_rule_cells(&sub, config_tree, out)?;
                continue;
            }
            return Err(FrontendError::Lowering(format!(
                "container cell `<{name}>` must contain explicit child cells, not bare content `{trimmed}` (kayo-k-frontend fails closed)"
            )));
        }
        out.push((name.clone(), body.clone()));
    }
    Ok(())
}

fn concretize_config_pair(
    cell: &ConfigCell,
    lhs_cells: &FxHashMap<String, Pattern>,
    rhs_cells: &FxHashMap<String, Pattern>,
    gen_counter: &mut u32,
) -> (Pattern, Pattern) {
    if let (Some(l), Some(r)) = (lhs_cells.get(&cell.name), rhs_cells.get(&cell.name)) {
        return (l.clone(), r.clone());
    }
    match &cell.kind {
        ConfigCellKind::Container { children } => {
            let any_descendant_present =
                subtree_has_any_cell(cell, lhs_cells);
            if !any_descendant_present {
                let id = *gen_counter;
                *gen_counter += 1;
                let var = Pattern::ElementVariable {
                    name: Identifier::new(format!("Var'Unds'Gen{id}")),
                    sort: Sort::concrete(encode_sort_name(&cell.sort_name)),
                };
                return (var.clone(), var);
            }
            let mut l_args = Vec::with_capacity(children.len());
            let mut r_args = Vec::with_capacity(children.len());
            for child in children {
                let (lc, rc) = concretize_config_pair(child, lhs_cells, rhs_cells, gen_counter);
                l_args.push(lc);
                r_args.push(rc);
            }
            let sym = encode_symbol_name(&format!("<{}>", cell.name));
            (
                Pattern::Application {
                    symbol: Identifier::new(sym.clone()),
                    sort_args: Box::new([]),
                    args: l_args.into_boxed_slice(),
                },
                Pattern::Application {
                    symbol: Identifier::new(sym),
                    sort_args: Box::new([]),
                    args: r_args.into_boxed_slice(),
                },
            )
        }
        ConfigCellKind::Leaf { .. } => {
            let id = *gen_counter;
            *gen_counter += 1;
            let var = Pattern::ElementVariable {
                name: Identifier::new(format!("Var'Unds'Gen{id}")),
                sort: Sort::concrete(encode_sort_name(&cell.sort_name)),
            };
            (var.clone(), var)
        }
    }
}

fn subtree_has_any_cell(cell: &ConfigCell, present: &FxHashMap<String, Pattern>) -> bool {
    if present.contains_key(&cell.name) {
        return true;
    }
    if let ConfigCellKind::Container { children } = &cell.kind {
        return children.iter().any(|c| subtree_has_any_cell(c, present));
    }
    false
}

fn strip_cell_ellipses(s: &str) -> (bool, &str, bool) {
    let mut cur = s.trim();
    let lead = if let Some(rest) = cur.strip_prefix("...") {
        cur = rest.trim_start();
        true
    } else {
        false
    };
    let trail = if let Some(rest) = cur.strip_suffix("...") {
        cur = rest.trim_end();
        true
    } else {
        false
    };
    (lead, cur, trail)
}

fn apply_cell_ellipses(
    lhs: &str,
    rhs: &str,
    content_sort: &str,
    lead_dots: bool,
    trail_dots: bool,
    dot_counter: &mut u32,
) -> (String, String) {
    let mut l = lhs.to_owned();
    let mut r = rhs.to_owned();
    if trail_dots {
        let id = *dot_counter;
        *dot_counter += 1;
        if content_sort == "K" {
            let dot_var = format!("_DotK{id}:K");
            l = if l.trim() == ".K" {
                dot_var.clone()
            } else {
                format!("({l}) ~> {dot_var}")
            };
            r = if r.trim() == ".K" {
                dot_var
            } else {
                format!("({r}) ~> {dot_var}")
            };
        } else {
            let dot_var = format!("_DotC{id}:{content_sort}");
            l = format!("({l}) {dot_var}");
            r = format!("({r}) {dot_var}");
        }
    }
    if lead_dots {
        let id = *dot_counter;
        *dot_counter += 1;
        if content_sort == "K" {
            let dot_var = format!("_DotK{id}:K");
            l = format!("{dot_var} ~> ({l})");
            r = format!("{dot_var} ~> ({r})");
        } else {
            let dot_var = format!("_DotC{id}:{content_sort}");
            l = format!("{dot_var} ({l})");
            r = format!("{dot_var} ({r})");
        }
    }
    (l, r)
}

fn name_bare_wildcards(text: &str, counter: &mut u32) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0_usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push_str(&text[i..i + 2]);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            let ch_len = text[i..].chars().next().map_or(1, char::len_utf8);
            out.push_str(&text[i..i + ch_len]);
            i += ch_len;
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'`' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'`' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        if b == b'_'
            && is_var_preceding_boundary(bytes, i)
            && (i + 1 >= bytes.len() || !is_var_tail(bytes[i + 1]))
        {
            let id = *counter;
            *counter += 1;
            let _ = write!(out, "_CellW{id}");
            i += 1;
            continue;
        }
        let ch_len = text[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&text[i..i + ch_len]);
        i += ch_len;
    }
    out
}

fn split_top_level_arrow(body: &str) -> Option<(String, String)> {
    let bytes = body.as_bytes();
    let mut in_string = false;
    let mut paren = 0_usize;
    let mut bracket = 0_usize;
    let mut brace = 0_usize;
    let mut xml_depth = 0_usize;
    let mut idx = 0_usize;

    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_string = true;
                idx += 1;
            }
            b'(' => {
                paren += 1;
                idx += 1;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                idx += 1;
            }
            b'[' => {
                bracket += 1;
                idx += 1;
            }
            b']' => {
                bracket = bracket.saturating_sub(1);
                idx += 1;
            }
            b'{' => {
                brace += 1;
                idx += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                idx += 1;
            }
            b'<' if idx + 1 < bytes.len() && bytes[idx + 1] == b'/' => {
                if let Some(rel) = bytes[idx..].iter().position(|&c| c == b'>') {
                    xml_depth = xml_depth.saturating_sub(1);
                    idx += rel + 1;
                } else {
                    idx += 1;
                }
            }
            b'<' if (idx == 0 || bytes[idx - 1] != b'<')
                && idx + 1 < bytes.len()
                && bytes[idx + 1].is_ascii_alphabetic() =>
            {
                if let Some(rel) = bytes[idx..].iter().position(|&c| c == b'>')
                    && !(rel >= 1 && bytes[idx + rel - 1] == b'=')
                {
                    xml_depth += 1;
                    idx += rel + 1;
                } else {
                    idx += 1;
                }
            }
            b'=' if paren == 0
                && bracket == 0
                && brace == 0
                && xml_depth == 0
                && idx + 1 < bytes.len()
                && bytes[idx + 1] == b'>'
                && (idx == 0 || !matches!(bytes[idx - 1], b'=' | b'<' | b'!'))
                && (idx + 2 >= bytes.len() || bytes[idx + 2] != b'=') =>
            {
                let lhs = body[..idx].trim();
                let rhs = body[idx + 2..].trim();
                if lhs.is_empty() || rhs.is_empty() {
                    return None;
                }
                return Some((lhs.to_owned(), rhs.to_owned()));
            }
            _ => idx += 1,
        }
    }
    None
}

#[derive(Clone)]
struct RuleRecordMeta {
    sentence_index: u32,
    file_index: u32,
    span: Span,
    label: Option<String>,
    bubble_kind: BubbleKind,
    is_otherwise: bool,
    global_attributes: RuleGlobalFlags,
    has_hash_fun: bool,
    kore_attributes: Attributes,
    all_path: bool,
}

fn build_opaque_bubble_record(
    sentence_index: u32,
    file_index: u32,
    bubble: &RuleBubble,
    label: Option<String>,
    kind: RuleKind,
    global_attributes: RuleGlobalFlags,
    kore_attributes: Attributes,
) -> RuleLoweringRecord {
    RuleLoweringRecord {
        sentence_index,
        file_index,
        span: bubble.span,
        label,
        bubble_kind: bubble.kind,
        kind,
        role: RuleRole::classify(kind, global_attributes),
        grammar_slot: 0,
        is_otherwise: global_attributes.is_owise(),
        head_symbol: None,
        global_attributes,
        has_hash_fun: contains_identifier_outside_strings(&bubble.raw_content, "#fun"),
        kore_attributes,
        body: LoweredBodyData::OpaqueAxiom {
            pattern: Pattern::Top {
                sort: Sort::concrete("SortKItem"),
            },
        },
        extra_decls: Vec::new(),
        extra_axioms: Vec::new(),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal side-condition lowering helper passing shared grammar/lexer caches"
)]
fn lower_optional_condition(
    raw: Option<&str>,
    enriched_var_sorts: &FxHashMap<String, String>,
    explicit_var_sorts: &FxHashMap<String, String>,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    hash_fun_state: &mut HashFunLoweringState,
) -> Result<Option<Pattern>, FrontendError> {
    let Some(cond_raw) = raw else {
        return Ok(None);
    };
    let (rewritten, placeholders) = desugar_hash_funs_in_expr(
        cond_raw,
        enriched_var_sorts,
        explicit_var_sorts,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        hash_fun_state,
    )?;
    let target = context.bool_sort.unwrap_or(context.rule_root_sort);
    let annotated = annotate_known_variables(&rewritten, enriched_var_sorts);
    let lowered = parse_and_lower_term(
        &annotated,
        target,
        grammar,
        lexer,
        context,
        cache,
        token_buf,
        wildcard_counter,
        None,
    )?;
    let pattern = if placeholders.is_empty() {
        lowered.pattern
    } else {
        substitute_pattern_placeholders(&lowered.pattern, &placeholders)
    };
    Ok(Some(pattern))
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs final RuleLoweringRecord with rule metadata, lowered patterns, and helper sentences"
)]
fn classify_and_build_record(
    meta: RuleRecordMeta,
    common_sort: Sort,
    lhs_pat: Pattern,
    rhs_pat: Pattern,
    req_pat: Option<Pattern>,
    ens_pat: Option<Pattern>,
    context: &LoweringContext,
    extra_decls: Vec<Sentence>,
    extra_axioms: Vec<Sentence>,
) -> RuleLoweringRecord {
    let (kind, head_symbol, body) = if meta.bubble_kind == BubbleKind::Claim {
        (
            RuleKind::Claim,
            None,
            LoweredBodyData::Claim {
                sort: common_sort,
                lhs: lhs_pat,
                rhs: rhs_pat,
                requires: req_pat,
                ensures: ens_pat,
                all_path: meta.all_path,
            },
        )
    } else if meta.global_attributes.is_macro() || meta.global_attributes.is_macro_rec() {
        (
            RuleKind::Macro,
            None,
            LoweredBodyData::Macro {
                sort: common_sort,
                lhs: lhs_pat,
                rhs: rhs_pat,
            },
        )
    } else if meta.global_attributes.is_initializer() {
        (
            RuleKind::Initializer,
            None,
            LoweredBodyData::Rewrite {
                sort: common_sort,
                lhs: lhs_pat,
                rhs: rhs_pat,
                requires: req_pat,
                ensures: ens_pat,
            },
        )
    } else if let Some(eq_parts) = try_extract_function_equation(
        &lhs_pat,
        &rhs_pat,
        req_pat.clone(),
        ens_pat.clone(),
        meta.global_attributes,
        context,
    ) {
        let head = eq_parts.head_symbol.clone();
        (
            RuleKind::FunctionEquation,
            Some(head),
            LoweredBodyData::FunctionEquation(eq_parts),
        )
    } else {
        (
            RuleKind::Rewrite,
            None,
            LoweredBodyData::Rewrite {
                sort: common_sort,
                lhs: lhs_pat,
                rhs: rhs_pat,
                requires: req_pat,
                ensures: ens_pat,
            },
        )
    };

    RuleLoweringRecord {
        sentence_index: meta.sentence_index,
        file_index: meta.file_index,
        span: meta.span,
        label: meta.label,
        bubble_kind: meta.bubble_kind,
        kind,
        role: RuleRole::classify(kind, meta.global_attributes),
        grammar_slot: 0,
        is_otherwise: meta.is_otherwise,
        head_symbol,
        global_attributes: meta.global_attributes,
        has_hash_fun: meta.has_hash_fun,
        kore_attributes: meta.kore_attributes,
        body,
        extra_decls,
        extra_axioms,
    }
}

fn try_extract_function_equation(
    lhs_pat: &Pattern,
    rhs_pat: &Pattern,
    requires: Option<Pattern>,
    ensures: Option<Pattern>,
    global_attributes: RuleGlobalFlags,
    context: &LoweringContext,
) -> Option<FunctionEquationParts> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = lhs_pat
    else {
        return None;
    };
    if symbol.as_str() == "Lblite" && sort_args.len() == 1 && args.len() == 3 {
        let res_sort = sort_args[0].clone();
        return Some(FunctionEquationParts {
            head_symbol: "Lblite".to_owned(),
            sort_args: vec![res_sort.clone()],
            arg_sorts: vec![
                Sort::concrete("SortBool"),
                res_sort.clone(),
                res_sort.clone(),
            ],
            result_sort: res_sort,
            arg_patterns: args.to_vec(),
            rhs: rhs_pat.clone(),
            requires,
            ensures,
            direct: global_attributes.is_simplification(),
        });
    }
    let info = context.symbols_by_kore_name.get(symbol.as_str())?;
    let is_eq = info.is_function
        || global_attributes.is_simplification()
        || global_attributes.is_anywhere();
    if !is_eq || args.len() != info.arg_sorts.len() {
        return None;
    }
    Some(FunctionEquationParts {
        head_symbol: info.kore_name.clone(),
        sort_args: sort_args.to_vec(),
        arg_sorts: info.arg_sorts.clone(),
        result_sort: info.result_sort.clone(),
        arg_patterns: args.to_vec(),
        rhs: rhs_pat.clone(),
        requires,
        ensures,
        direct: global_attributes.is_simplification(),
    })
}

pub(crate) fn build_competitors_by_head(
    records: &[RuleLoweringRecord],
) -> FxHashMap<String, Vec<usize>> {
    let mut map: FxHashMap<String, Vec<usize>> = FxHashMap::default();
    for (idx, record) in records.iter().enumerate() {
        if let Some(head) = record.owise_competitor_head() {
            map.entry(head.to_owned()).or_default().push(idx);
        }
    }
    map
}

impl RuleLoweringRecord {
    pub(crate) fn owise_competitor_head(&self) -> Option<&str> {
        if self.role.is_owise_competitor() {
            self.head_symbol.as_deref()
        } else {
            None
        }
    }

    pub(crate) fn owise_fallback_head(&self) -> Option<&str> {
        if self.kind == RuleKind::FunctionEquation && self.is_otherwise {
            self.head_symbol.as_deref()
        } else {
            None
        }
    }
}

pub(crate) fn build_owise_siblings_by_head(
    records: &[RuleLoweringRecord],
) -> FxHashMap<String, Vec<u32>> {
    let mut map: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for record in records {
        if record.kind == RuleKind::FunctionEquation
            && record.is_otherwise
            && let Some(head) = &record.head_symbol
        {
            map.entry(head.clone())
                .or_default()
                .push(record.sentence_index);
        }
    }
    map
}

pub(crate) fn emit_sentence_for_record(
    record_idx: usize,
    records: &[RuleLoweringRecord],
    competitors_by_head: &FxHashMap<String, Vec<usize>>,
) -> Sentence {
    emit_sentence_for_record_lookup(record_idx, |idx| &records[idx], competitors_by_head)
}

pub(crate) fn emit_sentence_for_record_lookup<'a, F>(
    record_idx: usize,
    get_record: F,
    competitors_by_head: &FxHashMap<String, Vec<usize>>,
) -> Sentence
where
    F: Fn(usize) -> &'a RuleLoweringRecord,
{
    let record = get_record(record_idx);
    let attrs = record.kore_attributes.clone();

    match &record.body {
        LoweredBodyData::FunctionEquation(eq) => emit_function_equation_sentence(
            eq,
            record.is_otherwise,
            attrs,
            &get_record,
            competitors_by_head,
        ),
        LoweredBodyData::Rewrite {
            sort,
            lhs,
            rhs,
            requires,
            ensures,
        } => {
            let req_pat = side_condition_pattern(requires.as_ref(), sort);
            let ens_pat = side_condition_pattern(ensures.as_ref(), sort);
            let pattern = Pattern::Rewrites {
                sort: sort.clone(),
                left: Box::new(Pattern::And {
                    sort: sort.clone(),
                    args: Box::new([lhs.clone(), req_pat]),
                }),
                right: Box::new(Pattern::And {
                    sort: sort.clone(),
                    args: Box::new([rhs.clone(), ens_pat]),
                }),
            };
            Sentence::Axiom {
                sort_vars: Box::new([]),
                pattern: Box::new(pattern),
                attributes: attrs,
            }
        }
        LoweredBodyData::Macro { sort, lhs, rhs } => {
            let r_sort = Sort::variable("R");
            let pattern = Pattern::Equals {
                operand_sort: Box::new(sort.clone()),
                result_sort: r_sort,
                left: Box::new(lhs.clone()),
                right: Box::new(rhs.clone()),
            };
            Sentence::Axiom {
                sort_vars: Box::new([Identifier::new("R")]),
                pattern: Box::new(pattern),
                attributes: attrs,
            }
        }
        LoweredBodyData::Claim {
            sort,
            lhs,
            rhs,
            requires,
            ensures,
            all_path,
        } => {
            let req_pat = side_condition_pattern(requires.as_ref(), sort);
            let ens_pat = side_condition_pattern(ensures.as_ref(), sort);
            let rhs_and = Pattern::And {
                sort: sort.clone(),
                args: Box::new([rhs.clone(), ens_pat]),
            };
            let reach_alias = if *all_path {
                "weakAlwaysFinally"
            } else {
                "weakExistsFinally"
            };
            let reach_rhs = Pattern::Application {
                symbol: Identifier::new(reach_alias),
                sort_args: Box::new([sort.clone()]),
                args: Box::new([rhs_and]),
            };
            let pattern = Pattern::Implies {
                sort: sort.clone(),
                left: Box::new(Pattern::And {
                    sort: sort.clone(),
                    args: Box::new([req_pat, lhs.clone()]),
                }),
                right: Box::new(reach_rhs),
            };
            Sentence::Claim {
                sort_vars: Box::new([]),
                pattern: Box::new(pattern),
                attributes: attrs,
            }
        }
        LoweredBodyData::OpaqueAxiom { pattern } => Sentence::Axiom {
            sort_vars: Box::new([]),
            pattern: Box::new(pattern.clone()),
            attributes: attrs,
        },
    }
}

fn emit_function_equation_sentence<'a, F>(
    eq: &FunctionEquationParts,
    is_otherwise: bool,
    attrs: Attributes,
    get_record: &F,
    competitors_by_head: &FxHashMap<String, Vec<usize>>,
) -> Sentence
where
    F: Fn(usize) -> &'a RuleLoweringRecord,
{
    let pred_sort = Sort::variable("R");
    let req_pat = side_condition_pattern(eq.requires.as_ref(), &pred_sort);
    let ens_pat = side_condition_pattern(eq.ensures.as_ref(), &eq.result_sort);

    let rhs_with_ensures = Pattern::And {
        sort: eq.result_sort.clone(),
        args: Box::new([eq.rhs.clone(), ens_pat]),
    };

    if eq.direct && !is_otherwise {
        let lhs_app = Pattern::Application {
            symbol: Identifier::new(eq.head_symbol.clone()),
            sort_args: eq.sort_args.clone().into_boxed_slice(),
            args: eq.arg_patterns.clone().into_boxed_slice(),
        };
        let pattern = Pattern::Implies {
            sort: pred_sort.clone(),
            left: Box::new(req_pat),
            right: Box::new(Pattern::Equals {
                operand_sort: Box::new(eq.result_sort.clone()),
                result_sort: pred_sort,
                left: Box::new(lhs_app),
                right: Box::new(rhs_with_ensures),
            }),
        };
        return Sentence::Axiom {
            sort_vars: Box::new([Identifier::new("R")]),
            pattern: Box::new(pattern),
            attributes: attrs,
        };
    }

    let param_vars: Vec<Variable> = eq
        .arg_sorts
        .iter()
        .enumerate()
        .map(|(i, sort)| Variable::element(format!("X{i}"), sort.clone()))
        .collect();

    let head_app = Pattern::Application {
        symbol: Identifier::new(eq.head_symbol.clone()),
        sort_args: eq.sort_args.clone().into_boxed_slice(),
        args: param_vars
            .iter()
            .map(|v| Pattern::ElementVariable {
                name: v.name.clone(),
                sort: v.sort.clone(),
            })
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    };

    let own_matches = build_argument_matches(&param_vars, &eq.arg_patterns, &eq.arg_sorts, &pred_sort);
    let own_premise = Pattern::And {
        sort: pred_sort.clone(),
        args: Box::new([req_pat, own_matches]),
    };

    let antecedent = if is_otherwise {
        let neg_competitors = build_owise_competitor_negation(
            eq,
            &param_vars,
            &pred_sort,
            get_record,
            competitors_by_head,
        );
        Pattern::And {
            sort: pred_sort.clone(),
            args: Box::new([neg_competitors, own_premise]),
        }
    } else {
        own_premise
    };

    let pattern = Pattern::Implies {
        sort: pred_sort.clone(),
        left: Box::new(antecedent),
        right: Box::new(Pattern::Equals {
            operand_sort: Box::new(eq.result_sort.clone()),
            result_sort: pred_sort,
            left: Box::new(head_app),
            right: Box::new(rhs_with_ensures),
        }),
    };

    Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(pattern),
        attributes: attrs,
    }
}

fn build_argument_matches(
    param_vars: &[Variable],
    arg_patterns: &[Pattern],
    arg_sorts: &[Sort],
    pred_sort: &Sort,
) -> Pattern {
    let mut matches = Pattern::Top {
        sort: pred_sort.clone(),
    };
    for ((var, pat), sort) in param_vars
        .iter()
        .zip(arg_patterns.iter())
        .zip(arg_sorts.iter())
        .rev()
    {
        let in_pat = Pattern::In {
            operand_sort: Box::new(sort.clone()),
            result_sort: pred_sort.clone(),
            left: Box::new(Pattern::ElementVariable {
                name: var.name.clone(),
                sort: var.sort.clone(),
            }),
            right: Box::new(pat.clone()),
        };
        matches = Pattern::And {
            sort: pred_sort.clone(),
            args: Box::new([in_pat, matches]),
        };
    }
    matches
}

fn build_owise_competitor_negation<'a, F>(
    owise_eq: &FunctionEquationParts,
    param_vars: &[Variable],
    pred_sort: &Sort,
    get_record: &F,
    competitors_by_head: &FxHashMap<String, Vec<usize>>,
) -> Pattern
where
    F: Fn(usize) -> &'a RuleLoweringRecord,
{
    let mut reserved: FxHashSet<String> = FxHashSet::default();
    for var in param_vars {
        reserved.insert(var.name.as_str().to_owned());
    }
    for pat in &owise_eq.arg_patterns {
        collect_free_var_names(pat, &mut reserved);
    }
    collect_free_var_names(&owise_eq.rhs, &mut reserved);
    if let Some(req) = &owise_eq.requires {
        collect_free_var_names(req, &mut reserved);
    }
    if let Some(ens) = &owise_eq.ensures {
        collect_free_var_names(ens, &mut reserved);
    }

    let mut competitor_terms = Vec::new();
    if let Some(indices) = competitors_by_head.get(&owise_eq.head_symbol) {
        for &comp_idx in indices {
            let LoweredBodyData::FunctionEquation(comp) = &get_record(comp_idx).body else {
                continue;
            };
            if comp.arg_sorts.len() != owise_eq.arg_sorts.len() {
                continue;
            }
            let mut rename_map: FxHashMap<String, Variable> = FxHashMap::default();
            let mut ordered_vars: Vec<Variable> = Vec::new();

            let refreshed_args: Vec<Pattern> = comp
                .arg_patterns
                .iter()
                .map(|p| refresh_pattern_vars(p, &mut reserved, &mut rename_map, &mut ordered_vars))
                .collect();
            let refreshed_req = comp.requires.as_ref().map(|r| {
                refresh_pattern_vars(r, &mut reserved, &mut rename_map, &mut ordered_vars)
            });

            let comp_req_pat = side_condition_pattern(refreshed_req.as_ref(), pred_sort);
            let comp_matches =
                build_argument_matches(param_vars, &refreshed_args, &owise_eq.arg_sorts, pred_sort);
            let mut candidate = Pattern::And {
                sort: pred_sort.clone(),
                args: Box::new([comp_req_pat, comp_matches]),
            };

            for var in ordered_vars.into_iter().rev() {
                candidate = Pattern::Exists {
                    sort: pred_sort.clone(),
                    variable: Box::new(var),
                    body: Box::new(candidate),
                };
            }
            competitor_terms.push(candidate);
        }
    }

    let mut disjunction = Pattern::Bottom {
        sort: pred_sort.clone(),
    };
    for comp_term in competitor_terms.into_iter().rev() {
        disjunction = Pattern::Or {
            sort: pred_sort.clone(),
            args: Box::new([comp_term, disjunction]),
        };
    }

    Pattern::Not {
        sort: pred_sort.clone(),
        arg: Box::new(disjunction),
    }
}

fn collect_free_var_names(pattern: &Pattern, out: &mut FxHashSet<String>) {
    let mut stack = vec![pattern];
    let mut children = Vec::new();
    while let Some(node) = stack.pop() {
        if let Pattern::ElementVariable { name, .. } = node {
            out.insert(name.as_str().to_owned());
        }
        children.clear();
        match node {
            Pattern::Application { args, .. }
            | Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => children.extend(args.iter()),
            Pattern::Not { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Next { arg, .. } => children.push(arg.as_ref()),
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => children.push(body.as_ref()),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. }
            | Pattern::Rewrites { left, right, .. } => {
                children.push(left.as_ref());
                children.push(right.as_ref());
            }
            Pattern::ElementVariable { .. }
            | Pattern::SetVariable { .. }
            | Pattern::StringLiteral(_)
            | Pattern::DomainValue { .. }
            | Pattern::Top { .. }
            | Pattern::Bottom { .. } => {}
        }
        for &child in children.iter().rev() {
            stack.push(child);
        }
    }
}

fn refresh_pattern_vars(
    pattern: &Pattern,
    reserved: &mut FxHashSet<String>,
    rename_map: &mut FxHashMap<String, Variable>,
    ordered_vars: &mut Vec<Variable>,
) -> Pattern {
    match pattern {
        Pattern::ElementVariable { name, sort } => {
            let refreshed = if let Some(existing) = rename_map.get(name.as_str()) {
                existing.clone()
            } else {
                let minted = mint_fresh_var_name(name.as_str(), reserved);
                let var = Variable::element(minted, sort.clone());
                rename_map.insert(name.as_str().to_owned(), var.clone());
                ordered_vars.push(var.clone());
                var
            };
            Pattern::ElementVariable {
                name: refreshed.name,
                sort: refreshed.sort,
            }
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: args
                .iter()
                .map(|a| refresh_pattern_vars(a, reserved, rename_map, ordered_vars))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::And { sort, args } => Pattern::And {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| refresh_pattern_vars(a, reserved, rename_map, ordered_vars))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::Or { sort, args } => Pattern::Or {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| refresh_pattern_vars(a, reserved, rename_map, ordered_vars))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        Pattern::Not { sort, arg } => Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(refresh_pattern_vars(arg, reserved, rename_map, ordered_vars)),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(refresh_pattern_vars(left, reserved, rename_map, ordered_vars)),
            right: Box::new(refresh_pattern_vars(right, reserved, rename_map, ordered_vars)),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(refresh_pattern_vars(left, reserved, rename_map, ordered_vars)),
            right: Box::new(refresh_pattern_vars(right, reserved, rename_map, ordered_vars)),
        },
        other => other.clone(),
    }
}

fn mint_fresh_var_name(base: &str, reserved: &mut FxHashSet<String>) -> String {
    let mut counter = 0_u32;
    loop {
        let candidate = format!("{base}{counter}");
        if reserved.insert(candidate.clone()) {
            return candidate;
        }
        counter += 1;
    }
}

fn side_condition_pattern(condition: Option<&Pattern>, result_sort: &Sort) -> Pattern {
    match condition {
        None => Pattern::Top {
            sort: result_sort.clone(),
        },
        Some(cond) => Pattern::Equals {
            operand_sort: Box::new(Sort::concrete("SortBool")),
            result_sort: result_sort.clone(),
            left: Box::new(cond.clone()),
            right: Box::new(Pattern::DomainValue {
                sort: Sort::concrete("SortBool"),
                value: "true".to_owned(),
            }),
        },
    }
}

fn build_kore_rule_attributes(bubble: &RuleBubble, label: Option<&str>) -> Attributes {
    let mut out = Vec::new();
    if let Some(lbl) = label {
        out.push(attr_string("label", lbl));
    }
    for attr in &bubble.attributes {
        if attr.key == "label" {
            continue;
        }
        let encoded_key = encode_attribute_key(&attr.key);
        match &attr.value {
            Some(val) => out.push(attr_string(&encoded_key, val)),
            None => out.push(attr_unit(&encoded_key)),
        }
    }
    Attributes(out)
}

struct LoweredTerm {
    sort_id: SortId,
    pattern: Pattern,
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal term lowering helper passing grammar, lexer, and reusable caches"
)]
fn parse_and_lower_term(
    text: &str,
    start_sort: SortId,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
    inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<LoweredTerm, FrontendError> {
    lexer.tokenize_into(text, cache, token_buf)?;
    let tree = parse_tokens_with_fallback(grammar, token_buf, text, start_sort)?;
    lower_tree_node(
        grammar,
        &tree,
        tree.root,
        token_buf,
        text,
        context,
        wildcard_counter,
        inferred_vars,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal RHS lowering helper passing grammar, lexer, and reusable caches"
)]
fn parse_and_lower_rhs(
    rhs_text: &str,
    preferred_sort: SortId,
    grammar: &Grammar,
    lexer: &Lexer,
    context: &LoweringContext,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
    wildcard_counter: &mut u32,
) -> Result<LoweredTerm, FrontendError> {
    lexer.tokenize_into(rhs_text, cache, token_buf)?;
    if let Ok(tree) = parse_tokens_with_fallback(grammar, token_buf, rhs_text, preferred_sort) {
        return lower_tree_node(
            grammar,
            &tree,
            tree.root,
            token_buf,
            rhs_text,
            context,
            wildcard_counter,
            None,
        );
    }
    let tree = match parse_tokens_with_fallback(grammar, token_buf, rhs_text, context.rule_root_sort)
    {
        Ok(tree) => tree,
        Err(root_err) => {
            if let Some(kitem_sort) = grammar.sort_dag.get("KItem")
                && kitem_sort != preferred_sort
                && let Ok(tree) = parse_tokens_with_fallback(grammar, token_buf, rhs_text, kitem_sort)
            {
                tree
            } else {
                return Err(root_err);
            }
        }
    };
    lower_tree_node(
        grammar,
        &tree,
        tree.root,
        token_buf,
        rhs_text,
        context,
        wildcard_counter,
        None,
    )
}

fn compact_snippet(text: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut prev_ws = false;
    let mut chars = 0_usize;
    for ch in text.trim().chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                chars += 1;
                prev_ws = true;
            }
        } else {
            out.push(ch);
            chars += 1;
            prev_ws = false;
        }
        if chars >= max_chars {
            out.push_str("...");
            break;
        }
    }
    out
}

fn format_rule_sort_mismatch(
    meta: &RuleRecordMeta,
    raw_lhs: &str,
    raw_rhs: &str,
    lhs_sort: &str,
    rhs_sort: &str,
    context: &LoweringContext,
) -> String {
    let kind_word = match meta.bubble_kind {
        BubbleKind::Claim => "claim",
        _ => "rule",
    };
    let rule_name = match &meta.label {
        Some(label) => format!("{kind_word} [{label}]"),
        None => kind_word.to_owned(),
    };
    let loc = context
        .source_locations
        .get(meta.file_index as usize)
        .map(|tbl| format!(" ({})", tbl.format_location(meta.span.start)))
        .unwrap_or_default();
    let lhs_snippet = compact_snippet(raw_lhs, 80);
    let rhs_snippet = compact_snippet(raw_rhs, 80);
    format!(
        "sort mismatch in {rule_name}{loc}: LHS `{lhs_snippet}` has sort `{lhs_sort}`, \
         but RHS `{rhs_snippet}` has incompatible sort `{rhs_sort}` (not a subsort of `{lhs_sort}`)"
    )
}

fn align_rewrite_sorts(
    lhs: LoweredTerm,
    rhs: LoweredTerm,
    grammar: &Grammar,
    meta: &RuleRecordMeta,
    raw_lhs: &str,
    raw_rhs: &str,
    context: &LoweringContext,
) -> Result<(SortId, Pattern, Pattern), FrontendError> {
    if lhs.sort_id == rhs.sort_id {
        return Ok((lhs.sort_id, lhs.pattern, rhs.pattern));
    }
    if grammar.sort_dag.is_subsort(rhs.sort_id, lhs.sort_id) {
        let injected_rhs = wrap_sort_injection(rhs.pattern, rhs.sort_id, lhs.sort_id, grammar);
        return Ok((lhs.sort_id, lhs.pattern, injected_rhs));
    }
    Err(FrontendError::Lowering(format_rule_sort_mismatch(
        meta,
        raw_lhs,
        raw_rhs,
        grammar.sort_dag.name(lhs.sort_id),
        grammar.sort_dag.name(rhs.sort_id),
        context,
    )))
}

fn wrap_sort_injection(
    pattern: Pattern,
    from: SortId,
    to: SortId,
    grammar: &Grammar,
) -> Pattern {
    if from == to {
        return pattern;
    }
    if grammar.sort_dag.name(to) == "K" {
        let as_kitem = if let Some(kitem_id) = grammar.sort_dag.get("KItem") {
            wrap_sort_injection(pattern, from, kitem_id, grammar)
        } else {
            let from_sort = encode_kore_sort(grammar.sort_dag.name(from));
            Pattern::Application {
                symbol: Identifier::new("inj"),
                sort_args: Box::new([from_sort, Sort::concrete("SortKItem")]),
                args: Box::new([pattern]),
            }
        };
        return Pattern::Application {
            symbol: Identifier::new("kseq"),
            sort_args: Box::new([]),
            args: Box::new([
                as_kitem,
                Pattern::Application {
                    symbol: Identifier::new("dotk"),
                    sort_args: Box::new([]),
                    args: Box::new([]),
                },
            ]),
        };
    }
    let to_sort = encode_kore_sort(grammar.sort_dag.name(to));
    // Collapse nested `inj{A, B}(inj{Inner, A}(x))` directly into `inj{Inner, B}(x)`.
    if let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = &pattern
        && symbol.as_str() == "inj"
        && sort_args.len() == 2
        && args.len() == 1
    {
        let inner_from = sort_args[0].clone();
        let inner_arg = args[0].clone();
        if inner_from == to_sort {
            return inner_arg;
        }
        return Pattern::Application {
            symbol: Identifier::new("inj"),
            sort_args: Box::new([inner_from, to_sort]),
            args: Box::new([inner_arg]),
        };
    }
    let from_sort = encode_kore_sort(grammar.sort_dag.name(from));
    Pattern::Application {
        symbol: Identifier::new("inj"),
        sort_args: Box::new([from_sort, to_sort]),
        args: Box::new([pattern]),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive parse-tree lowering helper carrying shared grammar and variable sort env"
)]
fn lower_tree_node(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    node_id: TreeNodeId,
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<LoweredTerm, FrontendError> {
    let TreeNodeKind::Apply {
        prod,
        sort,
        children,
    } = &tree.node(node_id).kind
    else {
        return Err(FrontendError::Lowering(
            "unexpected bare token at parse tree root".to_owned(),
        ));
    };

    let prod_def = &grammar.productions[prod.index()];

    if is_krewrite_production(grammar, *prod) {
        return Err(FrontendError::Lowering(format!(
            "nested `=>` rewrite of sort `{}` is not allowed in this position",
            grammar.sort_dag.name(*sort)
        )));
    }

    if prod_def.label.as_deref() == Some(RULE_ROOT_LABEL) && children.len() == 1 {
        let inner_id = strip_subsort_injections(grammar, tree, children[0]);
        return lower_tree_node(
            grammar, tree, inner_id, tokens, source, context, wildcard_counter, inferred_vars,
        );
    }

    if prod_def.flags.is_bracket()
        && let Some(child_id) = prod_def
            .items
            .iter()
            .enumerate()
            .find_map(|(i, it)| matches!(it, GrammarItem::NonTerminal(_)).then_some(children[i]))
    {
        return lower_tree_node(
            grammar, tree, child_id, tokens, source, context, wildcard_counter, inferred_vars,
        );
    }

    if prod_def.flags.is_subsort_injection() && children.len() == 1 {
        let inner_id = strip_subsort_injections(grammar, tree, children[0]);
        let inner = lower_tree_node(
            grammar, tree, inner_id, tokens, source, context, wildcard_counter, inferred_vars,
        )?;
        let wrapped = wrap_sort_injection(inner.pattern, inner.sort_id, *sort, grammar);
        return Ok(LoweredTerm {
            sort_id: *sort,
            pattern: wrapped,
        });
    }

    if let Some(special) = lower_special_production(
        grammar,
        tree,
        *prod,
        *sort,
        children,
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )? {
        return Ok(special);
    }

    let info = context.prod_symbols.get(prod).ok_or_else(|| {
        FrontendError::Lowering(format!(
            "missing KORE symbol for production `{}` of sort `{}`",
            prod_def.label.as_deref().unwrap_or("<anonymous>"),
            grammar.sort_dag.name(*sort)
        ))
    })?;

    let mut lowered_args = Vec::with_capacity(usize::from(prod_def.arity));
    for (idx, item) in prod_def.items.iter().enumerate() {
        if let GrammarItem::NonTerminal(expected_sort) = item {
            let arg = lower_tree_node(
                grammar,
                tree,
                children[idx],
                tokens,
                source,
                context,
                wildcard_counter,
                inferred_vars.as_deref_mut(),
            )?;
            let aligned = wrap_sort_injection(arg.pattern, arg.sort_id, *expected_sort, grammar);
            lowered_args.push(aligned);
        }
    }

    Ok(LoweredTerm {
        sort_id: info.result_sort_id,
        pattern: Pattern::Application {
            symbol: Identifier::new(info.kore_name.clone()),
            sort_args: info.sort_args.clone().into_boxed_slice(),
            args: lowered_args.into_boxed_slice(),
        },
    })
}

fn strip_subsort_injections(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    mut current: TreeNodeId,
) -> TreeNodeId {
    while let TreeNodeKind::Apply { prod, children, .. } = &tree.node(current).kind {
        if grammar.productions[prod.index()]
            .flags
            .is_subsort_injection()
            && children.len() == 1
        {
            current = children[0];
        } else {
            break;
        }
    }
    current
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches synthetic variable, cell, and token productions during parse-tree lowering"
)]
fn lower_special_production(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    prod: ProductionId,
    sort: SortId,
    children: &[TreeNodeId],
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<Option<LoweredTerm>, FrontendError> {
    if let Some(res) = lower_special_var_or_kseq(
        grammar,
        tree,
        prod,
        sort,
        children,
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )? {
        return Ok(Some(res));
    }
    if let Some(res) = lower_special_cell_or_ite(
        grammar,
        tree,
        prod,
        sort,
        children,
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )? {
        return Ok(Some(res));
    }
    if let Some(res) = lower_special_cast_or_backtick(
        grammar,
        tree,
        prod,
        sort,
        children,
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )? {
        return Ok(Some(res));
    }
    lower_special_list_or_token(
        grammar,
        tree,
        prod,
        sort,
        children,
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars,
    )
}

fn record_inferred_var_sort(
    vars: &mut FxHashMap<String, String>,
    raw_var: &str,
    sort_name: &str,
    grammar: &Grammar,
) {
    match vars.get_mut(raw_var) {
        None => {
            vars.insert(raw_var.to_owned(), sort_name.to_owned());
        }
        Some(existing) => {
            if let (Some(new_id), Some(old_id)) = (
                grammar.sort_dag.get(sort_name),
                grammar.sort_dag.get(existing.as_str()),
            ) && grammar.sort_dag.is_strict_subsort(new_id, old_id)
            {
                sort_name.clone_into(existing);
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers typed/untyped variable and K-sequence synthetic productions"
)]
fn lower_special_var_or_kseq(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    prod: ProductionId,
    sort: SortId,
    children: &[TreeNodeId],
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<Option<LoweredTerm>, FrontendError> {
    let prod_def = &grammar.productions[prod.index()];

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(target_sort_name) = lbl.strip_prefix(TYPED_VAR_LABEL_PREFIX)
        && children.len() == 1
        && let TreeNodeKind::Token { token_index, .. } = tree.node(children[0]).kind
    {
        let lexeme = tokens[token_index as usize].lexeme(source);
        let raw_var = lexeme
            .split_once(':')
            .map_or(lexeme, |(name, _)| name.trim());
        if let Some(vars) = inferred_vars.as_deref_mut()
            && raw_var != "_"
            && target_sort_name != RULE_ROOT_SORT
        {
            record_inferred_var_sort(vars, raw_var, target_sort_name, grammar);
        }
        let var_kore_name = encode_rule_variable(raw_var, wildcard_counter);
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::ElementVariable {
                name: Identifier::new(var_kore_name),
                sort: encode_kore_sort(target_sort_name),
            },
        }));
    }

    if prod_def.label.as_deref() == Some(UNTYPED_VAR_LABEL) && children.len() == 1 {
        let raw_var = extract_single_token_lexeme(tree, children[0], tokens, source)?;
        let sort_name = grammar.sort_dag.name(sort);
        if let Some(vars) = inferred_vars.as_deref_mut()
            && raw_var != "_"
            && sort_name != RULE_ROOT_SORT
        {
            record_inferred_var_sort(vars, raw_var, sort_name, grammar);
        }
        let var_kore_name = encode_rule_variable(raw_var, wildcard_counter);
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::ElementVariable {
                name: Identifier::new(var_kore_name),
                sort: encode_kore_sort(sort_name),
            },
        }));
    }

    if prod_def.label.as_deref() == Some("#EmptyK") {
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::Application {
                symbol: Identifier::new("dotk"),
                sort_args: Box::new([]),
                args: Box::new([]),
            },
        }));
    }

    if prod_def.label.as_deref() == Some("#KSequence") && children.len() == 3 {
        let lhs = lower_tree_node(
            grammar,
            tree,
            children[0],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars.as_deref_mut(),
        )?;
        let rhs = lower_tree_node(
            grammar,
            tree,
            children[2],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars,
        )?;
        let lhs_k = wrap_sort_injection(lhs.pattern, lhs.sort_id, sort, grammar);
        let rhs_k = wrap_sort_injection(rhs.pattern, rhs.sort_id, sort, grammar);
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: append_kseq_patterns(lhs_k, rhs_k),
        }));
    }

    Ok(None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers configuration container cells, leaf cells, and polymorphic `#if` terms"
)]
fn lower_special_cell_or_ite(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    prod: ProductionId,
    sort: SortId,
    children: &[TreeNodeId],
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<Option<LoweredTerm>, FrontendError> {
    let prod_def = &grammar.productions[prod.index()];

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(cell_name) = lbl.strip_prefix(CONTAINER_LABEL_PREFIX)
        && children.len() == 3
    {
        let mut present: FxHashMap<String, Pattern> = FxHashMap::default();
        collect_container_bag_children(
            grammar,
            tree,
            children[1],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars.as_deref_mut(),
            &mut present,
        )?;
        let cell_meta = context
            .config_tree
            .as_ref()
            .and_then(|t| t.cells_by_name.get(cell_name))
            .ok_or_else(|| {
                FrontendError::Lowering(format!(
                    "missing configuration metadata for container cell `<{cell_name}>`"
                ))
            })?;
        let mut ordered_args = Vec::with_capacity(cell_meta.children.len());
        for child_name in &cell_meta.children {
            if let Some(pat) = present.remove(child_name) {
                ordered_args.push(pat);
            } else {
                let id = *wildcard_counter;
                *wildcard_counter += 1;
                ordered_args.push(Pattern::ElementVariable {
                    name: Identifier::new(format!("Var'Unds'Gen{id}")),
                    sort: Sort::concrete(encode_sort_name(&cell_sort_name(child_name))),
                });
            }
        }
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(encode_symbol_name(&format!("<{cell_name}>"))),
                sort_args: Box::new([]),
                args: ordered_args.into_boxed_slice(),
            },
        }));
    }

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(cell_name) = lbl.strip_prefix(CELL_LABEL_PREFIX)
        && children.len() == 3
    {
        let inner = lower_tree_node(
            grammar, tree, children[1], tokens, source, context, wildcard_counter, inferred_vars,
        )?;
        let expected_sort_id = context
            .config_tree
            .as_ref()
            .and_then(|t| t.cells_by_name.get(cell_name))
            .and_then(|m| m.content_sort_name.as_deref())
            .and_then(|s| grammar.sort_dag.get(s))
            .or_else(|| grammar.sort_dag.get("KItem"));
        let inner_aligned = if let Some(target_id) = expected_sort_id {
            wrap_sort_injection(inner.pattern, inner.sort_id, target_id, grammar)
        } else {
            let from_sort = encode_kore_sort(grammar.sort_dag.name(inner.sort_id));
            Pattern::Application {
                symbol: Identifier::new("inj"),
                sort_args: Box::new([from_sort, Sort::concrete("SortKItem")]),
                args: Box::new([inner.pattern]),
            }
        };
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(encode_symbol_name(&format!("<{cell_name}>"))),
                sort_args: Box::new([]),
                args: Box::new([inner_aligned]),
            },
        }));
    }

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(target_sort_name) = lbl.strip_prefix(ITE_LABEL_PREFIX)
        && children.len() == 7
    {
        return lower_ite_production(
            target_sort_name,
            sort,
            children,
            grammar,
            tree,
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars,
        )
        .map(Some);
    }

    Ok(None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers `#token`, `{...}:>Sort`, exact casts, and backtick KLabel applications"
)]
fn lower_special_cast_or_backtick(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    prod: ProductionId,
    sort: SortId,
    children: &[TreeNodeId],
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<Option<LoweredTerm>, FrontendError> {
    let prod_def = &grammar.productions[prod.index()];

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(target_sort_name) = lbl.strip_prefix(HASH_TOKEN_LABEL_PREFIX)
        && children.len() == 1
        && let TreeNodeKind::Token { token_index, .. } = tree.node(children[0]).kind
    {
        let lexeme = tokens[token_index as usize].lexeme(source);
        let value = extract_hash_token_value(lexeme)?;
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::DomainValue {
                sort: encode_kore_sort(target_sort_name),
                value,
            },
        }));
    }

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(target_sort_name) = lbl.strip_prefix(PROJ_BRACE_LABEL_PREFIX)
        && children.len() == 4
    {
        let inner = lower_tree_node(
            grammar, tree, children[1], tokens, source, context, wildcard_counter, inferred_vars,
        )?;
        let k_arg = if let Some(k_id) = grammar.sort_dag.get("K") {
            wrap_sort_injection(inner.pattern, inner.sort_id, k_id, grammar)
        } else {
            inner.pattern
        };
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(encode_symbol_name(&format!("project:{target_sort_name}"))),
                sort_args: Box::new([]),
                args: Box::new([k_arg]),
            },
        }));
    }

    if let Some(lbl) = prod_def.label.as_deref()
        && lbl.starts_with(CAST_EXACT_LABEL_PREFIX)
        && children.len() == 2
    {
        let inner = lower_tree_node(
            grammar, tree, children[0], tokens, source, context, wildcard_counter, inferred_vars,
        )?;
        let aligned = wrap_sort_injection(inner.pattern, inner.sort_id, sort, grammar);
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: aligned,
        }));
    }

    if let Some(lbl) = prod_def.label.as_deref()
        && let Some(raw_label) = lbl.strip_prefix(BACKTICK_LABEL_PREFIX)
    {
        let mut lowered_args = Vec::with_capacity(usize::from(prod_def.arity));
        for (idx, item) in prod_def.items.iter().enumerate() {
            if let GrammarItem::NonTerminal(expected_sort) = item {
                let arg = lower_tree_node(
                    grammar,
                    tree,
                    children[idx],
                    tokens,
                    source,
                    context,
                    wildcard_counter,
                    inferred_vars.as_deref_mut(),
                )?;
                let aligned =
                    wrap_sort_injection(arg.pattern, arg.sort_id, *expected_sort, grammar);
                lowered_args.push(aligned);
            }
        }
        let sort_args = parse_param_inst_sort_args(&prod_def.attributes);
        return Ok(Some(LoweredTerm {
            sort_id: sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(encode_symbol_name(raw_label)),
                sort_args: sort_args.into_boxed_slice(),
                args: lowered_args.into_boxed_slice(),
            },
        }));
    }

    Ok(None)
}

fn lower_domain_token_term(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    sort: SortId,
    child: TreeNodeId,
    tokens: &[LexToken],
    source: &str,
) -> Result<LoweredTerm, FrontendError> {
    let lexeme = extract_single_token_lexeme(tree, child, tokens, source)?;
    let sort_name = grammar.sort_dag.name(sort);
    let value = if sort_name == "String"
        && lexeme.starts_with('"')
        && lexeme.ends_with('"')
        && lexeme.len() >= 2
    {
        unescape_k_string(&lexeme[1..lexeme.len() - 1])
    } else if sort_name == "Bytes"
        && lexeme.starts_with("b\"")
        && lexeme.ends_with('"')
        && lexeme.len() >= 3
    {
        unescape_k_string(&lexeme[2..lexeme.len() - 1])
    } else {
        lexeme.to_owned()
    };
    Ok(LoweredTerm {
        sort_id: sort,
        pattern: Pattern::DomainValue {
            sort: encode_kore_sort(sort_name),
            value,
        },
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers user-defined list cons/nil/single productions and domain tokens"
)]
fn lower_special_list_or_token(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    prod: ProductionId,
    sort: SortId,
    children: &[TreeNodeId],
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<Option<LoweredTerm>, FrontendError> {
    let prod_def = &grammar.productions[prod.index()];

    if (prod_def.flags.is_user_list_nil()
        || prod_def
            .label
            .as_deref()
            .is_some_and(|l| l.starts_with(LIST_NIL_LABEL_PREFIX)))
        && let Some(ul) = context.user_lists_by_sort.get(&sort)
    {
        return Ok(Some(LoweredTerm {
            sort_id: ul.list_sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(ul.nil_kore_name.clone()),
                sort_args: Box::new([]),
                args: Box::new([]),
            },
        }));
    }

    if prod_def.flags.is_user_list_single()
        && children.len() == 1
        && let Some(ul) = context.user_lists_by_sort.get(&sort)
    {
        let elem = lower_tree_node(
            grammar, tree, children[0], tokens, source, context, wildcard_counter, inferred_vars,
        )?;
        let aligned_elem = wrap_sort_injection(elem.pattern, elem.sort_id, ul.elem_sort, grammar);
        let nil_pat = Pattern::Application {
            symbol: Identifier::new(ul.nil_kore_name.clone()),
            sort_args: Box::new([]),
            args: Box::new([]),
        };
        return Ok(Some(LoweredTerm {
            sort_id: ul.list_sort,
            pattern: Pattern::Application {
                symbol: Identifier::new(ul.cons_kore_name.clone()),
                sort_args: Box::new([]),
                args: Box::new([aligned_elem, nil_pat]),
            },
        }));
    }

    if (prod_def.flags.is_user_list_cons()
        || prod_def
            .label
            .as_deref()
            .is_some_and(|l| l.starts_with(LIST_CONS_LABEL_PREFIX)))
        && let Some(ul) = context.user_lists_by_sort.get(&sort)
    {
        let mut nt_children: SmallVec<[TreeNodeId; 2]> = SmallVec::new();
        for (idx, item) in prod_def.items.iter().enumerate() {
            if matches!(item, GrammarItem::NonTerminal(_)) {
                nt_children.push(children[idx]);
            }
        }
        if nt_children.len() == 2 {
            let elem = lower_tree_node(
                grammar,
                tree,
                nt_children[0],
                tokens,
                source,
                context,
                wildcard_counter,
                inferred_vars.as_deref_mut(),
            )?;
            let tail = lower_tree_node(
                grammar,
                tree,
                nt_children[1],
                tokens,
                source,
                context,
                wildcard_counter,
                inferred_vars,
            )?;
            let aligned_elem = wrap_sort_injection(elem.pattern, elem.sort_id, ul.elem_sort, grammar);
            let aligned_tail = wrap_sort_injection(tail.pattern, tail.sort_id, ul.list_sort, grammar);
            return Ok(Some(LoweredTerm {
                sort_id: ul.list_sort,
                pattern: Pattern::Application {
                    symbol: Identifier::new(ul.cons_kore_name.clone()),
                    sort_args: Box::new([]),
                    args: Box::new([aligned_elem, aligned_tail]),
                },
            }));
        }
    }

    if prod_def.flags.is_token() && children.len() == 1 {
        return Ok(Some(lower_domain_token_term(
            grammar, tree, sort, children[0], tokens, source,
        )?));
    }

    Ok(None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "walks synthetic `$KCellBag_<cell>` subtrees to collect child cell patterns"
)]
fn collect_container_bag_children(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    node_id: TreeNodeId,
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
    out: &mut FxHashMap<String, Pattern>,
) -> Result<(), FrontendError> {
    let TreeNodeKind::Apply { prod, children, .. } = &tree.node(node_id).kind else {
        return Ok(());
    };
    let prod_def = &grammar.productions[prod.index()];
    let Some(lbl) = prod_def.label.as_deref() else {
        return Ok(());
    };
    if lbl.starts_with(CELLBAG_DOTS_PREFIX) {
        return Ok(());
    }
    if lbl.starts_with(CELLBAG_SEQ_PREFIX) && children.len() == 2 {
        collect_container_bag_children(
            grammar,
            tree,
            children[0],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars.as_deref_mut(),
            out,
        )?;
        collect_container_bag_children(
            grammar,
            tree,
            children[1],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars,
            out,
        )?;
        return Ok(());
    }
    if let Some(rest) = lbl.strip_prefix(CELLBAG_ITEM_PREFIX)
        && let Some((_, child_name)) = rest.split_once(':')
        && children.len() == 1
    {
        let lowered = lower_tree_node(
            grammar,
            tree,
            children[0],
            tokens,
            source,
            context,
            wildcard_counter,
            inferred_vars,
        )?;
        out.insert(child_name.to_owned(), lowered.pattern);
    }
    Ok(())
}

fn append_kseq_patterns(lhs: Pattern, rhs: Pattern) -> Pattern {
    if let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = &lhs
    {
        if symbol.as_str() == "dotk" && args.is_empty() {
            return rhs;
        }
        if symbol.as_str() == "kseq" && sort_args.is_empty() && args.len() == 2 {
            let head = args[0].clone();
            let tail = args[1].clone();
            return Pattern::Application {
                symbol: Identifier::new("kseq"),
                sort_args: Box::new([]),
                args: Box::new([head, append_kseq_patterns(tail, rhs)]),
            };
        }
    }
    Pattern::Application {
        symbol: Identifier::new("append"),
        sort_args: Box::new([]),
        args: Box::new([lhs, rhs]),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers polymorphic `#if ... #then ... #else ... #fi` (`KEQUAL.ite`) application"
)]
fn lower_ite_production(
    target_sort_name: &str,
    sort: SortId,
    children: &[TreeNodeId],
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    tokens: &[LexToken],
    source: &str,
    context: &LoweringContext,
    wildcard_counter: &mut u32,
    mut inferred_vars: Option<&mut FxHashMap<String, String>>,
) -> Result<LoweredTerm, FrontendError> {
    let cond = lower_tree_node(
        grammar,
        tree,
        children[1],
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )?;
    let then_branch = lower_tree_node(
        grammar,
        tree,
        children[3],
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars.as_deref_mut(),
    )?;
    let else_branch = lower_tree_node(
        grammar,
        tree,
        children[5],
        tokens,
        source,
        context,
        wildcard_counter,
        inferred_vars,
    )?;
    let aligned_cond = if let Some(bool_id) = context.bool_sort {
        wrap_sort_injection(cond.pattern, cond.sort_id, bool_id, grammar)
    } else {
        cond.pattern
    };
    let aligned_then = wrap_sort_injection(then_branch.pattern, then_branch.sort_id, sort, grammar);
    let aligned_else = wrap_sort_injection(else_branch.pattern, else_branch.sort_id, sort, grammar);
    let kore_sort = encode_kore_sort(target_sort_name);
    Ok(LoweredTerm {
        sort_id: sort,
        pattern: Pattern::Application {
            symbol: Identifier::new("Lblite"),
            sort_args: Box::new([kore_sort]),
            args: Box::new([aligned_cond, aligned_then, aligned_else]),
        },
    })
}

fn extract_single_token_lexeme<'a>(
    tree: &ParseTree<NoSpan>,
    node_id: TreeNodeId,
    tokens: &[LexToken],
    source: &'a str,
) -> Result<&'a str, FrontendError> {
    match &tree.node(node_id).kind {
        TreeNodeKind::Token { token_index, .. } => Ok(tokens[*token_index as usize].lexeme(source)),
        TreeNodeKind::Apply { children, .. } if children.len() == 1 => {
            extract_single_token_lexeme(tree, children[0], tokens, source)
        }
        TreeNodeKind::Apply { .. } => Err(FrontendError::Lowering(
            "expected token leaf inside token production".to_owned(),
        )),
    }
}

fn encode_rule_variable(raw: &str, wildcard_counter: &mut u32) -> String {
    if raw == "_" {
        let id = *wildcard_counter;
        *wildcard_counter += 1;
        return format!("Var'Unds'{id}");
    }
    encode_variable_name(raw)
}

/// Parses `tokens` into an SPPF forest and resolves ambiguity (preferring exact sorts over
/// subsort-injected untyped variables and collapsing duplicate subsort chains).
fn parse_tokens_with_fallback(
    grammar: &Grammar,
    tokens: &[LexToken],
    source: &str,
    start_sort: SortId,
) -> Result<ParseTree<NoSpan>, FrontendError> {
    let forest = parse_tokens_to_forest::<NoSpan>(grammar, tokens, source, start_sort)?;
    disambiguate_forest_exact_sort(grammar, &forest, start_sort, source)
}

#[derive(Clone, Copy)]
struct FallbackCandidate {
    tree_id: TreeNodeId,
    core_tree_id: TreeNodeId,
    effective_prod: Option<ProductionId>,
    pref_rank: i8,
    untyped_var_hops: u16,
    list_single_hops: u16,
    total_subsort_hops: u16,
    outer_subsort_hops: u16,
    bracket_hops: u16,
    inner_sort: SortId,
    readings: u32,
}

type FallbackClassKey = (Option<ProductionId>, i8, u16, u16, u16, u16, u16, SortId);

impl FallbackCandidate {
    const fn class_key(&self) -> FallbackClassKey {
        (
            self.effective_prod,
            self.pref_rank,
            self.untyped_var_hops,
            self.list_single_hops,
            self.total_subsort_hops,
            self.outer_subsort_hops,
            self.bracket_hops,
            self.inner_sort,
        )
    }
}

fn merge_fallback_classes(candidates: Vec<FallbackCandidate>) -> Vec<FallbackCandidate> {
    let mut merged: Vec<FallbackCandidate> = Vec::with_capacity(candidates.len());
    let mut slot_by_key: FxHashMap<FallbackClassKey, usize> = FxHashMap::default();
    for cand in candidates {
        if let Some(&slot) = slot_by_key.get(&cand.class_key()) {
            let kept = &mut merged[slot];
            kept.readings = kept.readings.saturating_add(cand.readings);
        } else {
            slot_by_key.insert(cand.class_key(), merged.len());
            merged.push(cand);
        }
    }
    merged
}

struct FallbackDisambiguator<'a> {
    grammar: &'a Grammar,
    forest: &'a ParseForest<NoSpan>,
    tree_nodes: Vec<TreeNode<NoSpan>>,
    memo: Vec<Option<Vec<FallbackCandidate>>>,
    visit_depth: Vec<u32>,
}

fn disambiguate_forest_exact_sort(
    grammar: &Grammar,
    forest: &ParseForest<NoSpan>,
    start_sort: SortId,
    source: &str,
) -> Result<ParseTree<NoSpan>, FrontendError> {
    let count = forest.nodes.len();
    let mut disamb = FallbackDisambiguator {
        grammar,
        forest,
        tree_nodes: Vec::with_capacity(count),
        memo: vec![None; count],
        visit_depth: vec![0; count],
    };
    let (mut candidates, _) = disamb.resolve(forest.root, 1);
    if candidates.len() > 1 {
        let min_list = candidates
            .iter()
            .map(|c| c.list_single_hops)
            .min()
            .unwrap_or(0);
        candidates.retain(|c| c.list_single_hops == min_list);
    }
    if candidates.len() > 1 {
        let min_var_hops = candidates
            .iter()
            .map(|c| c.untyped_var_hops)
            .min()
            .unwrap_or(0);
        candidates.retain(|c| c.untyped_var_hops == min_var_hops);
    }
    if candidates.len() > 1 {
        let min_subsort_hops = candidates
            .iter()
            .map(|c| c.total_subsort_hops)
            .min()
            .unwrap_or(0);
        candidates.retain(|c| c.total_subsort_hops == min_subsort_hops);
    }
    if candidates.len() > 1 {
        let first_inner = candidates[0].inner_sort;
        if candidates.iter().all(|c| c.inner_sort == first_inner) {
            let min_hops = candidates
                .iter()
                .map(|c| c.outer_subsort_hops)
                .min()
                .unwrap_or(0);
            candidates.retain(|c| c.outer_subsort_hops == min_hops);
        }
    }
    match candidates.as_slice() {
        [] => Err(FrontendError::Parse(format!(
            "parse rejected by priority or associativity constraints for sort `{}`",
            grammar.sort_dag.name(start_sort),
        ))),
        [only] if only.readings <= 1 => Ok(ParseTree {
            nodes: disamb.tree_nodes,
            root: only.tree_id,
        }),
        many => {
            let summaries: Vec<String> = many
                .iter()
                .map(|c| {
                    let mut out = String::new();
                    format_tree_debug(grammar, &disamb.tree_nodes, c.tree_id, &mut out);
                    out
                })
                .collect();
            Err(FrontendError::Parse(format!(
                "ambiguous parse for sort `{}`: {} readings survive for `{source}`:\n  [0] {}\n  [1] {}",
                grammar.sort_dag.name(start_sort),
                many.iter()
                    .fold(0_u32, |acc, cand| acc.saturating_add(cand.readings)),
                summaries.first().map_or("", String::as_str),
                summaries.get(1).map_or("", String::as_str),
            )))
        }
    }
}

fn format_tree_debug(
    grammar: &Grammar,
    nodes: &[TreeNode<NoSpan>],
    id: TreeNodeId,
    out: &mut String,
) {
    match &nodes[id.index()].kind {
        TreeNodeKind::Token { token_index, .. } => {
            let _ = write!(out, "tok#{token_index}");
        }
        TreeNodeKind::Apply { prod, children, .. } => {
            let p = &grammar.productions[prod.index()];
            let lhs = grammar.sort_dag.name(p.lhs);
            let lbl = p.label.as_deref().unwrap_or("<anon>");
            let _ = write!(out, "{lhs}:{lbl}(");
            for (i, &ch) in children.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                format_tree_debug(grammar, nodes, ch, out);
            }
            out.push(')');
        }
    }
}

impl FallbackDisambiguator<'_> {
    fn alloc_tree(&mut self, kind: TreeNodeKind) -> TreeNodeId {
        let id = TreeNodeId(u32::try_from(self.tree_nodes.len()).unwrap_or(u32::MAX));
        self.tree_nodes.push(TreeNode {
            kind,
            span: NoSpan,
        });
        id
    }

    fn resolve(&mut self, node_id: ParseNodeId, depth: u32) -> (Vec<FallbackCandidate>, u32) {
        if let Some(cached) = &self.memo[node_id.index()] {
            return (cached.clone(), u32::MAX);
        }
        let active_depth = self.visit_depth[node_id.index()];
        if active_depth != 0 {
            return (Vec::new(), active_depth);
        }
        self.visit_depth[node_id.index()] = depth;

        let (result, low_cycle) = match &self.forest.nodes[node_id.index()].kind {
            ParseNodeKind::Token {
                token_kind,
                token_index,
            } => {
                let tree_id = self.alloc_tree(TreeNodeKind::Token {
                    token_kind: *token_kind,
                    token_index: *token_index,
                });
                (
                    vec![FallbackCandidate {
                        tree_id,
                        core_tree_id: tree_id,
                        effective_prod: None,
                        pref_rank: 0,
                        untyped_var_hops: 0,
                        list_single_hops: 0,
                        total_subsort_hops: 0,
                        outer_subsort_hops: 0,
                        bracket_hops: 0,
                        inner_sort: SortId(0),
                        readings: 1,
                    }],
                    u32::MAX,
                )
            }
            ParseNodeKind::Symbol { sort, packed, .. } => self.resolve_symbol(*sort, packed, depth),
            ParseNodeKind::Intermediate { .. } => (Vec::new(), u32::MAX),
        };

        self.visit_depth[node_id.index()] = 0;
        if low_cycle >= depth {
            self.memo[node_id.index()] = Some(result.clone());
            (result, u32::MAX)
        } else {
            (result, low_cycle)
        }
    }

    fn resolve_symbol(
        &mut self,
        sort: SortId,
        derivations: &[PackedDerivation],
        depth: u32,
    ) -> (Vec<FallbackCandidate>, u32) {
        let mut candidates: Vec<FallbackCandidate> = Vec::new();
        let mut seen: FxHashSet<(ProductionId, SmallVec<[TreeNodeId; 4]>)> = FxHashSet::default();
        let mut min_cycle = u32::MAX;

        for deriv in derivations {
            let sequences = self.expand_derivation(*deriv);
            let prod_def = &self.grammar.productions[deriv.prod.index()];
            let is_bracket = prod_def.flags.is_bracket();

            for seq in sequences {
                if seq.len() != prod_def.items.len() {
                    continue;
                }
                let mut per_pos: SmallVec<[Vec<FallbackCandidate>; 4]> =
                    SmallVec::with_capacity(seq.len());
                let mut dead = false;

                for (item_idx, &child_id) in seq.iter().enumerate() {
                    let (resolved, child_cycle) = self.resolve(child_id, depth + 1);
                    min_cycle = min_cycle.min(child_cycle);
                    let filtered = self.filter_children(
                        deriv.prod,
                        is_bracket,
                        item_idx,
                        prod_def.items.len(),
                        resolved,
                    );
                    if filtered.is_empty() {
                        dead = true;
                        break;
                    }
                    per_pos.push(filtered);
                }
                if dead {
                    continue;
                }

                for combo in cartesian_fallback(&per_pos) {
                    self.push_candidate(sort, deriv.prod, &combo, &mut seen, &mut candidates);
                }
            }
        }

        let candidates = self.deduplicate_fallback_candidates(candidates);
        (candidates, min_cycle)
    }

    fn deduplicate_fallback_candidates(
        &self,
        mut candidates: Vec<FallbackCandidate>,
    ) -> Vec<FallbackCandidate> {
        if candidates.len() > 1
            && let Some(best_rank) = candidates.iter().map(|c| c.pref_rank).max()
        {
            candidates.retain(|c| c.pref_rank == best_rank);
        }
        if candidates.len() > 1
            && let Some(min_list) = candidates.iter().map(|c| c.list_single_hops).min()
        {
            candidates.retain(|c| c.list_single_hops == min_list);
        }
        if candidates.len() > 1
            && candidates.iter().any(|c| c.pref_rank == -1)
            && let Some(min_hops) = candidates.iter().map(|c| c.untyped_var_hops).min()
        {
            candidates.retain(|c| c.untyped_var_hops == min_hops);
        }
        if candidates.len() > 1
            && let Some(min_subsort) = candidates.iter().map(|c| c.total_subsort_hops).min()
        {
            candidates.retain(|c| c.total_subsort_hops == min_subsort);
        }
        if candidates.len() > 1 {
            let mut seen_token_sorts: SmallVec<[SortId; 4]> = SmallVec::new();
            candidates.retain(|c| {
                let token_sort = c.effective_prod.and_then(|p| {
                    let def = &self.grammar.productions[p.index()];
                    let is_plain_token = def.flags.is_token()
                        && !def
                            .label
                            .as_deref()
                            .is_some_and(|lbl| lbl.starts_with("$kvar"));
                    is_plain_token.then_some(def.lhs)
                });
                match token_sort {
                    Some(sort) if seen_token_sorts.contains(&sort) => false,
                    Some(sort) => {
                        seen_token_sorts.push(sort);
                        true
                    }
                    None => true,
                }
            });
        }
        if candidates.len() > 1 {
            let mut deduped: Vec<FallbackCandidate> = Vec::with_capacity(candidates.len());
            for cand in candidates {
                if let Some(existing) = deduped.iter_mut().find(|e| {
                    e.core_tree_id == cand.core_tree_id && e.effective_prod == cand.effective_prod
                }) {
                    if (cand.bracket_hops, cand.outer_subsort_hops)
                        < (existing.bracket_hops, existing.outer_subsort_hops)
                    {
                        *existing = cand;
                    }
                } else {
                    deduped.push(cand);
                }
            }
            candidates = deduped;
        }
        merge_fallback_classes(candidates)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "computes ambiguity disambiguation ranks across subsort, list, bracket, and token wrappers"
    )]
    fn push_candidate(
        &mut self,
        sort: SortId,
        prod: ProductionId,
        combo: &[FallbackCandidate],
        seen: &mut FxHashSet<(ProductionId, SmallVec<[TreeNodeId; 4]>)>,
        candidates: &mut Vec<FallbackCandidate>,
    ) {
        let child_ids: SmallVec<[TreeNodeId; 4]> = combo.iter().map(|c| c.tree_id).collect();
        if !seen.insert((prod, child_ids.clone())) {
            return;
        }
        let readings = combo
            .iter()
            .fold(1_u32, |acc, child| acc.saturating_mul(child.readings));

        let prod_def = &self.grammar.productions[prod.index()];
        let is_subsort = prod_def.flags.is_subsort_injection() && combo.len() == 1;
        let is_list_single = prod_def.flags.is_user_list_single() && combo.len() == 1;
        let is_list_cons = prod_def.flags.is_user_list_cons()
            || prod_def
                .label
                .as_deref()
                .is_some_and(|l| l.starts_with(LIST_CONS_LABEL_PREFIX));
        let is_list_cons_singleton = is_list_cons
            && !combo.is_empty()
            && combo.last().is_some_and(|tail| {
                tail.effective_prod.is_some_and(|p| {
                    let td = &self.grammar.productions[p.index()];
                    td.flags.is_user_list_nil()
                        || td
                            .label
                            .as_deref()
                            .is_some_and(|l| l.starts_with(".List{"))
                })
            });
        let is_singleton_list_wrap = is_list_single || is_list_cons_singleton;
        let is_root_wrap = prod_def.label.as_deref() == Some(RULE_ROOT_LABEL) && combo.len() == 1;
        let is_untyped_var = prod_def.label.as_deref() == Some(UNTYPED_VAR_LABEL);
        let bracket_inner = if prod_def.flags.is_bracket() {
            prod_def.items.iter().enumerate().find_map(|(idx, item)| {
                matches!(item, GrammarItem::NonTerminal(_)).then(|| combo[idx])
            })
        } else {
            None
        };

        let effective_prod = if is_subsort || is_root_wrap {
            combo[0].effective_prod
        } else if prod_def.flags.is_bracket() {
            None
        } else {
            Some(prod)
        };
        let is_user_regex_token = prod_def.flags.is_token()
            && !prod_def
                .label
                .as_deref()
                .is_some_and(|l| l.starts_with("$kvar"))
            && matches!(
                prod_def.items.as_slice(),
                [GrammarItem::Terminal(tid)]
                    if matches!(
                        self.grammar.tokens[tid.index()].pattern,
                        TokenPattern::Regex(_)
                    )
            );
        let pref_rank = if prod_def.flags.is_prefer() {
            1
        } else if is_user_regex_token {
            -2
        } else if prod_def.flags.is_avoid() {
            -1
        } else if is_subsort || is_root_wrap || is_singleton_list_wrap {
            combo[0].pref_rank
        } else if let Some(inner) = bracket_inner {
            inner.pref_rank
        } else {
            0
        };
        let untyped_var_hops = if is_untyped_var {
            0
        } else if (is_subsort || is_singleton_list_wrap) && combo[0].pref_rank == -1 {
            combo[0].untyped_var_hops.saturating_add(1)
        } else {
            combo
                .iter()
                .fold(0_u16, |acc, c| acc.saturating_add(c.untyped_var_hops))
        };

        let list_single_hops = if is_singleton_list_wrap {
            combo[0].list_single_hops.saturating_add(1)
        } else {
            combo
                .iter()
                .fold(0_u16, |acc, c| acc.saturating_add(c.list_single_hops))
        };
        let total_subsort_hops = if is_subsort {
            combo[0].total_subsort_hops.saturating_add(1)
        } else {
            combo
                .iter()
                .fold(0_u16, |acc, c| acc.saturating_add(c.total_subsort_hops))
        };

        let tree_id = self.alloc_tree(TreeNodeKind::Apply {
            prod,
            sort,
            children: child_ids,
        });
        let (core_tree_id, outer_subsort_hops, bracket_hops, inner_sort) =
            if is_subsort || is_root_wrap {
                (
                    combo[0].core_tree_id,
                    combo[0].outer_subsort_hops.saturating_add(1),
                    combo[0].bracket_hops,
                    combo[0].inner_sort,
                )
            } else if let Some(inner) = bracket_inner {
                (
                    inner.core_tree_id,
                    inner.outer_subsort_hops,
                    inner.bracket_hops.saturating_add(inner.outer_subsort_hops),
                    inner.inner_sort,
                )
            } else {
                (tree_id, 0, 0, sort)
            };

        candidates.push(FallbackCandidate {
            tree_id,
            core_tree_id,
            effective_prod,
            pref_rank,
            untyped_var_hops,
            list_single_hops,
            total_subsort_hops,
            outer_subsort_hops,
            bracket_hops,
            inner_sort,
            readings,
        });
    }

    fn filter_children(
        &self,
        parent: ProductionId,
        parent_is_bracket: bool,
        item_idx: usize,
        item_count: usize,
        resolved: Vec<FallbackCandidate>,
    ) -> Vec<FallbackCandidate> {
        if parent_is_bracket {
            return resolved;
        }
        let prod_def = &self.grammar.productions[parent.index()];
        if !matches!(prod_def.items[item_idx], GrammarItem::NonTerminal(_)) {
            return resolved;
        }
        let is_left_exposed = item_idx == 0;
        let is_right_exposed = item_idx + 1 == item_count;
        if !is_left_exposed && !is_right_exposed {
            return resolved;
        }
        let is_exact_cast = prod_def
            .label
            .as_deref()
            .is_some_and(|l| l.starts_with(CAST_EXACT_LABEL_PREFIX));
        resolved
            .into_iter()
            .filter(|cand| {
                let Some(child_prod) = cand.effective_prod else {
                    return true;
                };
                if is_exact_cast
                    && matches!(
                        self.grammar.productions[child_prod.index()].items.first(),
                        Some(GrammarItem::NonTerminal(_))
                    )
                {
                    return false;
                }
                if is_krewrite_production(self.grammar, child_prod) {
                    return false;
                }
                if self.grammar.is_priority_forbidden(parent, child_prod) {
                    return false;
                }
                if is_right_exposed && self.grammar.is_left_assoc_forbidden(parent, child_prod) {
                    return false;
                }
                if is_left_exposed && self.grammar.is_right_assoc_forbidden(parent, child_prod) {
                    return false;
                }
                true
            })
            .collect()
    }

    fn expand_derivation(&self, deriv: PackedDerivation) -> Vec<SmallVec<[ParseNodeId; 4]>> {
        match (deriv.left, deriv.right) {
            (None, None) => vec![SmallVec::new()],
            (None, Some(only)) => vec![SmallVec::from_elem(only, 1)],
            (Some(left), Some(right)) => {
                let mut results = Vec::new();
                for mut prefix in self.expand_prefix(left) {
                    prefix.push(right);
                    results.push(prefix);
                }
                results
            }
            (Some(left), None) => self.expand_prefix(left),
        }
    }

    fn expand_prefix(&self, node_id: ParseNodeId) -> Vec<SmallVec<[ParseNodeId; 4]>> {
        match &self.forest.nodes[node_id.index()].kind {
            ParseNodeKind::Intermediate { packed, .. } => {
                let mut results = Vec::new();
                for pair in packed {
                    for mut prefix in self.expand_prefix(pair.left) {
                        prefix.push(pair.right);
                        results.push(prefix);
                    }
                }
                results
            }
            ParseNodeKind::Token { .. } | ParseNodeKind::Symbol { .. } => {
                vec![SmallVec::from_elem(node_id, 1)]
            }
        }
    }
}

fn cartesian_fallback(
    per_pos: &[Vec<FallbackCandidate>],
) -> Vec<SmallVec<[FallbackCandidate; 4]>> {
    let mut combos: Vec<SmallVec<[FallbackCandidate; 4]>> = vec![SmallVec::new()];
    for options in per_pos {
        let mut next = Vec::with_capacity(combos.len() * options.len());
        for prefix in &combos {
            for &opt in options {
                let mut extended = prefix.clone();
                extended.push(opt);
                next.push(extended);
            }
        }
        combos = next;
    }
    combos
}

fn split_rewrite_body(body: &str) -> Result<(String, String), FrontendError> {
    let bytes = body.as_bytes();
    let mut in_string = false;
    let mut paren = 0_usize;
    let mut bracket = 0_usize;
    let mut brace = 0_usize;
    let mut xml_depth = 0_usize;
    let mut idx = 0_usize;

    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_string = true;
                idx += 1;
            }
            b'(' => {
                paren += 1;
                idx += 1;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                idx += 1;
            }
            b'[' => {
                bracket += 1;
                idx += 1;
            }
            b']' => {
                bracket = bracket.saturating_sub(1);
                idx += 1;
            }
            b'{' => {
                brace += 1;
                idx += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                idx += 1;
            }
            b'<' if idx + 1 < bytes.len() && bytes[idx + 1] == b'/' => {
                if let Some(rel) = bytes[idx..].iter().position(|&c| c == b'>') {
                    xml_depth = xml_depth.saturating_sub(1);
                    idx += rel + 1;
                } else {
                    idx += 1;
                }
            }
            b'<' if (idx == 0 || bytes[idx - 1] != b'<')
                && idx + 1 < bytes.len()
                && bytes[idx + 1].is_ascii_alphabetic() =>
            {
                if let Some(rel) = bytes[idx..].iter().position(|&c| c == b'>')
                    && !(rel >= 1 && bytes[idx + rel - 1] == b'=')
                {
                    xml_depth += 1;
                    idx += rel + 1;
                } else {
                    idx += 1;
                }
            }
            b'=' if paren == 0
                && bracket == 0
                && brace == 0
                && xml_depth == 0
                && idx + 1 < bytes.len()
                && bytes[idx + 1] == b'>'
                && (idx == 0 || !matches!(bytes[idx - 1], b'=' | b'<' | b'!'))
                && (idx + 2 >= bytes.len() || bytes[idx + 2] != b'=') =>
            {
                let lhs = body[..idx].trim();
                let rhs = body[idx + 2..].trim();
                if lhs.is_empty() || rhs.is_empty() {
                    return Err(FrontendError::Parse(format!(
                        "incomplete rewrite rule `{body}`"
                    )));
                }
                return Ok((lhs.to_owned(), rhs.to_owned()));
            }
            _ => idx += 1,
        }
    }

    // Support simple local rewrite inside a single cell/parenthesis (for example `<k> A => B </k>`).
    if let Some((lhs, rhs)) = expand_local_rewrite(body) {
        return Ok((lhs, rhs));
    }

    Err(FrontendError::Parse(format!(
        "expected `=>` rewrite arrow in rule body `{body}`"
    )))
}

fn expand_local_rewrite(body: &str) -> Option<(String, String)> {
    let bytes = body.as_bytes();
    let mut in_string = false;
    let mut idx = 0_usize;
    let mut arrow_pos = None;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx += 1;
            continue;
        }
        if b == b'='
            && idx + 1 < bytes.len()
            && bytes[idx + 1] == b'>'
            && (idx == 0 || !matches!(bytes[idx - 1], b'=' | b'<' | b'!'))
        {
            arrow_pos = Some(idx);
            break;
        }
        idx += 1;
    }
    let pos = arrow_pos?;
    // Find enclosing `<tag>` ... `</tag>` or `(` ... `)` around `pos`.
    let open_end = body[..pos].rfind('>').map(|p| p + 1)?;
    let close_start = body[pos + 2..].find("</").map(|rel| pos + 2 + rel)?;
    let prefix = &body[..open_end];
    let suffix = &body[close_start..];
    let local_lhs = body[open_end..pos].trim();
    let local_rhs = body[pos + 2..close_start].trim();
    if local_lhs.is_empty() || local_rhs.is_empty() {
        return None;
    }
    Some((
        format!("{prefix} {local_lhs} {suffix}"),
        format!("{prefix} {local_rhs} {suffix}"),
    ))
}

fn discover_declared_variable_sorts(
    slices: &[&str],
    context: &LoweringContext,
) -> Result<FxHashMap<String, String>, FrontendError> {
    let mut map: FxHashMap<String, String> = FxHashMap::default();
    for &slice in slices {
        let bytes = slice.as_bytes();
        let mut idx = 0_usize;
        let mut in_string = false;
        while idx < bytes.len() {
            let b = bytes[idx];
            if in_string {
                if b == b'\\' {
                    idx = (idx + 2).min(bytes.len());
                    continue;
                }
                if b == b'"' {
                    in_string = false;
                }
                idx += 1;
                continue;
            }
            if b == b'"' {
                in_string = true;
                idx += 1;
                continue;
            }
            if b == b'`' {
                idx += 1;
                while idx < bytes.len() && bytes[idx] != b'`' {
                    idx += 1;
                }
                if idx < bytes.len() {
                    idx += 1;
                }
                continue;
            }
            if let Some(after_body) = skip_hash_fun_body_at(slice, idx) {
                idx = after_body;
                continue;
            }
            if is_var_start(bytes, idx) && is_var_preceding_boundary(bytes, idx) {
                let start = idx;
                idx += 1;
                while idx < bytes.len() && is_var_tail(bytes[idx]) {
                    idx += 1;
                }
                let var_name = &slice[start..idx];
                let mut scan = idx;
                while scan < bytes.len() && matches!(bytes[scan], b' ' | b'\t') {
                    scan += 1;
                }
                if scan < bytes.len() && bytes[scan] == b':' {
                    scan += 1;
                    if scan < bytes.len() && bytes[scan] == b':' {
                        scan += 1;
                    }
                    while scan < bytes.len() && matches!(bytes[scan], b' ' | b'\t') {
                        scan += 1;
                    }
                    let sort_start = scan;
                    while scan < bytes.len() && is_sort_ident_char(bytes[scan]) {
                        scan += 1;
                    }
                    if scan < bytes.len() && bytes[scan] == b'{' {
                        let mut depth = 1_usize;
                        scan += 1;
                        while scan < bytes.len() && depth > 0 {
                            match bytes[scan] {
                                b'{' => depth += 1,
                                b'}' => depth -= 1,
                                _ => {}
                            }
                            scan += 1;
                        }
                    }
                    let raw_sort = &slice[sort_start..scan];
                    let resolved = resolve_synonym(&context.sort_synonyms, raw_sort);
                    if var_name != "_" && context.user_sorts.contains(resolved) {
                        if let Some(prev) = map.get(var_name)
                            && prev != resolved
                        {
                            return Err(FrontendError::Lowering(format!(
                                "variable `{var_name}` declared with conflicting sorts `{prev}` and `{resolved}`"
                            )));
                        }
                        map.insert(var_name.to_owned(), resolved.to_owned());
                    }
                    idx = scan;
                }
            } else {
                idx += 1;
            }
        }
    }
    Ok(map)
}

fn annotate_known_variables(text: &str, var_sorts: &FxHashMap<String, String>) -> String {
    if var_sorts.is_empty() {
        return text.to_owned();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len() + 16);
    let mut idx = 0_usize;
    let mut in_string = false;

    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' && idx + 1 < bytes.len() {
                out.push_str(&text[idx..idx + 2]);
                idx += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            let ch_len = text[idx..].chars().next().map_or(1, char::len_utf8);
            out.push_str(&text[idx..idx + ch_len]);
            idx += ch_len;
            continue;
        }
        if b == b'"' {
            in_string = true;
            out.push('"');
            idx += 1;
            continue;
        }
        if b == b'`' {
            let start = idx;
            idx += 1;
            while idx < bytes.len() && bytes[idx] != b'`' {
                idx += 1;
            }
            if idx < bytes.len() {
                idx += 1;
            }
            out.push_str(&text[start..idx]);
            continue;
        }

        if is_var_start(bytes, idx) && is_var_preceding_boundary(bytes, idx) {
            let start = idx;
            idx += 1;
            while idx < bytes.len() && is_var_tail(bytes[idx]) {
                idx += 1;
            }
            let word = &text[start..idx];
            let mut look = idx;
            while look < bytes.len() && matches!(bytes[look], b' ' | b'\t') {
                look += 1;
            }
            let already_typed = look < bytes.len() && matches!(bytes[look], b':' | b'(');
            if !already_typed && let Some(sort_name) = var_sorts.get(word) {
                out.push_str(word);
                out.push(':');
                out.push_str(sort_name);
            } else {
                out.push_str(word);
            }
        } else {
            let ch_len = text[idx..].chars().next().map_or(1, char::len_utf8);
            out.push_str(&text[idx..idx + ch_len]);
            idx += ch_len;
        }
    }
    out
}

fn is_var_start(bytes: &[u8], idx: usize) -> bool {
    let b = bytes[idx];
    if b.is_ascii_uppercase() {
        return true;
    }
    if matches!(b, b'!' | b'?' | b'_')
        && idx + 1 < bytes.len()
        && bytes[idx + 1].is_ascii_uppercase()
    {
        return true;
    }
    false
}

fn is_var_preceding_boundary(bytes: &[u8], idx: usize) -> bool {
    idx == 0
        || bytes[idx - 1].is_ascii_whitespace()
        || matches!(bytes[idx - 1], b'(' | b'[' | b'{' | b',' | b';')
}

const fn is_var_tail(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'')
}

const fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'#')
}

const fn is_sort_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'#' | b'_' | b'-')
}

pub(crate) fn contains_identifier_outside_strings(text: &str, needle: &str) -> bool {
    let bytes = text.as_bytes();
    let needle_bytes = needle.as_bytes();
    if needle_bytes.is_empty() || bytes.len() < needle_bytes.len() {
        return false;
    }
    let mut idx = 0_usize;
    let mut in_string = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx = (idx + 2).min(bytes.len());
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            idx += 1;
            continue;
        }
        if bytes[idx..].starts_with(b"//") {
            while idx < bytes.len() && bytes[idx] != b'\n' {
                idx += 1;
            }
            continue;
        }
        if bytes[idx..].starts_with(b"/*") {
            idx += 2;
            while idx + 1 < bytes.len() && !(bytes[idx] == b'*' && bytes[idx + 1] == b'/') {
                idx += 1;
            }
            idx = (idx + 2).min(bytes.len());
            continue;
        }
        if bytes[idx..].starts_with(needle_bytes) {
            let before_ok = idx == 0 || !is_ident_char(bytes[idx - 1]);
            let end = idx + needle_bytes.len();
            let after_ok = end >= bytes.len() || !is_ident_char(bytes[end]);
            if before_ok && after_ok {
                return true;
            }
        }
        idx += 1;
    }
    false
}

fn is_krewrite_production(grammar: &Grammar, prod: ProductionId) -> bool {
    grammar.productions[prod.index()]
        .label
        .as_deref()
        .is_some_and(|label| label.starts_with(KREWRITE_LABEL_PREFIX))
}

fn node_byte_span(
    tree: &ParseTree<NoSpan>,
    node: TreeNodeId,
    tokens: &[LexToken],
) -> Option<(usize, usize)> {
    let mut lo: Option<u32> = None;
    let mut hi: Option<u32> = None;
    let mut stack = vec![node];
    while let Some(id) = stack.pop() {
        match &tree.node(id).kind {
            TreeNodeKind::Token { token_index, .. } => {
                lo = Some(lo.map_or(*token_index, |v| v.min(*token_index)));
                hi = Some(hi.map_or(*token_index, |v| v.max(*token_index)));
            }
            TreeNodeKind::Apply { children, .. } => stack.extend(children.iter().copied()),
        }
    }
    let first = tokens.get(lo? as usize)?;
    let last = tokens.get(hi? as usize)?;
    Some((first.span.start as usize, last.span.end as usize))
}

type KRewriteSplice = (usize, usize, (usize, usize), (usize, usize));

fn collect_krewrite_splices(
    grammar: &Grammar,
    tree: &ParseTree<NoSpan>,
    tokens: &[LexToken],
) -> Result<Vec<KRewriteSplice>, FrontendError> {
    let mut splices = Vec::new();
    let mut stack = vec![tree.root];
    while let Some(id) = stack.pop() {
        let TreeNodeKind::Apply { prod, children, .. } = &tree.node(id).kind else {
            continue;
        };
        if !is_krewrite_production(grammar, *prod) {
            stack.extend(children.iter().copied());
            continue;
        }
        let (Some(&lhs_node), Some(&rhs_node)) = (children.first(), children.last()) else {
            return Err(FrontendError::Lowering("malformed `=>` rewrite node".to_owned()));
        };
        let spans = (
            node_byte_span(tree, id, tokens),
            node_byte_span(tree, lhs_node, tokens),
            node_byte_span(tree, rhs_node, tokens),
        );
        let (Some((start, end)), Some(lhs), Some(rhs)) = spans else {
            return Err(FrontendError::Lowering(
                "empty operand in nested `=>` rewrite".to_owned(),
            ));
        };
        splices.push((start, end, lhs, rhs));
    }
    splices.sort_unstable_by_key(|splice| splice.0);
    Ok(splices)
}

fn split_nested_rewrites(
    text: &str,
    start_sort: SortId,
    grammar: &Grammar,
    lexer: &Lexer,
    cache: &mut LexerCache,
    token_buf: &mut Vec<LexToken>,
) -> Result<Option<(String, String)>, FrontendError> {
    lexer.tokenize_into(text, cache, token_buf)?;
    let tree = parse_tokens_with_fallback(grammar, token_buf, text, start_sort)?;
    let splices = collect_krewrite_splices(grammar, &tree, token_buf)?;
    if splices.is_empty() {
        return Ok(None);
    }
    let mut lhs = String::with_capacity(text.len());
    let mut rhs = String::with_capacity(text.len());
    let mut cursor = 0_usize;
    for (start, end, (lhs_start, lhs_end), (rhs_start, rhs_end)) in splices {
        lhs.push_str(&text[cursor..start]);
        rhs.push_str(&text[cursor..start]);
        lhs.push_str(&text[lhs_start..lhs_end]);
        rhs.push_str(&text[rhs_start..rhs_end]);
        cursor = end;
    }
    lhs.push_str(&text[cursor..]);
    rhs.push_str(&text[cursor..]);
    Ok(Some((lhs, rhs)))
}

fn contains_rewrite_arrow(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut in_string = false;
    let mut idx = 0_usize;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_string {
            if b == b'\\' {
                idx += 2;
                continue;
            }
            in_string = b != b'"';
        } else if b == b'"' {
            in_string = true;
        } else if b == b'='
            && bytes.get(idx + 1) == Some(&b'>')
            && (idx == 0 || !matches!(bytes[idx - 1], b'=' | b'<' | b'!'))
        {
            return true;
        }
        idx += 1;
    }
    false
}

fn is_internal_sort_name(name: &str) -> bool {
    name == "#Layout" || name.starts_with('$')
}

fn is_synthetic_production_label(label: Option<&str>) -> bool {
    let Some(lbl) = label else {
        return false;
    };
    lbl.starts_with(TYPED_VAR_LABEL_PREFIX)
        || lbl == UNTYPED_VAR_LABEL
        || lbl == RULE_ROOT_LABEL
        || lbl == "$kvar_name"
        || lbl.starts_with(CELL_LABEL_PREFIX)
        || lbl.starts_with(ITE_LABEL_PREFIX)
        || lbl.starts_with(LIST_NIL_LABEL_PREFIX)
        || lbl.starts_with(LIST_CONS_LABEL_PREFIX)
        || lbl.starts_with(BACKTICK_LABEL_PREFIX)
        || lbl.starts_with(HASH_TOKEN_LABEL_PREFIX)
        || lbl.starts_with(CAST_EXACT_LABEL_PREFIX)
        || lbl.starts_with(PROJ_BRACE_LABEL_PREFIX)
        || lbl.starts_with(CONTAINER_LABEL_PREFIX)
        || lbl.starts_with(CELLBAG_ITEM_PREFIX)
        || lbl.starts_with(CELLBAG_DOTS_PREFIX)
        || lbl.starts_with(CELLBAG_SEQ_PREFIX)
        || lbl.starts_with(KREWRITE_LABEL_PREFIX)
        || lbl == "#EmptyK"
        || lbl == "#KSequence"
}

fn extract_hash_token_value(lexeme: &str) -> Result<String, FrontendError> {
    let bytes = lexeme.as_bytes();
    let Some(open_quote) = bytes.iter().position(|&b| b == b'"') else {
        return Err(FrontendError::Parse(format!(
            "malformed #token literal `{lexeme}`"
        )));
    };
    let mut idx = open_quote + 1;
    while idx < bytes.len() {
        if bytes[idx] == b'\\' {
            idx = (idx + 2).min(bytes.len());
            continue;
        }
        if bytes[idx] == b'"' {
            return Ok(unescape_k_string(&lexeme[open_quote + 1..idx]));
        }
        idx += 1;
    }
    Err(FrontendError::Parse(format!(
        "unterminated string in #token literal `{lexeme}`"
    )))
}

fn unescape_k_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('f') => out.push('\u{000C}'),
            Some('"') => out.push('"'),
            Some('\\') | None => out.push('\\'),
            Some('x') => {
                let mut hex = String::with_capacity(2);
                for _ in 0..2 {
                    if let Some(h) = chars.next() {
                        hex.push(h);
                    }
                }
                if let Ok(v) = u32::from_str_radix(&hex, 16)
                    && let Some(c) = char::from_u32(v)
                {
                    out.push(c);
                }
            }
            Some('u') => {
                let mut hex = String::with_capacity(4);
                for _ in 0..4 {
                    if let Some(h) = chars.next() {
                        hex.push(h);
                    }
                }
                if let Ok(v) = u32::from_str_radix(&hex, 16)
                    && let Some(c) = char::from_u32(v)
                {
                    out.push(c);
                }
            }
            Some('U') => {
                let mut hex = String::with_capacity(8);
                for _ in 0..8 {
                    if let Some(h) = chars.next() {
                        hex.push(h);
                    }
                }
                if let Ok(v) = u32::from_str_radix(&hex, 16)
                    && let Some(c) = char::from_u32(v)
                {
                    out.push(c);
                }
            }
            Some(other) => out.push(other),
        }
    }
    out
}

fn cell_sort_name(cell_name: &str) -> String {
    let mut out = String::with_capacity(cell_name.len() + 4);
    let mut chars = cell_name.chars();
    if let Some(first) = chars.next() {
        for upper in first.to_uppercase() {
            out.push(upper);
        }
        out.push_str(chars.as_str());
    }
    out.push_str("Cell");
    out
}

fn has_outer_attr(attrs: &[OuterAttribute], key: &str) -> bool {
    attrs.iter().any(|a| a.key == key)
}

fn extract_outer_attr<'a>(attrs: &'a [OuterAttribute], key: &str) -> Option<&'a str> {
    attrs
        .iter()
        .find(|a| a.key == key)
        .and_then(|a| a.value.as_deref())
}

fn append_extra_outer_attrs(out: &mut Vec<Pattern>, attrs: &[OuterAttribute]) {
    for attr in attrs {
        if attr.key == "hook" {
            continue;
        }
        let encoded_key = encode_attribute_key(&attr.key);
        match &attr.value {
            Some(val)
                if matches!(
                    attr.key.as_str(),
                    "unit" | "element" | "concat" | "update"
                ) =>
            {
                out.push(attr_symbol(&encoded_key, &encode_symbol_name(val)));
            }
            Some(val) => out.push(attr_string(&encoded_key, val)),
            None => out.push(attr_unit(&encoded_key)),
        }
    }
}

fn attr_unit(name: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([]),
    }
}

fn attr_symbol(name: &str, sym: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([Pattern::Application {
            symbol: Identifier::new(sym),
            sort_args: Box::new([]),
            args: Box::new([]),
        }]),
    }
}

fn attr_string(name: &str, value: &str) -> Pattern {
    Pattern::Application {
        symbol: Identifier::new(name),
        sort_args: Box::new([]),
        args: Box::new([Pattern::StringLiteral(value.to_owned())]),
    }
}

fn escape_regex_literal(literal: &str) -> String {
    let mut escaped = String::with_capacity(literal.len() + 4);
    for ch in literal.chars() {
        if matches!(
            ch,
            '\\' | '.'
                | '+'
                | '*'
                | '?'
                | '('
                | ')'
                | '|'
                | '['
                | ']'
                | '{'
                | '}'
                | '^'
                | '$'
                | '-'
                | '&'
                | '~'
                | '#'
        ) {
            escaped.push('\\');
        }
        escaped.push(ch);
    }
    escaped
}

const KORE_KEYWORDS: [&str; 11] = [
    "module",
    "endmodule",
    "import",
    "sort",
    "hooked-sort",
    "symbol",
    "hooked-symbol",
    "axiom",
    "claim",
    "alias",
    "where",
];

fn kore_mnemonic(unit: u16) -> Option<&'static str> {
    match unit {
        0x20 => Some("Spce"),
        0x21 => Some("Bang"),
        0x22 => Some("Quot"),
        0x23 => Some("Hash"),
        0x24 => Some("Dolr"),
        0x25 => Some("Perc"),
        0x26 => Some("And-"),
        0x27 => Some("Apos"),
        0x28 => Some("LPar"),
        0x29 => Some("RPar"),
        0x2a => Some("Star"),
        0x2b => Some("Plus"),
        0x2c => Some("Comm"),
        0x2e => Some("Stop"),
        0x2f => Some("Slsh"),
        0x3a => Some("Coln"),
        0x3b => Some("SCln"),
        0x3c => Some("-LT-"),
        0x3d => Some("Eqls"),
        0x3e => Some("-GT-"),
        0x3f => Some("Ques"),
        0x40 => Some("-AT-"),
        0x5b => Some("LSqB"),
        0x5c => Some("Bash"),
        0x5d => Some("RSqB"),
        0x5e => Some("Xor-"),
        0x5f => Some("Unds"),
        0x60 => Some("BQuo"),
        0x7b => Some("LBra"),
        0x7c => Some("Pipe"),
        0x7d => Some("RBra"),
        0x7e => Some("Tild"),
        _ => None,
    }
}

/// Encodes an arbitrary K identifier using Reference-K's KORE identifier encoding.
#[must_use]
pub fn encode_kore_ident(name: &str) -> String {
    if KORE_KEYWORDS.contains(&name) {
        return format!("{name}'Kywd'");
    }
    let mut encoded = String::with_capacity(name.len());
    let mut in_ident = true;
    for unit in name.encode_utf16() {
        let is_plain = u8::try_from(unit).is_ok_and(|b| b.is_ascii_alphanumeric() || b == b'-');
        if is_plain {
            if !in_ident {
                encoded.push('\'');
                in_ident = true;
            }
            if let Some(ch) = char::from_u32(u32::from(unit)) {
                encoded.push(ch);
            }
        } else {
            if in_ident {
                encoded.push('\'');
                in_ident = false;
            }
            if let Some(code) = kore_mnemonic(unit) {
                encoded.push_str(code);
            } else {
                let _ = write!(encoded, "{unit:04x}");
            }
        }
    }
    if !in_ident {
        encoded.push('\'');
    }
    encoded
}

/// Encodes a K sort name as a Reference-K KORE sort identifier (`Sort...`).
#[must_use]
pub fn encode_sort_name(name: &str) -> String {
    format!("Sort{}", encode_kore_ident(name))
}

/// Encodes a K label as a Reference-K KORE symbol identifier (`Lbl...`).
#[must_use]
pub fn encode_symbol_name(label: &str) -> String {
    format!("Lbl{}", encode_kore_ident(label))
}

/// Encodes a K variable name as a Reference-K KORE element variable identifier (`Var...`).
#[must_use]
pub fn encode_variable_name(name: &str) -> String {
    format!("Var{}", encode_kore_ident(name))
}

fn encode_module_name(name: &str) -> String {
    let encoded = encode_kore_ident(name);
    if encoded.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) {
        encoded
    } else {
        format!("Mod{encoded}")
    }
}

fn encode_attribute_key(key: &str) -> String {
    let encoded = encode_kore_ident(key);
    if encoded.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) {
        encoded
    } else {
        format!("attr{encoded}")
    }
}

fn standard_kore_prelude_modules() -> Vec<Module> {
    vec![
        prelude_basic_k(),
        prelude_kseq(),
        prelude_inj(),
        prelude_k(),
    ]
}

fn prelude_basic_k() -> Module {
    Module {
        name: Identifier::new("BASIC-K"),
        sentences: vec![
            Sentence::SortDecl {
                name: Identifier::new("SortK"),
                sort_vars: Box::new([]),
                attributes: Attributes::new(),
            },
            Sentence::SortDecl {
                name: Identifier::new("SortKItem"),
                sort_vars: Box::new([]),
                attributes: Attributes::new(),
            },
        ],
        attributes: Attributes::new(),
    }
}

fn prelude_kseq_append_axiom(
    first_pat: Pattern,
    rhs_pat: Pattern,
    sort_k: &Sort,
    sort_r: &Sort,
) -> Sentence {
    Sentence::Axiom {
        sort_vars: Box::new([Identifier::new("R")]),
        pattern: Box::new(Pattern::Implies {
            sort: sort_r.clone(),
            left: Box::new(Pattern::And {
                sort: sort_r.clone(),
                args: Box::new([
                    Pattern::Top {
                        sort: sort_r.clone(),
                    },
                    Pattern::And {
                        sort: sort_r.clone(),
                        args: Box::new([
                            Pattern::In {
                                operand_sort: Box::new(sort_k.clone()),
                                result_sort: sort_r.clone(),
                                left: Box::new(Pattern::ElementVariable {
                                    name: Identifier::new("X0"),
                                    sort: sort_k.clone(),
                                }),
                                right: Box::new(first_pat),
                            },
                            Pattern::And {
                                sort: sort_r.clone(),
                                args: Box::new([
                                    Pattern::In {
                                        operand_sort: Box::new(sort_k.clone()),
                                        result_sort: sort_r.clone(),
                                        left: Box::new(Pattern::ElementVariable {
                                            name: Identifier::new("X1"),
                                            sort: sort_k.clone(),
                                        }),
                                        right: Box::new(Pattern::ElementVariable {
                                            name: Identifier::new("TAIL"),
                                            sort: sort_k.clone(),
                                        }),
                                    },
                                    Pattern::Top {
                                        sort: sort_r.clone(),
                                    },
                                ]),
                            },
                        ]),
                    },
                ]),
            }),
            right: Box::new(Pattern::Equals {
                operand_sort: Box::new(sort_k.clone()),
                result_sort: sort_r.clone(),
                left: Box::new(Pattern::Application {
                    symbol: Identifier::new("append"),
                    sort_args: Box::new([]),
                    args: Box::new([
                        Pattern::ElementVariable {
                            name: Identifier::new("X0"),
                            sort: sort_k.clone(),
                        },
                        Pattern::ElementVariable {
                            name: Identifier::new("X1"),
                            sort: sort_k.clone(),
                        },
                    ]),
                }),
                right: Box::new(Pattern::And {
                    sort: sort_k.clone(),
                    args: Box::new([
                        rhs_pat,
                        Pattern::Top {
                            sort: sort_k.clone(),
                        },
                    ]),
                }),
            }),
        }),
        attributes: Attributes::new(),
    }
}

fn prelude_kseq() -> Module {
    let sort_k = Sort::concrete("SortK");
    let sort_kitem = Sort::concrete("SortKItem");
    let sort_r = Sort::variable("R");
    let ctor_attrs = || {
        Attributes(vec![
            attr_unit("constructor"),
            attr_unit("functional"),
            attr_unit("injective"),
        ])
    };

    let append_dotk = prelude_kseq_append_axiom(
        Pattern::Application {
            symbol: Identifier::new("dotk"),
            sort_args: Box::new([]),
            args: Box::new([]),
        },
        Pattern::ElementVariable {
            name: Identifier::new("TAIL"),
            sort: sort_k.clone(),
        },
        &sort_k,
        &sort_r,
    );
    let append_kseq = prelude_kseq_append_axiom(
        Pattern::Application {
            symbol: Identifier::new("kseq"),
            sort_args: Box::new([]),
            args: Box::new([
                Pattern::ElementVariable {
                    name: Identifier::new("K"),
                    sort: sort_kitem.clone(),
                },
                Pattern::ElementVariable {
                    name: Identifier::new("KS"),
                    sort: sort_k.clone(),
                },
            ]),
        },
        Pattern::Application {
            symbol: Identifier::new("kseq"),
            sort_args: Box::new([]),
            args: Box::new([
                Pattern::ElementVariable {
                    name: Identifier::new("K"),
                    sort: sort_kitem.clone(),
                },
                Pattern::Application {
                    symbol: Identifier::new("append"),
                    sort_args: Box::new([]),
                    args: Box::new([
                        Pattern::ElementVariable {
                            name: Identifier::new("KS"),
                            sort: sort_k.clone(),
                        },
                        Pattern::ElementVariable {
                            name: Identifier::new("TAIL"),
                            sort: sort_k.clone(),
                        },
                    ]),
                },
            ]),
        },
        &sort_k,
        &sort_r,
    );

    Module {
        name: Identifier::new("KSEQ"),
        sentences: vec![
            Sentence::Import {
                module: Identifier::new("BASIC-K"),
                attributes: Attributes::new(),
            },
            Sentence::SymbolDecl {
                symbol: Identifier::new("kseq"),
                sort_vars: Box::new([]),
                arg_sorts: Box::new([sort_kitem, sort_k.clone()]),
                result_sort: sort_k.clone(),
                attributes: ctor_attrs(),
            },
            Sentence::SymbolDecl {
                symbol: Identifier::new("dotk"),
                sort_vars: Box::new([]),
                arg_sorts: Box::new([]),
                result_sort: sort_k.clone(),
                attributes: ctor_attrs(),
            },
            Sentence::SymbolDecl {
                symbol: Identifier::new("append"),
                sort_vars: Box::new([]),
                arg_sorts: Box::new([sort_k.clone(), sort_k.clone()]),
                result_sort: sort_k,
                attributes: Attributes(vec![attr_unit("function"), attr_unit("functional")]),
            },
            append_dotk,
            append_kseq,
        ],
        attributes: Attributes::new(),
    }
}

fn prelude_inj() -> Module {
    let first_sort = Sort::variable("S1");
    let mid_sort = Sort::variable("S2");
    let last_sort = Sort::variable("S3");
    let sort_r = Sort::variable("R");

    Module {
        name: Identifier::new("INJ"),
        sentences: vec![
            Sentence::SymbolDecl {
                symbol: Identifier::new("inj"),
                sort_vars: Box::new([Identifier::new("From"), Identifier::new("To")]),
                arg_sorts: Box::new([Sort::variable("From")]),
                result_sort: Sort::variable("To"),
                attributes: Attributes(vec![attr_unit("sortInjection")]),
            },
            Sentence::Axiom {
                sort_vars: Box::new([
                    Identifier::new("S1"),
                    Identifier::new("S2"),
                    Identifier::new("S3"),
                    Identifier::new("R"),
                ]),
                pattern: Box::new(Pattern::Equals {
                    operand_sort: Box::new(last_sort.clone()),
                    result_sort: sort_r,
                    left: Box::new(Pattern::Application {
                        symbol: Identifier::new("inj"),
                        sort_args: Box::new([mid_sort.clone(), last_sort.clone()]),
                        args: Box::new([Pattern::Application {
                            symbol: Identifier::new("inj"),
                            sort_args: Box::new([first_sort.clone(), mid_sort]),
                            args: Box::new([Pattern::ElementVariable {
                                name: Identifier::new("T"),
                                sort: first_sort.clone(),
                            }]),
                        }]),
                    }),
                    right: Box::new(Pattern::Application {
                        symbol: Identifier::new("inj"),
                        sort_args: Box::new([first_sort.clone(), last_sort]),
                        args: Box::new([Pattern::ElementVariable {
                            name: Identifier::new("T"),
                            sort: first_sort,
                        }]),
                    }),
                }),
                attributes: Attributes(vec![attr_unit("simplification")]),
            },
        ],
        attributes: Attributes::new(),
    }
}

fn prelude_k() -> Module {
    let reach_alias = |name: &str| {
        let sort_a = Sort::variable("A");
        let set_x = Pattern::SetVariable {
            name: Identifier::new("@X"),
            sort: sort_a.clone(),
        };
        Sentence::AliasDecl {
            alias: Identifier::new(name),
            sort_vars: Box::new([Identifier::new("A")]),
            arg_sorts: Box::new([sort_a.clone()]),
            result_sort: sort_a.clone(),
            left: Box::new(Pattern::Application {
                symbol: Identifier::new(name),
                sort_args: Box::new([sort_a]),
                args: Box::new([set_x.clone()]),
            }),
            right: Box::new(set_x),
            attributes: Attributes::new(),
        }
    };

    Module {
        name: Identifier::new("K"),
        sentences: vec![
            Sentence::Import {
                module: Identifier::new("KSEQ"),
                attributes: Attributes::new(),
            },
            Sentence::Import {
                module: Identifier::new("INJ"),
                attributes: Attributes::new(),
            },
            reach_alias("weakExistsFinally"),
            reach_alias("weakAlwaysFinally"),
            reach_alias("allPathGlobally"),
        ],
        attributes: Attributes::new(),
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use crate::bundle::NullTelemetrySink;
    use kayo_hooks::lookup_hook;
    use kayo_kore::{parse_definition, validate_definition};

    use super::{
        LoweredDefinition, RuleGlobalFlags, RuleKind, RuleRole, SourceFile, encode_kore_ident,
        encode_sort_name, encode_symbol_name, lower_modules_parallel,
        lower_modules_parallel_with_profile,
    };
    use crate::{CompileOptions, CompileProfile, FrontendError, KBackend};

    fn lower_single(
        file: &str,
        module: &str,
        text: &str,
        profile: CompileProfile,
    ) -> Result<LoweredDefinition, FrontendError> {
        lower_modules_parallel_with_profile(
            &[SourceFile::new(file, text)],
            &fail_closed_options(file, module),
            profile,
            &NullTelemetrySink,
        )
    }

    fn labelled_sentence_text(lowered: &LoweredDefinition, label: &str) -> Option<String> {
        lowered
            .lowered_sentences
            .iter()
            .find(|s| s.provenance.label.as_deref() == Some(label))
            .map(|s| s.sentence.to_kore_string())
    }

    #[test]
    fn kore_identifier_encoding_handles_operators_and_keywords() {
        assert_eq!(encode_sort_name("Int"), "SortInt");
        assert_eq!(encode_symbol_name("_+_"), "Lbl'UndsPlusUnds'");
        assert_eq!(encode_kore_ident("module"), "module'Kywd'");
    }

    fn fail_closed_options(main_file: &str, main_module: &str) -> CompileOptions {
        CompileOptions {
            main_file: PathBuf::from(main_file),
            main_module: main_module.to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        }
    }

    #[test]
    fn duplicate_module_declarations_fail_closed() {
        let first = SourceFile::new(
            "first.k",
            r#"
            module SHARED
              syntax Exp ::= "a" [klabel(a)]
            endmodule
            "#,
        );
        let second = SourceFile::new(
            "second.k",
            r#"
            requires "first.k"
            module SHARED
              syntax Exp ::= "b" [klabel(b)]
            endmodule
            module MAIN
              imports SHARED
            endmodule
            "#,
        );
        let err = lower_modules_parallel(
            &[first, second],
            &fail_closed_options("second.k", "MAIN"),
            &NullTelemetrySink,
        )
        .expect_err("a module name declared twice must be rejected")
        .to_string();
        assert!(
            err.contains("duplicate module `SHARED`"),
            "diagnostic must name the duplicated module: {err}"
        );
    }

    #[test]
    fn unresolvable_requires_fails_closed_for_in_memory_sources() {
        let src = SourceFile::new(
            "needs-missing.k",
            r#"
            requires "kayo-definitely-missing-dependency.k"
            module NEEDS-MISSING
              syntax Exp ::= "a" [klabel(a)]
            endmodule
            "#,
        );
        let err = lower_modules_parallel(
            &[src],
            &fail_closed_options("needs-missing.k", "NEEDS-MISSING"),
            &NullTelemetrySink,
        )
        .expect_err("a missing `requires` target must be rejected")
        .to_string();
        assert!(
            err.contains("kayo-definitely-missing-dependency.k") && err.contains("not found"),
            "diagnostic must name the missing file: {err}"
        );
    }

    #[test]
    fn lowers_multi_module_definition_with_hooks_and_owise_to_valid_kore() {
        let base = SourceFile::new(
            "base.k",
            r#"
            module BASE
              syntax Bool ::= "true" [token] | "false" [token]
              syntax Bool [hook(BOOL.Bool)]
              syntax Int ::= r"[0-9]+" [token]
              syntax Int [hook(INT.Int)]
              syntax Int ::= Int "+Int" Int [function, total, hook(INT.add), klabel(addInt), left]
              syntax Bool ::= Int "==Int" Int [function, total, hook(INT.eq), klabel(eqInt)]
            endmodule
            "#,
        );
        let lang = SourceFile::new(
            "lang.k",
            r#"
            requires "base.k"
            module LANG
              imports BASE
              syntax Val ::= Int | Bool
              syntax Exp ::= Val
                           | "(" Exp ")" [bracket]
                           | Exp "+" Exp [klabel(plus), left]
                           | "eval" "(" Exp ")" [function, klabel(eval)]
                           | "step" "(" Exp ")" [klabel(step)]

              rule [eval-int]: eval(I:Int) => I
              rule [eval-add]: eval(A:Int + B:Int) => A +Int B
              rule [eval-default]: eval(E:Exp) => 0 [owise]
              rule [step-zero]: step(A:Int + B:Int) => A +Int B requires A ==Int 0
            endmodule
            "#,
        );

        let options = CompileOptions {
            main_file: PathBuf::from("lang.k"),
            main_module: "LANG".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };

        let lowered = lower_modules_parallel(&[base, lang], &options, &NullTelemetrySink)
            .expect("multi-module definition lowers cleanly");

        validate_definition(&lowered.bundle.payload.definition)
            .expect("emitted KORE definition must pass validator");

        // Round-trip print -> parse matches structurally and by digest.
        let kore_text = lowered.bundle.payload.definition.to_kore_string();
        let reparsed = parse_definition(&kore_text).expect("printed KORE reparses cleanly");
        assert_eq!(reparsed, lowered.bundle.payload.definition);
        lowered
            .bundle
            .verify_roundtrip()
            .expect("compiled bundle verifies round-trip");

        // Verify hooked INT.add is recorded in used_hooks.
        let int_add = lookup_hook("INT.add").expect("INT.add hook exists").id;
        assert!(lowered.bundle.manifest.used_hooks.contains(&int_add));

        // Verify rule classifications and owise sibling tracking.
        assert_eq!(lowered.lowered_sentences.len(), 4);
        assert_eq!(lowered.lowered_sentences[0].kind, RuleKind::FunctionEquation);
        assert_eq!(lowered.lowered_sentences[1].kind, RuleKind::FunctionEquation);
        assert_eq!(lowered.lowered_sentences[2].kind, RuleKind::FunctionEquation);
        assert!(lowered.lowered_sentences[2].is_otherwise);
        assert_eq!(lowered.lowered_sentences[3].kind, RuleKind::Rewrite);

        let owise_list = lowered
            .owise_siblings_by_head
            .get("Lbleval")
            .expect("Lbleval owise index present");
        assert_eq!(owise_list, &[lowered.lowered_sentences[2].provenance.sentence_index]);

        // Verify [owise] sentence contains standard KORE negated competitor premise (`\not(\or(...))`).
        let owise_kore = lowered.lowered_sentences[2].sentence.to_kore_string();
        assert!(owise_kore.contains(r"\not{R}(\or{R}("));
    }

    #[test]
    fn compiles_minimal_definition_using_embedded_prelude_with_zero_user_prelude_files() {
        let user_src = SourceFile::new(
            "demo.k",
            r#"
            module DEMO-PRELUDE
              imports BOOL
              imports INT
              imports MAP
              imports SET
              imports LIST
              imports STRING

              syntax Exp ::= Int
                           | String
                           | "inc" "(" Int ")"        [function, klabel(demoInc)]
                           | "greet" "(" String ")"   [function, klabel(demoGreet)]

              rule [demo-inc]: inc(I:Int) => I +Int 1
              rule [demo-greet]: greet(S:String) => "hi " +String S
            endmodule
            "#,
        );

        let options = CompileOptions {
            main_file: PathBuf::from("demo.k"),
            main_module: "DEMO-PRELUDE".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };

        let lowered = lower_modules_parallel(&[user_src], &options, &NullTelemetrySink)
            .expect("minimal definition compiles using embedded prelude");

        validate_definition(&lowered.bundle.payload.definition)
            .expect("embedded-prelude KORE definition must pass validator");

        let mut printed = String::new();
        kayo_kore::print_definition(&lowered.bundle.payload.definition, &mut printed)
            .expect("print lowered definition");
        for (sort, element) in [
            ("Map", "Lbl'UndsPipe'-'-GT-Unds'"),
            ("List", "LblListItem"),
            ("Set", "LblSetItem"),
        ] {
            let decl = printed
                .lines()
                .find(|line| line.contains(&format!("hooked-sort Sort{sort}{{}} ")))
                .expect("collection sort declaration");
            for (role, symbol) in [
                ("concat", format!("Lbl'Unds'{sort}'Unds'")),
                ("element", element.to_owned()),
                ("unit", format!("Lbl'Stop'{sort}")),
            ] {
                assert_eq!(
                    decl.matches(&format!("{role}{{}}({symbol}{{}}())")).count(),
                    1,
                    "{decl}"
                );
            }
        }

        let int_add = lookup_hook("INT.add").expect("INT.add hook exists").id;
        let str_concat = lookup_hook("STRING.concat").expect("STRING.concat hook exists").id;
        let map_concat = lookup_hook("MAP.concat").expect("MAP.concat hook exists").id;
        let set_concat = lookup_hook("SET.concat").expect("SET.concat hook exists").id;
        let list_concat = lookup_hook("LIST.concat").expect("LIST.concat hook exists").id;
        let bool_and = lookup_hook("BOOL.and").expect("BOOL.and hook exists").id;

        assert!(lowered.bundle.manifest.used_hooks.contains(&int_add));
        assert!(lowered.bundle.manifest.used_hooks.contains(&str_concat));
        assert!(lowered.bundle.manifest.used_hooks.contains(&map_concat));
        assert!(lowered.bundle.manifest.used_hooks.contains(&set_concat));
        assert!(lowered.bundle.manifest.used_hooks.contains(&list_concat));
        assert!(lowered.bundle.manifest.used_hooks.contains(&bool_and));

        assert!(
            lowered
                .lowered_sentences
                .iter()
                .any(|s| s.provenance.label.as_deref() == Some("demo-inc"))
        );
        assert!(
            lowered
                .lowered_sentences
                .iter()
                .any(|s| s.provenance.label.as_deref() == Some("demo-greet"))
        );
    }

    #[test]
    fn lowers_user_lists_backticks_hash_token_casts_parametric_mint_and_config_cells() {
        let user_src = SourceFile::new(
            "features.k",
            r#"
            module FEATURES
              imports BOOL
              imports INT
              imports MAP
              imports LIST
              imports K-EQUAL
              imports MINT

              syntax Tag ::= r"[a-z]+" [token]
              syntax Tags ::= List{Tag, ","} [symbol(tagsCons)]
              syntax State ::= step(Int) | done(Int)

              configuration
                <top>
                  <k> step($PGM:Int) </k>
                  <mem> .Map </mem>
                  <out> .List </out>
                </top>

              syntax Bool ::= hasTag(Tags, Tag) [function, total, symbol(hasTag)]
              syntax Int  ::= readMem(Map, Tag) [function, symbol(readMem)]
              syntax MInt{8} ::= toByte(Int) [function, total, symbol(toByte)]
              syntax Bool ::= ltByte(MInt{8}, MInt{8}) [function, total, symbol(ltByte)]
              syntax Int  ::= extractDone(TopCell) [function, symbol(extractDone)]

              rule [nil-tag]: hasTag(.Tags, _) => false
              rule [cons-tag]: hasTag(`tagsCons`(H:Tag, T:Tags), X:Tag)
                => H ==K X orBool hasTag(T, X)
              rule [token-tag]: hasTag(T:Tags, #token("end", "Tag")) => false [owise]
              rule [proj-cast]: readMem(M:Map, K:Tag) => {M:Map [ K ]}:>Int
                requires isTag(K) andBool K in_keys(M::Map)
              rule [mint-conv]: toByte(I:Int) => Int2MInt(I)
              rule [mint-cmp]: ltByte(A, B) => A <sMInt B
              rule [cell-read]: extractDone(<top> <k> done(N:Int) </k> ... </top>) => N
              rule [cell-rw]: <k> step(N:Int) => done(N +Int 1) ... </k>
                              <mem> M:Map </mem>
                              <out> L => L ListItem(N) </out>
                requires N >=Int 0
            endmodule
            "#,
        );

        let options = CompileOptions {
            main_file: PathBuf::from("features.k"),
            main_module: "FEATURES".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };

        let lowered = lower_modules_parallel(&[user_src], &options, &NullTelemetrySink)
            .expect("all standard K features lower cleanly");
        validate_definition(&lowered.bundle.payload.definition)
            .expect("lowered feature definition must pass KORE validator");

        let kore_text = lowered.bundle.payload.definition.to_kore_string();
        assert!(kore_text.contains("LblinitGeneratedTopCell"));
        assert!(kore_text.contains("Lbl'Stop'List'LBraQuot'tagsCons'QuotRBra'"));
        assert!(kore_text.contains("LblInt2MInt'LParUndsRParUnds'MINT'Unds'MInt'Unds'Int{Sort8{}}"));
        assert!(kore_text.contains(r#"\dv{SortTag{}}("end")"#));
        assert!(kore_text.contains("Lblproject'Coln'Int"));
        assert!(kore_text.contains("LblisTag"));
    }

    #[test]
    fn emits_subsorts_config_box_symbol_kywd_and_preserves_rule_variable_sorts() {
        let src = SourceFile::new(
            "end2end-hygiene.k",
            r#"
requires "domains.md"

module END2END-HYGIENE
  imports DOMAINS

  syntax TokId ::= r"[A-Za-z][A-Za-z0-9]*" [token]
  syntax SymId ::= TokId

  configuration <top>
    <k> $PGM:SymId </k>
    <held> .K </held>
  </top>

  syntax KItem ::= "go" [symbol(go)]
  syntax Bool ::= checkHeld(K) [function, total, symbol(checkHeld)]
  rule checkHeld(_) => false

  rule <k> go => .K </k>
       <held> W </held>
    requires notBool checkHeld(W)

  syntax List ::= unseen(List, Set) [function, total, symbol(unseen)]
  rule unseen(.List, _) => .List
  rule unseen(ListItem(U) Us, Seen) => ListItem(U) unseen(Us, Seen SetItem(U))
    requires notBool U in Seen
  rule unseen(ListItem(U) Us, Seen) => unseen(Us, Seen)
    requires U in Seen
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("end2end-hygiene.k"),
            main_module: "END2END-HYGIENE".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let lowered = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect("lowering succeeds");
        let def = &lowered.bundle.payload.definition;
        validate_definition(def).expect("valid standard KORE");

        let mut printed = String::new();
        kayo_kore::print_definition(def, &mut printed).expect("print succeeds");
        assert!(
            printed.contains("topCellInitializer{}(LblinitGeneratedTopCell{}())"),
            "missing topCellInitializer definition attribute"
        );
        assert!(
            printed.contains("[subsort{SortTokId{}, SortSymId{}}()]"),
            "missing direct subsort axiom TokId < SymId"
        );
        assert!(
            printed.contains("[subsort{SortKConfigVar{}, SortKItem{}}()]"),
            "missing KConfigVar < KItem subsort axiom"
        );
        assert!(
            printed.contains("sort SortKConfigVar{} [")
                && printed
                    .lines()
                    .any(|line| line.contains("sort SortKConfigVar{}") && line.contains("hasDomainValues{}()") && line.contains("token{}()")),
            "SortKConfigVar must carry hasDomainValues and token attributes (Reference-K 7.1.337 parity)"
        );
        assert!(
            printed
                .lines()
                .any(|line| line.contains("sort SortTokId{}") && line.contains("hasDomainValues{}()")),
            "token sort SortTokId must carry hasDomainValues attribute"
        );
        assert!(
            !printed
                .lines()
                .any(|line| line.contains("hooked-sort SortSet{}") && line.contains("hasDomainValues{}()")),
            "collection sort SortSet must not carry hasDomainValues attribute"
        );
        assert!(
            !printed.contains("subsort{SortKItem{}, SortK{}}"),
            "must not emit invalid KItem < K subsort axiom"
        );
        assert!(
            printed.contains("symbol'Kywd'{}(\"#KConfigValue\")")
                && printed.contains("Lbl'Hash'unboxKConfigValue{}"),
            "missing #KConfigValue / #unboxKConfigValue"
        );
        assert!(
            !printed.contains(r#"\dv{SortTokId{}}("W")"#),
            "uppercase variable W must not be stolen by regex token sort TokId"
        );
        assert!(
            printed.contains(
                "LblnotBool'Unds'{}(LblSet'Coln'in{}(VarU:SortKItem{}, VarSeen:SortSet{}))"
            ),
            "KItem variable U must propagate to requires so `notBool U in Seen` parses as `notBool (U in Seen)`"
        );
    }

    #[test]
    fn configuration_auto_imports_map_without_explicit_import() {
        use kayo_kore::Sentence;

        let src = SourceFile::new(
            "minimal-config.k",
            r"
module MINIMAL-CONFIG
  configuration <T> <k> $PGM:Int </k> </T>
endmodule
",
        );
        let options = CompileOptions {
            main_file: PathBuf::from("minimal-config.k"),
            main_module: "MINIMAL-CONFIG".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };

        let workspace =
            crate::workspace::CompiledWorkspace::compile_from_sources(&[src], &options, &NullTelemetrySink)
                .expect("configuration without explicit `imports MAP` must compile");
        let def = workspace.definition();
        validate_definition(def).expect("emitted KORE definition must pass validator");

        let has_sort_map = def.modules.iter().any(|m| {
            m.sentences.iter().any(|s| {
                matches!(
                    s,
                    Sentence::HookedSortDecl { name, .. } | Sentence::SortDecl { name, .. }
                        if name.as_str() == "SortMap"
                )
            })
        });
        let has_map_lookup = def.modules.iter().any(|m| {
            m.sentences.iter().any(|s| {
                matches!(
                    s,
                    Sentence::HookedSymbolDecl { symbol, .. } | Sentence::SymbolDecl { symbol, .. }
                        if symbol.as_str() == "LblMap'Coln'lookup"
                )
            })
        });
        let has_map_element = def.modules.iter().any(|m| {
            m.sentences.iter().any(|s| {
                matches!(
                    s,
                    Sentence::HookedSymbolDecl { symbol, .. } | Sentence::SymbolDecl { symbol, .. }
                        if symbol.as_str() == "Lbl'UndsPipe'-'-GT-Unds'"
                )
            })
        });

        assert!(has_sort_map, "SortMap must be declared via implicit MAP import");
        assert!(
            has_map_lookup,
            "LblMap'Coln'lookup must be declared via implicit MAP import"
        );
        assert!(
            has_map_element,
            "Lbl'UndsPipe'-'-GT-Unds' must be declared via implicit MAP import"
        );
    }

    #[test]
    fn duplicate_symbol_declarations_fail_naming_both_productions() {
        let different_sig = SourceFile::new(
            "dup-sym-sig.k",
            r#"
requires "domains.md"

module MOD-A
  imports INT
  syntax A ::= "alpha" "(" Int ")" [symbol(foo)]
endmodule

module MOD-B
  imports STRING
  imports MOD-A
  syntax B ::= "beta" "(" String ")" [symbol(foo)]
endmodule
"#,
        );
        let opts_sig = CompileOptions {
            main_file: PathBuf::from("dup-sym-sig.k"),
            main_module: "MOD-B".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let err = lower_modules_parallel(&[different_sig], &opts_sig, &NullTelemetrySink)
            .expect_err("conflicting symbol(foo) signatures must fail")
            .to_string();
        assert!(err.contains("foo"), "error must name symbol: {err}");
        assert!(
            err.contains("MOD-A") && err.contains("MOD-B"),
            "error must name both modules: {err}"
        );
        assert!(
            err.contains("alpha") && err.contains("beta"),
            "error must name both productions' syntax: {err}"
        );

        let different_syntax = SourceFile::new(
            "dup-sym-shape.k",
            r#"
requires "domains.md"

module DUP-SHAPE
  imports INT
  syntax Exp ::= "first" "(" Int ")"  [symbol(foo)]
               | "second" "(" Int ")" [symbol(foo)]
endmodule
"#,
        );
        let opts_shape = CompileOptions {
            main_file: PathBuf::from("dup-sym-shape.k"),
            main_module: "DUP-SHAPE".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let err2 = lower_modules_parallel(&[different_syntax], &opts_shape, &NullTelemetrySink)
            .expect_err("same signature with different syntax sharing symbol(foo) must fail")
            .to_string();
        assert!(err2.contains("foo"), "error must name symbol: {err2}");
        assert!(
            err2.contains("first") && err2.contains("second"),
            "error must name both conflicting productions: {err2}"
        );
    }

    #[test]
    fn duplicate_klabel_declarations_fail_naming_both_productions() {
        let src = SourceFile::new(
            "dup-klabel.k",
            r#"
requires "domains.md"

module LEFT-MOD
  imports INT
  syntax Left ::= "leftOp" "(" Int ")" [klabel(bar)]
endmodule

module RIGHT-MOD
  imports INT
  imports LEFT-MOD
  syntax Right ::= "rightOp" "(" Int ")" [klabel(bar)]
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("dup-klabel.k"),
            main_module: "RIGHT-MOD".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let err = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect_err("duplicate klabel(bar) must fail")
            .to_string();
        assert!(err.contains("bar"), "error must name klabel: {err}");
        assert!(
            err.contains("LEFT-MOD") && err.contains("RIGHT-MOD"),
            "error must name both modules: {err}"
        );
        assert!(
            err.contains("leftOp") && err.contains("rightOp"),
            "error must name both productions: {err}"
        );
    }

    #[test]
    fn diamond_module_import_of_identical_production_succeeds() {
        let src = SourceFile::new(
            "diamond.k",
            r#"
requires "domains.md"

module BASE
  imports INT
  syntax Val ::= wrap(Int) [symbol(wrapVal)]
endmodule

module BRANCH-A
  imports BASE
  syntax Val ::= wrap(Int) [symbol(wrapVal)]
  syntax Val ::= "aVal" [symbol(aVal)]
endmodule

module BRANCH-B
  imports BASE
  syntax Val ::= "bVal" [symbol(bVal)]
endmodule

module TOP
  imports BRANCH-A
  imports BRANCH-B
  syntax Int ::= unwrap(Val) [function, symbol(unwrapVal)]
  rule unwrap(wrap(X:Int)) => X
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("diamond.k"),
            main_module: "TOP".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let lowered = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect("diamond import of identical production must succeed");
        validate_definition(&lowered.bundle.payload.definition)
            .expect("emitted KORE definition must validate");
    }

    #[test]
    fn hash_fun_simple_nested_multi_clause_and_side_condition_lower_to_valid_kore() {
        let src = SourceFile::new(
            "hash-fun.k",
            r#"
requires "domains.md"

module HASH-FUN-TEST
  imports DOMAINS

  syntax Box ::= box(Int) [symbol(box)]
               | "empty"  [symbol(emptyBox)]
  syntax Pair ::= pair(Int, String) [symbol(mkPair)]
  syntax Int ::= addOne(Int) [function, symbol(addOne)]
               | nestedCapture(Int, Pair, Box) [function, symbol(nestedCapture)]
               | multiClause(Int) [function, symbol(multiClause)]
               | guarded(Int, Box) [function, symbol(guarded)]

  rule addOne(X:Int) => #fun(Y:Int => Y +Int 1)(X)

  rule nestedCapture(K:Int, P:Pair, B:Box)
    => #if #fun(pair(A:Int, S:String)
                => A >Int K andBool lengthString(S) >Int 0
                   andBool #fun(box(N:Int) => N ==Int A +Int K)(B))(P)
       #then 1
       #else 0 #fi

  rule multiClause(X:Int)
    => #fun(0 => 100 | N:Int => N +Int 1)(X)

  rule guarded(X:Int, B:Box) => X
    requires #fun(box(N:Int) => N <Int X)(B)
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("hash-fun.k"),
            main_module: "HASH-FUN-TEST".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let lowered = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect("#fun rules must lower cleanly");
        let def = &lowered.bundle.payload.definition;
        validate_definition(def).expect("lowered #fun KORE must pass validator");

        let mut printed = String::new();
        kayo_kore::print_definition(def, &mut printed).expect("print succeeds");
        assert!(
            printed.contains("Lbl'Hash'fun'Unds'"),
            "expected helper #fun symbols in KORE output"
        );
        // Verify nested outer #fun captured outer K and B, and inner #fun captured A and K.
        assert!(
            printed.contains("SortBox{}") && printed.contains("SortPair{}"),
            "expected helper signatures referencing captured Box and Pair sorts"
        );
    }

    #[test]
    fn leaf_config_cell_initializers_infer_exact_sorts_and_match_rule_lowering() {
        let src = SourceFile::new(
            "leaf-config-sorts.k",
            r#"
requires "domains.md"

module LEAF-CONFIG-SORTS
  imports DOMAINS

  syntax Pair ::= mkPair(Int, Bool) [symbol(mkPair)]
  syntax KItem ::= "go" [symbol(go)]

  configuration
    <top>
      <k> $PGM:KItem </k>
      <flag> false </flag>
      <flag2> true </flag2>
      <neg> -1 </neg>
      <pos> +7 </pos>
      <str> "abc" </str>
      <expr> 0 -Int 1 </expr>
      <pair> mkPair(1, false) </pair>
    </top>

  rule <k> go => .K </k>
       <flag> false => true </flag>
       <flag2> true => false </flag2>
       <neg> -1 => 0 -Int 1 </neg>
       <pos> +7 => 0 </pos>
       <str> "abc" => "xyz" </str>
       <expr> N:Int => N +Int 1 </expr>
       <pair> mkPair(1, false) => mkPair(2, true) </pair>
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("leaf-config-sorts.k"),
            main_module: "LEAF-CONFIG-SORTS".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let lowered = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect("leaf config sort inference must compile");
        let def = &lowered.bundle.payload.definition;
        validate_definition(def).expect("emitted KORE must pass validation");

        let mut printed = String::new();
        kayo_kore::print_definition(def, &mut printed).expect("print succeeds");

        assert!(
            printed.contains("symbol Lbl'-LT-'flag'-GT-'{}(SortBool{}) : SortFlagCell{}"),
            "expected SortBool for <flag> false </flag>:\n{printed}"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'flag2'-GT-'{}(SortBool{}) : SortFlag2Cell{}"),
            "expected SortBool for <flag2> true </flag2>"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'neg'-GT-'{}(SortInt{}) : SortNegCell{}"),
            "expected SortInt for <neg> -1 </neg>"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'pos'-GT-'{}(SortInt{}) : SortPosCell{}"),
            "expected SortInt for <pos> +7 </pos>"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'str'-GT-'{}(SortString{}) : SortStrCell{}"),
            "expected SortString for <str> \"abc\" </str>"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'expr'-GT-'{}(SortInt{}) : SortExprCell{}"),
            "expected SortInt for <expr> 0 -Int 1 </expr>"
        );
        assert!(
            printed.contains("symbol Lbl'-LT-'pair'-GT-'{}(SortPair{}) : SortPairCell{}"),
            "expected SortPair for <pair> mkPair(1, false) </pair>"
        );

        assert!(
            printed.contains(r#"Lbl'-LT-'flag'-GT-'{}(\dv{SortBool{}}("false"))"#),
            "expected bare \\dv{{SortBool{{}}}}(\"false\") in initFlagCell"
        );
        assert!(
            printed.contains(r#"Lbl'-LT-'flag2'-GT-'{}(\dv{SortBool{}}("true"))"#),
            "expected bare \\dv{{SortBool{{}}}}(\"true\") in initFlag2Cell"
        );
        assert!(
            printed.contains(r#"Lbl'-LT-'neg'-GT-'{}(\dv{SortInt{}}("-1"))"#),
            "expected bare \\dv{{SortInt{{}}}}(\"-1\") in initNegCell"
        );
        assert!(
            printed.contains(r#"Lbl'-LT-'str'-GT-'{}(\dv{SortString{}}("abc"))"#),
            "expected bare \\dv{{SortString{{}}}}(\"abc\") in initStrCell"
        );
        assert!(
            printed.contains(
                r#"Lbl'-LT-'expr'-GT-'{}(Lbl'Unds'-Int'Unds'{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))"#
            ),
            "expected identical expression lowering in initExprCell"
        );
    }

    #[test]
    fn mistyped_evres_and_hval_declarations_fail_compile_naming_rule() {
        let retyped_evres_block = SourceFile::new(
            "retyped-evres.k",
            r#"
requires "domains.md"

module RETYPED-EVRES
  imports DOMAINS

  syntax EvRes ::= evVal(Int) [symbol(evVal)]
                 | writtenVal(Int) [function, total, symbol(writtenVal)]
  syntax Bool ::= writtenOrderFree() [function, total, symbol(writtenOrderFree)]
                | writtenBy(Int) [function, total, symbol(writtenBy)]
                | ctorStandBy(Bool, EvRes) [function, total, symbol(ctorStandBy)]

  rule [written-order-free]: writtenOrderFree() => true
  rule [written-by-val]: writtenBy(N) => evVal(N)
  rule [ctor-stand-by-pass]: ctorStandBy(true, X) => X
endmodule
"#,
        );
        let opts_evres = CompileOptions {
            main_file: PathBuf::from("retyped-evres.k"),
            main_module: "RETYPED-EVRES".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err = lower_modules_parallel(&[retyped_evres_block], &opts_evres, &NullTelemetrySink)
            .expect_err("Bool-retyped EvRes function rule must fail compile")
            .to_string();
        assert!(
            err.contains("written-by-val") && err.contains("retyped-evres.k:"),
            "error must name rule and location: {err}"
        );
        assert!(
            err.contains("`Bool`") && err.contains("`EvRes`"),
            "error must name both LHS and RHS sorts: {err}"
        );

        let retyped_var_rhs = SourceFile::new(
            "retyped-var-rhs.k",
            r#"
requires "domains.md"

module RETYPED-VAR-RHS
  imports DOMAINS

  syntax EvRes ::= evVal(Int) [symbol(evVal)]
  syntax Bool ::= ctorStandBy(Bool, EvRes) [function, total, symbol(ctorStandBy)]

  rule [ctor-stand-by-var]: ctorStandBy(true, X) => X
endmodule
"#,
        );
        let opts_var = CompileOptions {
            main_file: PathBuf::from("retyped-var-rhs.k"),
            main_module: "RETYPED-VAR-RHS".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err_var = lower_modules_parallel(&[retyped_var_rhs], &opts_var, &NullTelemetrySink)
            .expect_err("Bool-retyped rule returning EvRes variable must fail compile")
            .to_string();
        assert!(
            err_var.contains("ctor-stand-by-var")
                && err_var.contains("`Bool`")
                && err_var.contains("`EvRes`"),
            "error must name rule and sorts: {err_var}"
        );

        let retyped_hval = SourceFile::new(
            "retyped-hval.k",
            r#"
requires "domains.md"

module RETYPED-HVAL
  imports DOMAINS

  syntax HVal ::= hInf(Bool, Int, Int) [symbol(hInf)]
  syntax Int ::= lowBit(Int) [function, total, symbol(lowBit)]
               | fAboveRange(Bool, Int, Int) [function, total, symbol(fAboveRange)]

  rule [low-bit]: lowBit(X) => X
  rule [above-range]: fAboveRange(Neg, P, E) => hInf(Neg, P, E)
endmodule
"#,
        );
        let opts_hval = CompileOptions {
            main_file: PathBuf::from("retyped-hval.k"),
            main_module: "RETYPED-HVAL".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err_hval = lower_modules_parallel(&[retyped_hval], &opts_hval, &NullTelemetrySink)
            .expect_err("Int-retyped HVal function rule must fail compile")
            .to_string();
        assert!(
            err_hval.contains("above-range")
                && err_hval.contains("retyped-hval.k:")
                && err_hval.contains("`Int`")
                && err_hval.contains("`HVal`"),
            "error must name rule, location, and sorts: {err_hval}"
        );
    }

    #[test]
    fn mismatched_ite_lookup_and_rewrite_sorts_fail_compile_naming_rule() {
        let mismatched_ite = SourceFile::new(
            "mismatched-ite.k",
            r#"
requires "domains.md"

module MISMATCHED-ITE
  imports DOMAINS

  syntax EvRes ::= evVal(Int) [symbol(evVal)]
                 | pick(Bool, Int) [function, total, symbol(pick)]

  rule [bad-ite-branch]: pick(B, N) => #if B #then evVal(N) #else false #fi
endmodule
"#,
        );
        let opts_ite = CompileOptions {
            main_file: PathBuf::from("mismatched-ite.k"),
            main_module: "MISMATCHED-ITE".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err_ite = lower_modules_parallel(&[mismatched_ite], &opts_ite, &NullTelemetrySink)
            .expect_err("mismatched #if branch sort widening to KItem must fail compile")
            .to_string();
        assert!(
            err_ite.contains("bad-ite-branch")
                && err_ite.contains("`EvRes`")
                && err_ite.contains("`KItem`"),
            "error must name rule and EvRes vs KItem mismatch: {err_ite}"
        );

        let bare_map_lookup = SourceFile::new(
            "bare-lookup.k",
            r#"
requires "domains.md"

module BARE-LOOKUP
  imports DOMAINS

  syntax Int ::= readInt(Map, Int) [function, symbol(readInt)]

  rule [missing-proj]: readInt(M, K) => M [ K ]
endmodule
"#,
        );
        let opts_lookup = CompileOptions {
            main_file: PathBuf::from("bare-lookup.k"),
            main_module: "BARE-LOOKUP".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err_lookup = lower_modules_parallel(&[bare_map_lookup], &opts_lookup, &NullTelemetrySink)
            .expect_err("unprojected KItem lookup for Int function must fail compile")
            .to_string();
        assert!(
            err_lookup.contains("missing-proj")
                && err_lookup.contains("`Int`")
                && err_lookup.contains("`KItem`"),
            "error must name rule and Int vs KItem mismatch: {err_lookup}"
        );

        let unrelated_rewrite = SourceFile::new(
            "unrelated-rw.k",
            r#"
requires "domains.md"

module UNRELATED-RW
  imports DOMAINS

  syntax A ::= "aVal" [symbol(aVal)]
  syntax B ::= "bVal" [symbol(bVal)]

  rule [bad-rw]: aVal => bVal
endmodule
"#,
        );
        let opts_rw = CompileOptions {
            main_file: PathBuf::from("unrelated-rw.k"),
            main_module: "UNRELATED-RW".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: false,
        };
        let err_rw = lower_modules_parallel(&[unrelated_rewrite], &opts_rw, &NullTelemetrySink)
            .expect_err("rewrite between unrelated sorts A and B must fail compile")
            .to_string();
        assert!(
            err_rw.contains("bad-rw") && err_rw.contains("`A`") && err_rw.contains("`B`"),
            "error must name rule and sorts A/B: {err_rw}"
        );
    }

    #[test]
    fn valid_subsorting_ite_cells_and_polymorphic_kitem_compile_cleanly() {
        let src = SourceFile::new(
            "valid-sorts.k",
            r#"
requires "domains.md"

module VALID-SORTS
  imports DOMAINS

  syntax Num ::= Int
  syntax Val ::= Num | Bool
  syntax Exp ::= Val
               | wrap(Int) [symbol(wrap)]
               | evalNum(Int) [function, total, symbol(evalNum)]
               | chooseVal(Bool, Int) [function, total, symbol(chooseVal)]
  syntax KItem ::= lookupAny(Map, KItem) [function, symbol(lookupAny)]
  syntax Int ::= lookupInt(Map, KItem) [function, symbol(lookupInt)]
  syntax StepA ::= "stepA" [symbol(stepA)]
  syntax StepB ::= "stepB" [symbol(stepB)]

  configuration <top>
    <k> $PGM:KItem </k>
    <count> 0 </count>
  </top>

  rule [subsort-ret]: evalNum(N) => N +Int 1
  rule [ite-subsort]: chooseVal(B, N) => #if B #then wrap(N) #else false #fi
  rule [poly-lookup]: lookupAny(M, K) => M [ K ]
  rule [proj-lookup]: lookupInt(M, K) => {M [ K ]}:>Int
  rule [cell-cross-sort]: <k> stepA => stepB </k> <count> C => C +Int 1 </count>
  rule [cell-to-dotk]: <k> stepB => .K </k>
endmodule
"#,
        );
        let options = CompileOptions {
            main_file: PathBuf::from("valid-sorts.k"),
            main_module: "VALID-SORTS".to_owned(),
            syntax_module: None,
            include_dirs: Vec::new(),
            emit_standard_kore: true,
        };
        let lowered = lower_modules_parallel(&[src], &options, &NullTelemetrySink)
            .expect("valid subsorting, #if, cell rules, and KItem lookups must compile");
        validate_definition(&lowered.bundle.payload.definition)
            .expect("lowered definition must pass KORE validation");
        assert!(
            lowered
                .lowered_sentences
                .iter()
                .filter(|s| matches!(
                    s.provenance.label.as_deref(),
                    Some("subsort-ret" | "ite-subsort" | "poly-lookup" | "proj-lookup")
                ))
                .all(|s| s.kind == RuleKind::FunctionEquation),
            "all function rules must remain FunctionEquation"
        );
    }

    #[test]
    fn rule_role_excludes_simplification_and_non_executable_from_owise_competitors() {
        let with = |bit: u32| {
            let mut flags = RuleGlobalFlags::empty();
            flags.set(bit);
            RuleRole::classify(RuleKind::FunctionEquation, flags)
        };
        assert_eq!(with(RuleGlobalFlags::SIMPLIFICATION), RuleRole::Simplification);
        assert_eq!(with(RuleGlobalFlags::NON_EXECUTABLE), RuleRole::NonExecutable);
        assert_eq!(with(RuleGlobalFlags::ANYWHERE), RuleRole::Anywhere);
        assert_eq!(with(RuleGlobalFlags::OWISE), RuleRole::Equation { owise: true });
        assert!(!RuleRole::Simplification.is_owise_competitor());
        assert!(!RuleRole::NonExecutable.is_owise_competitor());
        assert!(RuleRole::Anywhere.is_owise_competitor());
        assert!(RuleRole::Equation { owise: false }.is_owise_competitor());
        assert!(!RuleRole::Equation { owise: true }.is_owise_competitor());
        assert!(RuleRole::Equation { owise: true }.is_owise_fallback());
        assert_eq!(
            RuleRole::classify(RuleKind::Rewrite, RuleGlobalFlags::empty()),
            RuleRole::Rewrite
        );

        let lowered = lower_single(
            "owise-roles.k",
            "OWISE-ROLES",
            r#"
requires "domains.md"

module OWISE-ROLES
  imports DOMAINS
  syntax Int ::= f(Int) [function, symbol(f)]
  rule [f-zero]: f(0) => 1
  rule [f-simp]: f(7) => 7 [simplification]
  rule [f-hidden]: f(8) => 8 [non-executable]
  rule [f-owise]: f(_) => 2 [owise]
endmodule
"#,
            CompileProfile::default(),
        )
        .expect("owise with simplification siblings lowers");
        let competitors = lowered
            .competitors_by_head
            .get("Lblf")
            .expect("Lblf has owise competitors");
        assert_eq!(competitors.len(), 1, "only `f-zero` competes with `f-owise`");
        assert_eq!(
            lowered.rule_records[competitors[0]].role,
            RuleRole::Equation { owise: false }
        );
        let owise = labelled_sentence_text(&lowered, "f-owise").expect("owise sentence");
        assert!(owise.contains(r#"\dv{SortInt{}}("0")"#), "{owise}");
        assert!(!owise.contains(r#"\dv{SortInt{}}("7")"#), "simplification negated: {owise}");
        assert!(!owise.contains(r#"\dv{SortInt{}}("8")"#), "non-executable negated: {owise}");
    }

    #[test]
    fn rule_variables_unify_to_greatest_common_subsort_with_injections() {
        let lowered = lower_single(
            "glb.k",
            "GLB",
            r#"
requires "domains.md"

module GLB
  imports DOMAINS
  syntax Num ::= Int
  syntax Exp ::= Num | Bool
  syntax Exp ::= g(Exp, Num) [function, symbol(g)]
  rule [glb]: g(X, X) => X
endmodule
"#,
            CompileProfile::default(),
        )
        .expect("variable used at Exp and Num unifies to Num");
        let text = labelled_sentence_text(&lowered, "glb").expect("glb sentence");
        assert!(text.contains("inj{SortNum{}, SortExp{}}(VarX:SortNum{})"), "{text}");
        assert!(!text.contains("VarX:SortExp{}"), "{text}");

        let err = lower_single(
            "no-glb.k",
            "NO-GLB",
            r#"
requires "domains.md"

module NO-GLB
  imports DOMAINS
  syntax A ::= "aVal" [symbol(aVal)]
  syntax B ::= "bVal" [symbol(bVal)]
  syntax Bool ::= h(A, B) [function, symbol(h)]
  rule [no-glb]: h(X, X) => true
endmodule
"#,
            CompileProfile::default(),
        )
        .expect_err("variable used at unrelated sorts must fail")
        .to_string();
        assert!(
            err.contains("no-glb") && err.contains("`X`") && err.contains("no common subsort"),
            "{err}"
        );
    }

    #[test]
    fn configuration_cells_fail_closed_on_malformed_xml_and_unsupported_attributes() {
        let config = |body: &str| {
            format!(
                "requires \"domains.md\"\nmodule CFG\n  imports DOMAINS\n  configuration {body}\nendmodule\n"
            )
        };
        let malformed = lower_single(
            "cfg.k",
            "CFG",
            &config("<top> <k> $PGM:K </k> </tpo>"),
            CompileProfile::default(),
        )
        .expect_err("malformed configuration XML must fail")
        .to_string();
        assert!(malformed.contains("configuration"), "{malformed}");

        let unsupported = lower_single(
            "cfg.k",
            "CFG",
            &config("<top> <k exit=\"\"> $PGM:K </k> </top>"),
            CompileProfile::default(),
        )
        .expect_err("unsupported cell attribute must fail")
        .to_string();
        assert!(
            unsupported.contains("unsupported K configuration cell attribute `exit`"),
            "{unsupported}"
        );

        let lowered = lower_single(
            "cfg.k",
            "CFG",
            &config("<top color=\"red\"> <k color=\"green\"> $PGM:K </k> <n> 0 </n> </top>"),
            CompileProfile::default(),
        )
        .expect("color attributes are accepted");
        let def = &lowered.bundle.payload.definition;
        validate_definition(def).expect("valid KORE");
        for head in ["LblinitTopCell", "LblinitKCell", "LblinitNCell"] {
            let count = def
                .modules
                .iter()
                .flat_map(|m| m.sentences.iter())
                .filter_map(super::initializer_axiom_head)
                .filter(|&found| found == head)
                .count();
            assert_eq!(count, 1, "{head} must have exactly one initializer axiom");
        }
    }

    #[test]
    fn default_configuration_profile_wraps_cell_less_rewrites_in_k_cell() {
        let source = r"
module T411-REWRITE-FREE-SET-VARIABLE
  imports INT
  syntax S ::= a(Int) | b(Int) | c(Int)
  rule [a-to-c]: a(X) => c(X)
endmodule
";
        let profile = CompileProfile {
            default_configuration: true,
            ..CompileProfile::default()
        };
        let lowered = lower_single("t411.k", "T411-REWRITE-FREE-SET-VARIABLE", source, profile)
            .expect("default configuration is synthesized");
        let def = &lowered.bundle.payload.definition;
        validate_definition(def).expect("valid KORE");
        let kore = def.to_kore_string();
        assert!(kore.contains("LblinitGeneratedTopCell"), "missing top initializer");
        assert!(kore.contains("LblinitKCell"), "missing <k> initializer");
        let rule = labelled_sentence_text(&lowered, "a-to-c").expect("rewrite sentence");
        assert!(rule.contains(r"\rewrites{SortGeneratedTopCell{}}"), "{rule}");
        assert!(rule.contains("Lbl'-LT-'k'-GT-'{}(kseq{}("), "{rule}");
        assert!(
            rule.contains("Lbla'LParUndsRParUnds'T411-REWRITE-FREE-SET-VARIABLE'Unds'S'Unds'Int{}(VarX:SortInt{})"),
            "{rule}"
        );

        let legacy = lower_single(
            "t411.k",
            "T411-REWRITE-FREE-SET-VARIABLE",
            source,
            CompileProfile::default(),
        )
        .expect("legacy profile lowers");
        assert!(
            !legacy
                .bundle
                .payload
                .definition
                .to_kore_string()
                .contains("LblinitKCell"),
            "default profile must not synthesize a configuration"
        );
    }

    #[test]
    fn private_imports_are_invisible_to_importing_modules_rule_parser() {
        let modules = |main_rule: &str| {
            format!(
                r#"
requires "domains.md"
module VIS-BASE
  imports DOMAINS
  syntax Exp ::= "open" [symbol(open)]
               | f(Exp) [function, symbol(f)]
endmodule
module VIS-SECRET
  imports VIS-BASE
  syntax Exp ::= "secret" [symbol(secret)]
endmodule
module VIS-WRAPPER
  imports VIS-BASE
  imports private VIS-SECRET
  rule [wrapper-sees]: f(secret) => open
endmodule
module VIS-MAIN
  imports VIS-WRAPPER
  {main_rule}
endmodule
"#
            )
        };
        lower_single(
            "vis.k",
            "VIS-MAIN",
            &modules("rule [main-open]: f(open) => open"),
            CompileProfile::default(),
        )
        .expect("module importing `VIS-SECRET` privately can use its syntax");
        lower_single(
            "vis.k",
            "VIS-MAIN",
            &modules("rule [main-hidden]: f(secret) => open"),
            CompileProfile::default(),
        )
        .expect_err("syntax behind a private import must not parse in importing modules");
    }

    #[test]
    fn backend_profile_filters_concrete_and_symbolic_modules() {
        let source = r#"
module BK-BASE
  syntax Exp ::= "zero" [symbol(zero)] | "one" [symbol(one)]
               | g(Exp) [function, symbol(g)]
  rule [g-base]: g(zero) => one
endmodule
module BK-SYM [symbolic]
  imports BK-BASE
  rule [g-sym]: g(one) => one
endmodule
module BK-CONC [concrete]
  imports BK-BASE
  rule [g-conc]: g(one) => zero
endmodule
module BK-MAIN
  imports BK-BASE
  imports BK-SYM
  imports BK-CONC
endmodule
"#;
        let labels = |backend: KBackend| {
            let profile = CompileProfile {
                backend,
                ..CompileProfile::default()
            };
            let lowered = lower_single("bk.k", "BK-MAIN", source, profile).expect("lowers");
            let mut labels: Vec<String> = lowered
                .lowered_sentences
                .iter()
                .filter_map(|s| s.provenance.label.clone())
                .collect();
            labels.sort();
            labels
        };
        assert_eq!(labels(KBackend::Concrete), ["g-base", "g-conc"]);
        assert_eq!(labels(KBackend::Haskell), ["g-base", "g-sym"]);
    }

    #[test]
    fn nested_rewrite_inside_k_cell_is_split_into_lhs_and_rhs() {
        let lowered = lower_single(
            "nested.k",
            "NESTED",
            r#"
requires "domains.md"

module NESTED
  imports DOMAINS
  syntax Exp ::= Int | foo(Exp) [symbol(foo)]
  configuration <k> $PGM:Exp </k>
  rule [nested]: <k> foo(X => 1) ... </k>
endmodule
"#,
            CompileProfile::default(),
        )
        .expect("nested rewrite under a constructor lowers");
        validate_definition(&lowered.bundle.payload.definition).expect("valid KORE");
        let rule = labelled_sentence_text(&lowered, "nested").expect("nested sentence");
        assert!(rule.contains(r"\rewrites"), "{rule}");
        assert!(rule.contains("Lblfoo{}(VarX:SortExp{})"), "{rule}");
        assert!(rule.contains(r#"\dv{SortInt{}}("1")"#), "{rule}");
    }

    #[test]
    fn constructor_axioms_are_emitted_only_when_requested() {
        let source = r#"
requires "domains.md"

module CTORS
  imports DOMAINS
  syntax Peano ::= "zero" [symbol(zero)] | succ(Peano) [symbol(succ)]
endmodule
"#;
        let profile = CompileProfile {
            constructor_axioms: true,
            ..CompileProfile::default()
        };
        let with_axioms = lower_single("ctors.k", "CTORS", source, profile).expect("lowers");
        let def = &with_axioms.bundle.payload.definition;
        validate_definition(def).expect("constructor axioms are well-sorted");
        let kore = def.to_kore_string();
        assert!(
            kore.contains(r"\implies{SortPeano{}}(\and{SortPeano{}}(Lblsucc{}(X0:SortPeano{}), Lblsucc{}(Y0:SortPeano{})), Lblsucc{}(\and{SortPeano{}}(X0:SortPeano{}, Y0:SortPeano{})))"),
            "missing no-confusion-same-constructor axiom"
        );
        assert!(
            kore.contains(r"\not{SortPeano{}}(\and{SortPeano{}}(Lblzero{}(), Lblsucc{}(Y0:SortPeano{})))")
                || kore.contains(r"\not{SortPeano{}}(\and{SortPeano{}}(Lblsucc{}(X0:SortPeano{}), Lblzero{}()))"),
            "missing no-confusion-different-constructor axiom"
        );
        assert!(
            kore.contains(r"\exists{SortPeano{}}(X0:SortPeano{}, Lblsucc{}(X0:SortPeano{}))")
                && kore.contains(r"\bottom{SortPeano{}}()"),
            "missing no-junk axiom; Peano sentences:\n{}",
            kore.lines()
                .filter(|l| l.contains("SortPeano"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        assert!(
            kore.contains(r"\equals{SortPeano{}, R}(Val:SortPeano{}, Lblsucc{}(K0:SortPeano{}))"),
            "missing functional axiom"
        );

        let legacy = lower_single("ctors.k", "CTORS", source, CompileProfile::default())
            .expect("lowers");
        assert!(
            !legacy
                .bundle
                .payload
                .definition
                .to_kore_string()
                .contains(r"\implies{SortPeano{}}(\and{SortPeano{}}(Lblsucc{}"),
            "default profile must not emit constructor axioms"
        );
    }

    #[test]
    fn variable_tokens_carry_lexical_precedence_one() {
        let lowered = lower_single(
            "vars.k",
            "VARS",
            r#"
requires "domains.md"

module VARS
  imports DOMAINS
  syntax Int ::= id(Int) [function, symbol(id)]
  rule [id]: id(N) => N
endmodule
"#,
            CompileProfile::default(),
        )
        .expect("lowers");
        let grammar = &lowered.grammar;
        let kvar = grammar
            .productions
            .iter()
            .find(|p| p.label.as_deref() == Some("$kvar_name"))
            .expect("$KVarName token production");
        let token_ids: Vec<_> = kvar
            .items
            .iter()
            .filter_map(|item| match item {
                crate::grammar::GrammarItem::Terminal(id) => Some(*id),
                crate::grammar::GrammarItem::NonTerminal(_) => None,
            })
            .collect();
        assert!(!token_ids.is_empty());
        for id in token_ids {
            let token = grammar
                .tokens
                .iter()
                .find(|t| t.id == id)
                .expect("token definition");
            assert_eq!(token.precedence, 1);
        }
    }
}

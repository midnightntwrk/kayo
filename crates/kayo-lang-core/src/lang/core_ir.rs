#![forbid(unsafe_code)]
//! Canonical sealed Core-IR for `kayo-lang`.
//!
//! All surface sugar (`tapes { ..Group }`, `refines`/`override`/`remove`, `tokens` spreads,
//! constructor-keyed `precedence { ... }`, `mapping` decode/encode synthesis, `states { ... }`
//! typestate resolution) is checked and elaborated ONCE into [`CoreProgram`] so all four sibling
//! backends (`SymbolicLayer`, `NativeLayer`, `LeanLayer`, `ToolingLayer`) consume one tiny,
//! verified representation.

pub use super::core_nodes::*;
pub use crate::lang::ast::{FormatDirective, FormatTarget};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[expect(
    clippy::ref_option,
    reason = "serde serialize_with passes a reference to the Option field"
)]
fn serialize_opt_arc<S, T>(val: &Option<Arc<T>>, ser: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
    T: Serialize,
{
    val.as_deref().serialize(ser)
}

/// Integer representation used by the runtime.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum IntWidth {
    /// Unsigned 8-bit (`0..=255`).
    U8,
    /// Unsigned 16-bit (`0..=65535`).
    U16,
    /// Unsigned 32-bit.
    U32,
    /// Unsigned 64-bit.
    U64,
    /// Signed 64-bit.
    I64,
    /// Unsigned 256-bit.
    U256,
    /// Unbounded mathematical integer.
    Int,
}

impl IntWidth {
    pub(crate) fn conversion(ns: &str, op: &str) -> Option<(TypeExpr, TypeExpr)> {
        use TypeExpr as T;
        Some(match (ns, op) {
            ("U8", "to_u32") => (T::U8, T::U32),
            ("U64", "to_u32") => (T::U64, T::U32),
            ("U8", "to_u64") => (T::U8, T::U64),
            ("U16", "to_u64") => (T::U16, T::U64),
            ("U32", "to_u64") => (T::U32, T::U64),
            ("I64", "to_u64") => (T::I64, T::U64),
            ("Int", "to_u64") => (T::Int, T::U64),
            ("U256", "to_u64") => (T::U256, T::U64),
            ("U32", "to_u8") => (T::U32, T::U8),
            ("U64", "to_u8") => (T::U64, T::U8),
            ("U256", "to_u8") => (T::U256, T::U8),
            ("U64", "to_i64") => (T::U64, T::I64),
            ("U8", "to_int") => (T::U8, T::Int),
            ("U16", "to_int") => (T::U16, T::Int),
            ("U32", "to_int") => (T::U32, T::Int),
            ("U64", "to_int") => (T::U64, T::Int),
            ("I64", "to_int") => (T::I64, T::Int),
            ("U256", "to_int") => (T::U256, T::Int),
            ("U8", "to_u256") => (T::U8, T::U256),
            ("U64", "to_u256") | ("U256", "from_u64") => (T::U64, T::U256),
            ("Int", "to_u256") | ("U256", "from_int") => (T::Int, T::U256),
            _ => return None,
        })
    }

    pub(crate) const fn binary(self, rhs: Self) -> Self {
        if matches!(self, Self::Int) { rhs } else { self }
    }

    /// Convert a [`TypeExpr`] into its [`IntWidth`].
    #[must_use]
    pub const fn from_type(ty: &TypeExpr) -> Self {
        match ty {
            TypeExpr::U8 => Self::U8,
            TypeExpr::U16 => Self::U16,
            TypeExpr::U32 => Self::U32,
            TypeExpr::U64 => Self::U64,
            TypeExpr::I64 => Self::I64,
            TypeExpr::U256 => Self::U256,
            _ => Self::Int,
        }
    }

    /// Parse a width namespace string (`"U8"`, `"U64"`, etc.).
    #[must_use]
    pub fn from_namespace(ns: &str) -> Option<Self> {
        match ns {
            "U8" => Some(Self::U8),
            "U16" => Some(Self::U16),
            "U32" => Some(Self::U32),
            "U64" => Some(Self::U64),
            "I64" => Some(Self::I64),
            "U256" => Some(Self::U256),
            _ => None,
        }
    }

    /// Mask width for explicit sized types (`None` for checked host `Int`).
    #[must_use]
    pub const fn bit_width(self) -> Option<u32> {
        match self {
            Self::U8 => Some(8),
            Self::U16 => Some(16),
            Self::U32 => Some(32),
            Self::U64 | Self::I64 => Some(64),
            Self::U256 => Some(256),
            Self::Int => None,
        }
    }

    /// Smallest unsigned/arbitrary integer width that can represent an unsigned `width`-bit field.
    #[must_use]
    pub const fn for_bit_width(width: u32) -> Self {
        match width {
            0..=8 => Self::U8,
            9..=16 => Self::U16,
            17..=32 => Self::U32,
            33..=64 => Self::U64,
            65..=256 => Self::U256,
            _ => Self::Int,
        }
    }

    /// Surface [`TypeExpr`] corresponding to this [`IntWidth`].
    #[must_use]
    pub const fn to_type_expr(self) -> TypeExpr {
        match self {
            Self::U8 => TypeExpr::U8,
            Self::U16 => TypeExpr::U16,
            Self::U32 => TypeExpr::U32,
            Self::U64 => TypeExpr::U64,
            Self::I64 => TypeExpr::I64,
            Self::U256 => TypeExpr::U256,
            Self::Int => TypeExpr::Int,
        }
    }
}

/// Deterministic IEEE-754 floating-point width supported by `kayo-lang`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum FloatWidth {
    /// IEEE-754 binary32 (`F32`).
    F32,
    /// IEEE-754 binary64 (`F64`).
    F64,
}

impl FloatWidth {
    /// Parse a float namespace string (`"F32"` or `"F64"`).
    #[must_use]
    pub fn from_namespace(ns: &str) -> Option<Self> {
        match ns {
            "F32" => Some(Self::F32),
            "F64" => Some(Self::F64),
            _ => None,
        }
    }

    /// Extract [`FloatWidth`] from a [`TypeExpr`], if it is a float type.
    #[must_use]
    pub const fn from_type(ty: &TypeExpr) -> Option<Self> {
        match ty {
            TypeExpr::F32 => Some(Self::F32),
            TypeExpr::F64 => Some(Self::F64),
            _ => None,
        }
    }

    /// Surface [`TypeExpr`] corresponding to this [`FloatWidth`].
    #[must_use]
    pub const fn to_type_expr(self) -> TypeExpr {
        match self {
            Self::F32 => TypeExpr::F32,
            Self::F64 => TypeExpr::F64,
        }
    }

    /// Bit width (`32` or `64`).
    #[must_use]
    pub const fn bit_width(self) -> u32 {
        match self {
            Self::F32 => 32,
            Self::F64 => 64,
        }
    }

    /// Canonical quiet NaN bit pattern stored in `u64`.
    #[must_use]
    pub const fn canonical_nan_bits(self) -> u64 {
        match self {
            Self::F32 => kayo_native_rt::KayoF32::CANONICAL_NAN_BITS as u64,
            Self::F64 => kayo_native_rt::KayoF64::CANONICAL_NAN_BITS,
        }
    }

    /// Canonicalize raw bits to this float width's canonical representation.
    #[must_use]
    pub const fn canonicalize_bits(self, raw: u64) -> u64 {
        match self {
            Self::F32 => {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "F32 bit patterns occupy the low 32 bits"
                )]
                let b = kayo_native_rt::KayoF32::from_bits(raw as u32).to_bits();
                b as u64
            }
            Self::F64 => kayo_native_rt::KayoF64::from_bits(raw).to_bits(),
        }
    }

    /// Parse a surface decimal float literal (with optional `f32`/`f64` suffix)
    /// into exact canonical IEEE-754 `RNE` bit patterns using `kayo_hooks::ExactFloat`.
    ///
    /// # Errors
    /// Returns an error string if the decimal literal is malformed.
    pub fn parse_decimal_bits(self, text: &str) -> Result<u64, String> {
        let stripped = text
            .strip_suffix("f32")
            .or_else(|| text.strip_suffix("f64"))
            .unwrap_or(text);
        let cleaned: String = stripped.chars().filter(|&c| c != '_').collect();
        match self {
            Self::F32 => kayo_hooks::ExactFloat::parse_decimal_to_f32_bits(&cleaned)
                .map(u64::from)
                .ok_or_else(|| format!("invalid F32 literal `{text}`")),
            Self::F64 => kayo_hooks::ExactFloat::parse_decimal_to_f64_bits(&cleaned)
                .ok_or_else(|| format!("invalid F64 literal `{text}`")),
        }
    }

    /// Explicit suffix on a surface float literal, if present.
    #[must_use]
    pub fn from_literal_suffix(text: &str) -> Option<Self> {
        if text.ends_with("f32") {
            Some(Self::F32)
        } else if text.ends_with("f64") {
            Some(Self::F64)
        } else {
            None
        }
    }
}

/// Sealed tape metadata inside a [`CoreMachine`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreTape {
    /// Tape name.
    pub name: String,
    /// Whether marked `readonly`.
    pub readonly: bool,
    /// Tape value type.
    pub ty: TypeExpr,
}

/// Sealed machine in Core-IR (all `..Group` spreads, `refines`, `override`, `remove`, and
/// `states { ... }` checks already resolved and validated).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreMachine {
    /// Machine name.
    pub name: String,
    /// Allowed `extern hook` namespaces.
    pub hooks: Vec<String>,
    /// Optional refinement base machine name (`refines Base`).
    pub refines: Option<String>,
    /// Optional emitted event type.
    pub emits: Option<TypeExpr>,
    /// Ordered, disjoint sealed tapes.
    pub tapes: Vec<CoreTape>,
    /// Consolidated typestate variants (empty if stateless machine).
    pub states: Vec<VariantDecl>,
    /// Sealed ordered rules.
    pub rules: Vec<RuleDecl>,
}

/// Sealed lexical token specification inside a [`CoreGrammar`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreTokenSpec {
    /// Token name.
    pub name: String,
    /// Value type (`Unit` if `#[skip]`).
    pub ty: TypeExpr,
    /// Regex pattern.
    pub pattern: String,
    /// Highlight scope (`"number"`, `"ident"`, `"hex"`, `"whitespace"`, etc.).
    pub scope: String,
    /// Whether token is skipped by lexer.
    pub is_skip: bool,
}

/// Resolved concrete syntax production ordered by descending precedence level (loosest first).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreGrammarRule {
    /// Declaration-local variables for captures and grammar arguments.
    pub bindings: BTreeMap<String, u32>,
    /// Precedence level (`1` = tightest .. `N` = loosest, `0` = atoms/brackets).
    pub level: usize,
    /// Associativity for infix rules.
    pub assoc: Assoc,
    /// Concrete syntax sequence.
    pub items: Vec<GrammarItem>,
    /// Target AST constructor or bracket variable.
    pub rhs: GrammarRhs,
    /// Optional trailing data-dependent `where { requires ...; }` guard (Tier C).
    pub guard: Option<Expr>,
}

/// Sealed nonterminal production group inside a [`CoreGrammar`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreNonTerm {
    /// Nonterminal name (first nonterminal is the start symbol).
    pub name: String,
    /// Optional data-dependent parameters (`Nt(n: Int)`).
    pub params: Vec<Param>,
    /// Target AST type produced by this nonterminal.
    pub ast_ty: String,
    /// Resolved productions sorted by descending precedence level.
    pub rules: Vec<CoreGrammarRule>,
}

/// Source domain declared in `grammar Name : Source <-> Ast`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum GrammarSourceKind {
    /// Raw string source with inline `token` rules or string literals (`grammar G : Str <-> Ast`).
    Str,
    /// Declared `tokens` lexical group (`grammar G : MyLex <-> Ast`).
    TokensGroup(String),
    /// World-1 scanner `machine` (`grammar G : MyScanner <-> Ast`, Tier B).
    ScannerMachine(String),
    /// Byte stream (`grammar G : Bytes <-> Ast`, Tier C binary wire framing).
    Bytes,
}

/// Span-free World-2 declarative formatting specification attached to a [`CoreGrammar`] (`FMT-1`).
///
/// Strictly excluded from World-1 `canon_core_grammar` / `DefDigest` / `world1_digest` hashing so
/// layout edits never invalidate Lean proofs or Z3 caches; hashed separately via
/// [`CoreGrammar::fmt_policy_blake3`] for `O(1)` CAS invalidation of `fmt` projections & checks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoreFormatSpec {
    /// Validated declarative formatting directives (with spans stripped).
    pub directives: Vec<CoreFormatDirective>,
}

/// Span-free sealed directive inside [`CoreFormatSpec`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CoreFormatDirective {
    /// Emit listed constructor(s) with zero internal spaces.
    Tight(Vec<FormatTarget>),
    /// Zero space immediately before the listed literal token(s).
    TightBefore(Vec<String>),
    /// Zero space immediately after the listed literal token(s).
    TightAfter(Vec<String>),
    /// Zero space both before and after the listed literal token(s).
    TightAround(Vec<String>),
    /// Force space immediately before the listed literal token(s).
    SpaceBefore(Vec<String>),
    /// Force space immediately after the listed literal token(s).
    SpaceAfter(Vec<String>),
    /// Paired delimiter with zero spaces inside.
    TightInside {
        /// Opening delimiter literal.
        open: String,
        /// Closing delimiter literal.
        close: String,
    },
    /// Paired delimiter with spaces inside.
    SpaceInside {
        /// Opening delimiter literal.
        open: String,
        /// Closing delimiter literal.
        close: String,
    },
    /// Repeated binding/nonterminal separated by single newline.
    Line(Vec<FormatTarget>),
    /// Author-steered trailing newline after prefix items/annotations.
    SoftLine(Vec<FormatTarget>),
    /// Repeated binding/nonterminal separated by blank line.
    BlankLine(Vec<FormatTarget>),
    /// Author-steered flat-indented infix operator chain.
    Chain(Vec<FormatTarget>),
    /// Pack consecutive same-constructor items with a single newline inside a `blank_line` list.
    Group(Vec<FormatTarget>),
    /// Delimited multi-line indented block.
    Block(Vec<FormatTarget>),
    /// Delimited single-line/steerable inline construct.
    Inline(Vec<FormatTarget>),
    /// Indent specific child binding(s).
    Indent(Vec<FormatTarget>),
    /// Steerable list nonterminal(s).
    Steerable {
        /// If `true`, multi-line expansion omits trailing separator.
        no_trailing_sep: bool,
        /// Target list nonterminals or constructor fields.
        targets: Vec<FormatTarget>,
    },
    /// Emit matching subtree verbatim.
    Verbatim(Vec<FormatTarget>),
    /// Constructor- or nonterminal-scoped overrides.
    Scoped {
        /// Scopes where `directives` apply.
        scopes: Vec<FormatTarget>,
        /// Directives active inside `scopes`.
        directives: Vec<Self>,
    },
}

impl CoreFormatDirective {
    /// Converts a surface [`FormatDirective`] into its span-free [`CoreFormatDirective`].
    #[must_use]
    pub fn from_ast(d: &FormatDirective) -> Self {
        match d {
            FormatDirective::Tight(v) => Self::Tight(v.clone()),
            FormatDirective::TightBefore(v) => Self::TightBefore(v.clone()),
            FormatDirective::TightAfter(v) => Self::TightAfter(v.clone()),
            FormatDirective::TightAround(v) => Self::TightAround(v.clone()),
            FormatDirective::SpaceBefore(v) => Self::SpaceBefore(v.clone()),
            FormatDirective::SpaceAfter(v) => Self::SpaceAfter(v.clone()),
            FormatDirective::TightInside { open, close } => Self::TightInside {
                open: open.clone(),
                close: close.clone(),
            },
            FormatDirective::SpaceInside { open, close } => Self::SpaceInside {
                open: open.clone(),
                close: close.clone(),
            },
            FormatDirective::Line(v) => Self::Line(v.clone()),
            FormatDirective::SoftLine(v) => Self::SoftLine(v.clone()),
            FormatDirective::BlankLine(v) => Self::BlankLine(v.clone()),
            FormatDirective::Chain(v) => Self::Chain(v.clone()),
            FormatDirective::Group(v) => Self::Group(v.clone()),
            FormatDirective::Block(v) => Self::Block(v.clone()),
            FormatDirective::Inline(v) => Self::Inline(v.clone()),
            FormatDirective::Indent(v) => Self::Indent(v.clone()),
            FormatDirective::Steerable {
                no_trailing_sep,
                targets,
            } => Self::Steerable {
                no_trailing_sep: *no_trailing_sep,
                targets: targets.clone(),
            },
            FormatDirective::Verbatim(v) => Self::Verbatim(v.clone()),
            FormatDirective::Scoped {
                scopes, directives, ..
            } => Self::Scoped {
                scopes: scopes.clone(),
                directives: directives.iter().map(Self::from_ast).collect(),
            },
        }
    }
}

/// Sealed concrete syntax grammar (`grammar Name : Source <-> Ast` with `precedence { ... }` validated & resolved).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreGrammar {
    /// Grammar name (synthesizes `*_parse`, `*_parse_str`, `*_lex`, `*_highlight`, `*_unparse`).
    pub name: String,
    /// Resolved source domain (`Str`, `TokensGroup`, `ScannerMachine`, or `Bytes`).
    pub source_kind: GrammarSourceKind,
    /// Target start AST enum type.
    pub ast_ty: String,
    /// Combined lexical tokens.
    pub tokens: Vec<CoreTokenSpec>,
    /// Resolved productions (for single-nonterminal grammars, identical to `nonterms[0].rules`;
    /// for multi-nonterminal grammars, flattened across all nonterminals for literal/scope lookup).
    pub rules: Vec<CoreGrammarRule>,
    /// All sealed nonterminals (`nonterms[0]` is always the start nonterminal).
    pub nonterms: Vec<CoreNonTerm>,
    /// Compiled deterministic byte-level token DFAs keyed by token name.
    pub token_dfas: BTreeMap<String, crate::lang::grammar_lr::TokenDfa>,
    /// Certified `LALR(1)` parse table built once during elaboration.
    #[serde(serialize_with = "serialize_opt_arc")]
    pub lr_table: Option<Arc<crate::lang::grammar_lr::LrTable>>,
    /// Optional co-located World-2 declarative `format { ... }` specification (excluded from
    /// World-1 `canon_core_grammar` hashing!).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub format: Option<CoreFormatSpec>,
    /// Lazy compiled runtime + formatting policy cache (excluded from serialization, equality,
    /// and World-1 hashing).
    #[serde(skip)]
    pub(crate) runtime_cache: crate::lang::cst_runtime::CoreGrammarCache,
}

impl CoreGrammar {
    /// Computes (and caches) the deterministic World-2 BLAKE3 policy digest covering this
    /// grammar's semantic digest + optional `format { ... }` specification (used for `O(1)` CAS
    /// invalidation of generic DSL `fmt` checks without perturbing World-1 proofs).
    #[must_use]
    pub fn fmt_policy_blake3(&self) -> String {
        self.runtime_cache
            .fmt_policy_hash(|| {
                let mut h = blake3::Hasher::new();
                h.update(b"kayo-grammar-fmt-policy:v1\0");
                h.update(crate::lang::core_hash::canon_core_grammar(self).as_bytes());
                if let Some(spec) = &self.format
                    && let Ok(bytes) = serde_json::to_vec(spec)
                {
                    h.update(b"\0format=");
                    h.update(&bytes);
                }
                h.finalize().to_hex().to_string()
            })
            .to_owned()
    }
    /// Returns `true` when this grammar declares multiple nonterminals, typed EBNF references,
    /// or Tier B enum-variant terminals.
    #[must_use]
    pub fn is_multi_nonterm(&self) -> bool {
        self.nonterms.len() > 1
            || matches!(self.source_kind, GrammarSourceKind::ScannerMachine(_))
            || self.nonterms.iter().any(|nt| {
                nt.rules.iter().any(|r| {
                    r.items.iter().any(|it| {
                        matches!(
                            it,
                            GrammarItem::TypedNonTerm { .. } | GrammarItem::TokVariant { .. }
                        )
                    })
                })
            })
    }

    /// Returns `true` when this grammar uses Tier C data-dependent constructs:
    /// `Bytes` source stream, trailing `where { requires ...; }` guards, parameterized
    /// nonterminals, or `Bytes::*` stream reads.
    #[must_use]
    pub fn is_data_dependent(&self) -> bool {
        matches!(self.source_kind, GrammarSourceKind::Bytes)
            || self.nonterms.iter().any(|nt| {
                !nt.params.is_empty()
                    || nt.rules.iter().any(|r| {
                        r.guard.is_some()
                            || r.items.iter().any(|it| {
                                matches!(it, GrammarItem::ByteRead { .. })
                                    || matches!(
                                        it,
                                        GrammarItem::TypedNonTerm { args, .. } if !args.is_empty()
                                    )
                            })
                    })
            })
    }

    /// Returns the scanner `machine` name when this is a Tier B scanner-backed grammar.
    #[must_use]
    pub fn scanner_machine(&self) -> Option<&str> {
        match &self.source_kind {
            GrammarSourceKind::ScannerMachine(m) => Some(m.as_str()),
            _ => None,
        }
    }
}

/// Constant declaration in Core-IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreConst {
    /// Constant name.
    pub name: String,
    /// Declared type.
    pub ty: TypeExpr,
    /// Initializer expression.
    pub value: Expr,
}

/// Structural overlap analysis report for sealed machines.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct OverlapSummary {
    /// Unresolved overlapping rule pairs (`Machine: rule_a <-> rule_b`).
    pub unresolved: Vec<String>,
    /// Pairs statically proven disjoint (different typestate, literal tag, or constructor head).
    pub proven_disjoint: usize,
}

impl OverlapSummary {
    /// Report unresolved pairs as warnings when incomplete compilation is enabled.
    ///
    /// # Errors
    /// Strict compilation refuses any structurally unresolved pair.
    pub fn check(&self, allow_incomplete: bool) -> Result<Vec<String>, super::LangError> {
        use super::{LangError, Span};
        let warnings: Vec<String> = self
            .unresolved
            .iter()
            .map(|ov| format!("unresolved rule overlap: {ov}"))
            .collect();
        if !warnings.is_empty() && !allow_incomplete {
            let mut err = LangError::refusal(
                "unresolved-rule-overlap",
                Span::new(0, 0, 1, 1),
                format!(
                    "spec failed static overlap checks ({}; pass `--allow-incomplete` to compile anyway)",
                    warnings.join("; ")
                ),
            );
            for w in &warnings {
                err = err.with_note(w.clone());
            }
            return Err(err);
        }

        Ok(warnings)
    }
}

/// Sealed source module metadata and BLAKE3 content digest in Core-IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreModule {
    /// Module identifier (e.g. `"ast"`, `"eval_base"`, `"main"`).
    pub id: String,
    /// Relative source filename/path (e.g. `"ast.kayo"`).
    pub rel_path: String,
    /// Direct imported module identifiers in topological order.
    pub imports: Vec<String>,
    /// BLAKE3 hex content digest covering this module's declarations and imported module digests.
    pub digest: String,
}

/// Transitive static effect summary for a [`FnDecl`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "four orthogonal static effect flags for Lean monad selection"
)]
pub struct FnEffects {
    /// Whether this function (or any transitive callee) may fail/refuse at runtime.
    pub may_refuse: bool,
    /// Whether this function (or any transitive callee) invokes an `extern hook` or machine runner.
    pub uses_hooks: bool,
    /// Whether this function directly uses `?` on `Option` (for Lean `Option` monad).
    pub propagates_opt: bool,
    /// Whether this function directly uses `?` on `Result` (for Lean `Except` monad).
    pub propagates_err: bool,
    /// Static upper bound on refusal codes reachable from this function.
    pub refusal_codes: BTreeSet<String>,
}

/// 4-tier SCC recursion classification for a [`FnDecl`] driving total Lean 4 codegen.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum RecursionClass {
    /// Non-recursive (not in any cycle of the call graph).
    NonRec,
    /// Self-recursive with a verified structurally decreasing parameter.
    Structural {
        /// Zero-based index of the decreasing parameter.
        param_index: usize,
        /// Parameter name.
        param_name: String,
    },
    /// Annotated with explicit `#[decreases(expr)]`.
    Measure,
    /// Recursive without structural decrease or explicit measure (needs fuel-indexed evaluator).
    Divergent,
    /// Explicitly declared `partial fn` in source.
    DeclaredPartial,
}

/// Inner payload of a sealed [`CoreProgram`]. Exposed read-only via [`std::ops::Deref`] on
/// [`CoreProgram`] and mutably only inside [`CoreProgram::try_reseal`], which re-verifies all
/// Core-IR invariants and recomputes `semantic_digest`, effects, recursion classes, and SMT plans.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreProgramData {
    #[doc(hidden)]
    #[serde(skip)]
    pub smt: super::smt_ir::Plan,
    /// World-1 BLAKE3 hex semantic digest (excludes World-2 queries and tests!).
    pub semantic_digest: String,
    /// Struct declarations.
    pub structs: Vec<StructDecl>,
    /// Enum declarations.
    pub enums: Vec<EnumDecl>,
    /// Constants (sealed in topological dependency order).
    pub consts: Vec<CoreConst>,
    /// Declared foreign hooks.
    pub hooks: Vec<HookDecl>,
    /// Pure & partial functions (including synthesized `mapping` `*_decode` / `*_encode`).
    pub fns: Vec<FnDecl>,
    /// Original bidirectional mappings (for Lean roundtrip proofs & metadata).
    pub mappings: Vec<MappingDecl>,
    /// Sealed concrete syntax grammars.
    pub grammars: Vec<CoreGrammar>,
    /// Sealed machines.
    pub machines: Vec<CoreMachine>,
    /// Named `law` obligations.
    pub laws: Vec<LawDecl>,
    /// World-2 downstream `query` observers (excluded from `semantic_digest`).
    pub queries: Vec<QueryDecl>,
    /// World-2 named `test` blocks (excluded from `semantic_digest`).
    pub tests: Vec<TestDecl>,
    /// Quick lookup of tape group declarations (for Lean `Has<Group>` lenses).
    pub tape_groups: BTreeMap<String, Vec<CoreTape>>,
    /// Structural overlap summary across all machines.
    pub overlaps: OverlapSummary,
    /// Topologically sorted source module metadata and content digests.
    pub modules: Vec<CoreModule>,
    /// Declaration namespace and name -> owning module identifier.
    pub decl_modules: DeclModules,
    /// Declarations explicitly marked `pub` (mapped to Lean `@[expose]`).
    pub pub_decls: BTreeSet<DeclKey>,
    /// Transitive static effect summary per function.
    pub fn_effects: BTreeMap<String, FnEffects>,
    /// 4-tier SCC recursion classification per function.
    pub fn_recursion: BTreeMap<String, RecursionClass>,
}

/// Sealed, statically validated `kayo-lang` Core-IR program.
///
/// Fields are private and readable via [`std::ops::Deref`]. The only ways to construct or modify a
/// [`CoreProgram`] are [`CoreProgram::seal`] and [`CoreProgram::try_reseal`], both of which
/// enforce [`verify_core`](super::lower::verify_core) and recompute derived analyses & digests.
#[derive(Debug, Clone, Serialize)]
#[serde(transparent)]
pub struct CoreProgram {
    data: CoreProgramData,
    #[serde(skip)]
    digests: Option<std::sync::Arc<super::core_hash::CoreDigestTable>>,
}

impl PartialEq for CoreProgram {
    fn eq(&self, other: &Self) -> bool {
        self.data == other.data
    }
}

impl Eq for CoreProgram {}

impl std::ops::Deref for CoreProgram {
    type Target = CoreProgramData;

    fn deref(&self) -> &Self::Target {
        &self.data
    }
}

impl CoreProgram {
    /// Verify all Core-IR invariants, sort & evaluate top-level constants, compute World-1 digest,
    /// run effect/recursion analyses, and lower the SMT plan before sealing.
    pub(crate) fn seal(data: CoreProgramData) -> Result<Self, super::LangError> {
        Self::seal_with_options(data, true)
    }

    /// Same as [`CoreProgram::seal`], optionally skipping Z3 law/bounds SMT plan lowering when
    /// `build_smt_plan` is `false` (still computing exact World-1 digest, static analyses,
    /// overlaps, and constant evaluation).
    pub(crate) fn seal_with_options(
        mut data: CoreProgramData,
        build_smt_plan: bool,
    ) -> Result<Self, super::LangError> {
        super::lower::order_and_check_const_cycles(&mut data)?;
        #[cfg(not(target_arch = "wasm32"))]
        let (verify_res, table, (fn_effects, fn_recursion)) = std::thread::scope(|s| {
            let hash_handle =
                s.spawn(|| std::sync::Arc::new(super::core_hash::compute_digest_table(&data)));
            let analyze_handle = s.spawn(|| super::analyze::compute_effects_and_recursion(&data));
            let verify_res = (|| -> Result<(), super::LangError> {
                super::lower::verify_core(&data)?;
                super::analyze::world2_order(&data)?;
                Ok(())
            })();
            let table = hash_handle.join().expect("digest table worker panicked");
            let analysis = analyze_handle.join().expect("analysis worker panicked");
            (verify_res, table, analysis)
        });
        #[cfg(target_arch = "wasm32")]
        let (verify_res, table, (fn_effects, fn_recursion)) = {
            let verify_res = (|| -> Result<(), super::LangError> {
                super::lower::verify_core(&data)?;
                super::analyze::world2_order(&data)?;
                Ok(())
            })();
            let table = std::sync::Arc::new(super::core_hash::compute_digest_table(&data));
            let analysis = super::analyze::compute_effects_and_recursion(&data);
            (verify_res, table, analysis)
        };
        verify_res?;
        data.semantic_digest = table.world1_digest.to_string();
        data.fn_effects = fn_effects;
        data.fn_recursion = fn_recursion;
        super::analyze::compute_module_digests_with_table(&mut data, &table);
        let mut sealed = Self {
            data,
            digests: Some(table),
        };
        let divergent: Vec<&str> = sealed
            .data
            .fns
            .iter()
            .filter(|f| {
                f.origin != FnOrigin::Synthesized
                    && matches!(
                        sealed.data.fn_recursion.get(&f.name),
                        Some(RecursionClass::Divergent)
                    )
            })
            .map(|f| f.name.as_str())
            .collect();
        if !divergent.is_empty() {
            return Err(super::LangError::refusal(
                "non-terminating-recursion",
                super::Span::default(),
                format!(
                    "recursive function(s) {} require `partial fn`, `#[decreases(...)]`, or structural recursion",
                    divergent.join(", ")
                ),
            ));
        }
        (sealed.data.smt, sealed.data.overlaps) = if build_smt_plan {
            super::smt_ir::Plan::lower(&sealed)
        } else {
            super::smt_ir::Plan::lower_overlaps_only(&sealed)
        };
        super::lower::eval_and_seal_consts(&sealed)?;
        Ok(sealed)
    }

    /// Apply a controlled transformation to a cloned [`CoreProgramData`] and re-seal it,
    /// verifying all Core-IR invariants and recomputing digests, effects, and SMT plans.
    ///
    /// # Errors
    /// Returns [`LangError`](super::LangError) if the mutated program violates any Core-IR
    /// invariant.
    pub fn try_reseal(
        &self,
        edit: impl FnOnce(&mut CoreProgramData),
    ) -> Result<Self, super::LangError> {
        let mut draft = self.data.clone();
        edit(&mut draft);
        Self::seal(draft)
    }

    /// Return a verified [`CoreProgram`] with replaced World-2 `tests` while preserving World-1
    /// digests, effects, recursion classes, and SMT plans.
    ///
    /// # Errors
    /// Returns [`LangError`](super::LangError) if any replacement test violates Core-IR invariants.
    pub fn with_tests(&self, tests: Vec<TestDecl>) -> Result<Self, super::LangError> {
        let mut draft = self.data.clone();
        draft.tests = tests;
        super::lower::verify_core(&draft)?;
        Ok(Self {
            data: draft,
            digests: self.digests.clone(),
        })
    }

    /// Consume this [`CoreProgram`] and return its owned [`CoreProgramData`] payload.
    #[must_use]
    pub fn into_data(self) -> CoreProgramData {
        self.data
    }

    /// Return the per-declaration Merkle-SCC digest table computed once during [`CoreProgram::seal`].
    #[must_use]
    pub fn digest_table(&self) -> super::core_hash::CoreDigestTable {
        self.digests.as_ref().map_or_else(
            || super::core_hash::compute_digest_table(self),
            |cached| (**cached).clone(),
        )
    }

    /// Borrow the cached per-declaration Merkle-SCC digest table computed during [`CoreProgram::seal`].
    #[must_use]
    pub fn digest_table_cached(&self) -> Option<&super::core_hash::CoreDigestTable> {
        self.digests.as_deref()
    }

    /// Compute the deterministic, alpha-invariant, order-independent World-1 BLAKE3 semantic
    /// digest (cache-isolated from World-2 `queries` and `tests`!).
    #[must_use]
    pub fn compute_world1_digest(&self) -> String {
        self.digests.as_ref().map_or_else(
            || super::core_hash::compute_digest_table(self).world1_digest.to_string(),
            |cached| cached.world1_digest.to_string(),
        )
    }
}

impl CoreMachine {
    #[doc(hidden)]
    #[must_use]
    pub fn state_tuple(&self, state: &str) -> &[TypeExpr] {
        if let Some(VariantKind::Tuple(ts)) = self
            .states
            .iter()
            .find(|v| v.name == state)
            .map(|v| &v.kind)
        {
            ts
        } else {
            &[]
        }
    }

    #[doc(hidden)]
    #[must_use]
    pub fn state_fields(&self, state: &str) -> &[FieldDecl] {
        if let Some(VariantKind::Struct(fs)) = self
            .states
            .iter()
            .find(|v| v.name == state)
            .map(|v| &v.kind)
        {
            fs
        } else {
            &[]
        }
    }
}

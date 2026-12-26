#![forbid(unsafe_code)]
//! Canonical sealed Core-IR for `kayo-lang`.
//!
//! All surface sugar (`tapes { ..Group }`, `tokens` spreads,
//! constructor-keyed `precedence { ... }`, `mapping` decode/encode synthesis, `states { ... }`
//! typestate resolution) is checked and elaborated ONCE into [`CoreProgram`] so all four sibling
//! backends (`SymbolicLayer`, `NativeLayer`, `LeanLayer`, `ToolingLayer`) consume one tiny,
//! verified representation.

pub use super::core_nodes::*;
pub use crate::lang::ast::{AdmittedStates, FormatDirective, FormatTarget};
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

    #[doc(hidden)]
    #[must_use]
    pub const fn binary(self, rhs: Self) -> Self {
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

    /// Parse a surface decimal float literal (with optional `f32`/`f64` suffix and `_` digit
    /// separators) into canonical IEEE-754 bit patterns with a single round-to-nearest-even
    /// rounding; magnitudes past the format range round to infinity.
    ///
    /// # Errors
    /// Returns an error string unless the literal is plain decimal syntax (no hex, `inf`, or
    /// `NaN` spellings).
    pub fn parse_decimal_bits(self, text: &str) -> Result<u64, String> {
        let stripped = text
            .strip_suffix("f32")
            .or_else(|| text.strip_suffix("f64"))
            .unwrap_or(text);
        let cleaned: String = stripped.chars().filter(|&c| c != '_').collect();
        let invalid = || format!("invalid {} literal `{text}`", self.label());
        if !is_decimal_float_syntax(&cleaned) {
            return Err(invalid());
        }
        match self {
            Self::F32 => cleaned
                .parse::<f32>()
                .map(|v| u64::from(kayo_native_rt::KayoF32::from_bits(v.to_bits()).to_bits()))
                .map_err(|_| invalid()),
            Self::F64 => cleaned
                .parse::<f64>()
                .map(|v| kayo_native_rt::KayoF64::from_bits(v.to_bits()).to_bits())
                .map_err(|_| invalid()),
        }
    }

    const fn label(self) -> &'static str {
        match self {
            Self::F32 => "F32",
            Self::F64 => "F64",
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

/// `[+-]? (digits ('.' digits?)? | '.' digits) ([eE] [+-]? digits)?`
fn is_decimal_float_syntax(text: &str) -> bool {
    let unsigned = text.strip_prefix(['+', '-']).unwrap_or(text);
    let (mantissa, exponent) = match unsigned.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e)),
        None => (unsigned, None),
    };
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let all_digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    let mantissa_ok =
        all_digits(whole) && all_digits(frac) && !(whole.is_empty() && frac.is_empty());
    let exponent_ok = exponent.is_none_or(|e| {
        let digits = e.strip_prefix(['+', '-']).unwrap_or(e);
        !digits.is_empty() && all_digits(digits) && e.parse::<i64>().is_ok()
    });
    mantissa_ok && exponent_ok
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

/// Sealed machine in Core-IR (all `..Group` spreads and `states { ... }` checks already resolved
/// and validated).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreMachine {
    /// Machine name.
    pub name: String,
    /// Generic machine that [`CoreProgram::instantiate`] made this instance from. Values of the
    /// instance print its name.
    #[serde(skip)]
    pub template: Option<Box<MachineTemplate>>,
    /// Generic parameters `<S: StepAbi, const N: Nat>`.
    pub generic_params: Vec<CoreGenericParam>,
    /// Implemented `abi` and/or `effect` interfaces (`: Iface1, Iface2`).
    pub ifaces: Vec<TypeExpr>,
    /// Allowed `extern hook` namespaces.
    pub hooks: Vec<String>,
    /// Optional emitted event type.
    pub emits: Option<TypeExpr>,
    /// Ordered, disjoint sealed tapes.
    pub tapes: Vec<CoreTape>,
    /// Consolidated typestate variants (empty if stateless machine).
    pub states: Vec<VariantDecl>,
    /// Sealed ordered rules.
    pub rules: Vec<RuleDecl>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
}

impl CoreMachine {
    /// Whether this machine has no mutable tapes, typestates, hook capabilities, or emitted events.
    #[must_use]
    pub fn is_stateless(&self) -> bool {
        self.tapes.is_empty()
            && self.states.is_empty()
            && self.hooks.is_empty()
            && self.emits.is_none()
    }

    /// Implemented `abi` interfaces (`IfaceKind::Abi`) in declaration order.
    pub fn abi_ifaces<'a>(
        &'a self,
        core: &'a CoreProgramData,
    ) -> impl Iterator<Item = &'a TypeExpr> + 'a {
        self.ifaces.iter().filter(|ty| core.is_abi_iface(ty))
    }

    /// Implemented `effect` interfaces (`IfaceKind::Effect`) in declaration order.
    pub fn effect_ifaces<'a>(
        &'a self,
        core: &'a CoreProgramData,
    ) -> impl Iterator<Item = &'a TypeExpr> + 'a {
        self.ifaces.iter().filter(|ty| core.is_effect_iface(ty))
    }

    /// First implemented `abi` interface (`IfaceKind::Abi`), skipping any `effect` interfaces.
    #[must_use]
    pub fn primary_abi<'a>(&'a self, core: &'a CoreProgramData) -> Option<&'a TypeExpr> {
        self.abi_ifaces(core).next()
    }

    /// Whether this machine implements at least one `effect` interface (`IfaceKind::Effect`).
    #[must_use]
    pub fn has_effect_iface(&self, core: &CoreProgramData) -> bool {
        self.effect_ifaces(core).next().is_some()
    }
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

/// The declared types of the generic machine that a machine instance is made from.
///
/// One instance serves every state set in its arguments. A reference to the instance has the sets
/// ([`AdmittedStates::in_args`]), and they restrict the types that mention the parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineTemplate {
    /// Name of the generic machine.
    pub name: String,
    /// Its generic parameters.
    pub params: Vec<String>,
    /// The arguments of the instance, in source types without state sets.
    pub args: Vec<TypeExpr>,
    /// The implemented `abi` and/or `effect` interfaces.
    pub ifaces: Vec<TypeExpr>,
    /// The declared type of each tape, in the order of [`CoreMachine::tapes`].
    pub tapes: Vec<TypeExpr>,
    /// The declared states.
    pub states: Vec<VariantDecl>,
    /// The declared event type.
    pub emits: Option<TypeExpr>,
    /// The declared signature of each rule, in the order of [`CoreMachine::rules`].
    pub rules: Vec<RuleSignature>,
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

impl CoreGrammarRule {
    /// Visits the guard and every item expression.
    pub fn for_each_expr<'a>(&'a self, mut f: impl FnMut(&'a Expr)) {
        if let Some(guard) = &self.guard {
            f(guard);
        }
        for item in &self.items {
            match item {
                GrammarItem::ByteRead {
                    len_expr: Some(e), ..
                } => f(e),
                GrammarItem::TypedNonTerm { args, .. } => args.iter().for_each(&mut f),
                GrammarItem::Lit(_)
                | GrammarItem::TokCap { .. }
                | GrammarItem::TokVariant { .. }
                | GrammarItem::NonTerm(_)
                | GrammarItem::ByteRead { len_expr: None, .. } => {}
            }
        }
    }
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
    #[doc(hidden)] pub runtime_cache: crate::lang::cst_runtime::CoreGrammarCache,
}

impl CoreGrammar {
    /// Iterates over every sealed production across all nonterminals (`nonterms[0]` first).
    pub fn all_rules(&self) -> impl Iterator<Item = &CoreGrammarRule> {
        self.nonterms.iter().flat_map(|nt| nt.rules.iter())
    }

    /// Construct a `CoreGrammar` with an empty lazy runtime cache (primarily for tests/builders).
    #[must_use]
    #[expect(clippy::too_many_arguments, reason = "full CoreGrammar test constructor")]
    pub fn with_fresh_cache(
        name: String,
        source_kind: GrammarSourceKind,
        ast_ty: String,
        tokens: Vec<CoreTokenSpec>,
        nonterms: Vec<CoreNonTerm>,
        token_dfas: BTreeMap<String, crate::lang::grammar_lr::TokenDfa>,
        lr_table: Option<Arc<crate::lang::grammar_lr::LrTable>>,
        format: Option<CoreFormatSpec>,
    ) -> Self {
        Self {
            name,
            source_kind,
            ast_ty,
            tokens,
            nonterms,
            token_dfas,
            lr_table,
            format,
            runtime_cache: crate::lang::cst_runtime::CoreGrammarCache::default(),
        }
    }

    /// Total number of sealed productions across all nonterminals.
    #[must_use]
    pub fn rule_count(&self) -> usize {
        self.nonterms.iter().map(|nt| nt.rules.len()).sum()
    }

    /// Resets the lazy compiled runtime and formatting policy cache (must be called after mutating
    /// grammar rules/precedence/tokens in place so stale `OnceLock` tables are never aliased).
    pub fn clear_runtime_cache(&mut self) {
        self.runtime_cache = crate::lang::cst_runtime::CoreGrammarCache::default();
    }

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

    /// Exhaustively checks whether two grammars can share a single Native `MutantSchemata`
    /// dispatch table (Tier-A LALR(1) grammars with identical name, source domain, and AST type).
    ///
    /// Destructures every `CoreGrammar` field without `..` so adding a field forces an explicit
    /// classification here.
    #[must_use]
    pub fn schemata_compatible(&self, other: &Self) -> bool {
        let Self {
            name: a_name,
            source_kind: a_src,
            ast_ty: a_ast,
            tokens: _,
            nonterms: _,
            token_dfas: _,
            lr_table: _,
            format: _,
            runtime_cache: _,
        } = self;
        let Self {
            name: b_name,
            source_kind: b_src,
            ast_ty: b_ast,
            tokens: _,
            nonterms: _,
            token_dfas: _,
            lr_table: _,
            format: _,
            runtime_cache: _,
        } = other;
        a_name == b_name
            && a_src == b_src
            && a_ast == b_ast
            && !self.is_data_dependent()
            && !other.is_data_dependent()
            && self.scanner_machine().is_none()
            && other.scanner_machine().is_none()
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
    /// Value of a linear `Int` initializer in `0..=i64::MAX`, recomputed at every seal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub nat_value: Option<u64>,
    /// Constants named by the type indices of this declaration, which hold their literal values.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub type_refs: BTreeSet<String>,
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
    /// World-1 BLAKE3 hex semantic digest (excludes World-2 queries and tests!).
    pub semantic_digest: String,
    /// Struct declarations.
    pub structs: Vec<StructDecl>,
    /// Enum declarations.
    pub enums: Vec<EnumDecl>,
    /// Constants (sealed in topological dependency order).
    pub consts: Vec<CoreConst>,
    /// Declared `effect` interfaces (every `kind` is [`IfaceKind::Effect`]).
    pub hooks: Vec<HookDecl>,
    /// Declared `abi` interfaces (every `kind` is [`IfaceKind::Abi`]).
    pub abis: Vec<CoreIface>,
    /// Pure & partial functions (including synthesized `mapping` `*_decode` / `*_encode`).
    pub fns: Vec<FnDecl>,
    /// Original bidirectional mappings (for Lean roundtrip proofs & metadata).
    pub mappings: Vec<MappingDecl>,
    /// Sealed concrete syntax grammars.
    pub grammars: Vec<CoreGrammar>,
    /// Sealed machines.
    pub machines: Vec<CoreMachine>,
    /// Named `law` obligations and `premise` assumptions.
    pub laws: Vec<LawDecl>,
    /// `law_group` declarations.
    pub law_groups: Vec<CoreLawGroup>,
    /// `use law_group` bindings.
    pub use_law_groups: Vec<CoreUseLawGroup>,
    /// `relation` declarations.
    pub relations: Vec<CoreRelation>,
    /// Standalone `refinement` declarations.
    pub refinements: Vec<CoreRefinement>,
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
    /// What each declaration synthesized by machine composition stands for.
    #[serde(skip)]
    pub origins: Box<CoreOrigins>,
    /// Constants named by the type indices of tests and of declarations without `type_refs`.
    #[serde(skip)]
    pub other_type_refs: BTreeSet<String>,
    /// Transitive static effect summary per function.
    pub fn_effects: BTreeMap<String, FnEffects>,
    /// 4-tier SCC recursion classification per function.
    pub fn_recursion: BTreeMap<String, RecursionClass>,
    /// BLAKE3 digest of the coverage site layout assigned at seal
    /// (`(fn, ordinal, kind)` in coverage pre-order).
    #[serde(skip)]
    pub cov_site_digest: [u8; 32],
}

impl CoreProgramData {
    /// Whether `ty` names a declared `abi` (`IfaceKind::Abi`) in this program.
    #[must_use]
    pub fn is_abi_iface(&self, ty: &TypeExpr) -> bool {
        matches!(
            ty,
            TypeExpr::Named(name, _)
                if self.abis.iter().any(|a| &a.name == name && a.kind == IfaceKind::Abi)
        )
    }

    /// Whether `ty` names a declared `effect` (`IfaceKind::Effect`) in this program.
    #[must_use]
    pub fn is_effect_iface(&self, ty: &TypeExpr) -> bool {
        matches!(
            ty,
            TypeExpr::Named(name, _)
                if self.hooks.iter().any(|h| &h.name == name && h.kind == IfaceKind::Effect)
        )
    }

    /// Constants that the type indices of any declaration or test name.
    #[must_use]
    pub fn type_index_consts(&self) -> BTreeSet<&str> {
        let ifaces = || self.hooks.iter().chain(&self.abis);
        let laws = (self.laws.iter())
            .chain(self.law_groups.iter().flat_map(|g| &g.laws))
            .chain(ifaces().flat_map(|h| &h.laws));
        (self.structs.iter().map(|d| &d.type_refs))
            .chain(self.enums.iter().map(|d| &d.type_refs))
            .chain(self.consts.iter().map(|d| &d.type_refs))
            .chain(self.fns.iter().map(|d| &d.type_refs))
            .chain(self.machines.iter().map(|d| &d.type_refs))
            .chain(self.refinements.iter().map(|d| &d.type_refs))
            .chain(self.queries.iter().map(|d| &d.type_refs))
            .chain(ifaces().map(|d| &d.type_refs))
            .chain(laws.map(|d| &d.type_refs))
            .chain([&self.other_type_refs])
            .flatten()
            .map(String::as_str)
            .collect()
    }

    /// Visits every root [`Expr`] embedded anywhere in this program (consts, function
    /// preconditions/measures/bodies, hook laws, grammar guards and item expressions, machine
    /// rule diffs/where-clauses/state-transitions/return-expressions, laws, queries, and tests
    /// including mock hook bindings).
    pub fn for_each_expr(&self, mut f: impl FnMut(&Expr)) {
        fn visit_law(body: &LawBody, f: &mut impl FnMut(&Expr)) {
            match body {
                LawBody::Expr(e)
                | LawBody::ForallVal { body: e, .. }
                | LawBody::Steps { body: e, .. }
                | LawBody::Runs { body: e, .. } => f(e),
            }
        }
        let Self {
            semantic_digest: _,
            structs: _,
            enums: _,
            consts,
            hooks,
            abis,
            fns,
            mappings: _,
            grammars,
            machines,
            laws,
            law_groups,
            use_law_groups: _,
            relations: _,
            refinements,
            queries,
            tests,
            tape_groups: _,
            overlaps: _,
            modules: _,
            decl_modules: _,
            pub_decls: _,
            origins: _,
            other_type_refs: _,
            fn_effects: _,
            fn_recursion: _,
            cov_site_digest: _,
        } = self;
        for c in consts {
            f(&c.value);
        }
        for h in hooks.iter().chain(abis) {
            for l in &h.laws {
                visit_law(&l.body, &mut f);
            }
        }
        for func in fns {
            if let Some(req) = &func.requires {
                f(req);
            }
            if let Some(dec) = &func.decreases {
                f(dec);
            }
            f(&func.body);
        }
        for g in grammars {
            for r in g.all_rules() {
                r.for_each_expr(&mut f);
            }
        }
        for m in machines {
            for r in &m.rules {
                r.for_each_expr(&mut f);
            }
        }
        for l in laws.iter().chain(law_groups.iter().flat_map(|g| &g.laws)) {
            visit_law(&l.body, &mut f);
        }
        for r in refinements {
            if let Some(e) = &r.map_expr {
                f(e);
            }
        }
        for q in queries {
            f(&q.body);
        }
        for t in tests {
            for h in &t.hook_binds {
                for a in &h.args {
                    f(a);
                }
                f(&h.result);
            }
            f(&t.body);
        }
    }
}

/// Reserved prefix for compiler-synthesized stateless effect handler wrapper functions.
pub const SYNTH_TOOL_FN_PREFIX: &str = "__tool__";

/// Injective canonical name for the synthetic function generated for stateless effect handler
/// `machine`'s rule `rule`.
#[must_use]
pub fn synthesized_tool_fn_name(machine: &str, rule: &str) -> String {
    format!(
        "{SYNTH_TOOL_FN_PREFIX}{}_{}__{}_{}",
        machine.len(),
        machine,
        rule.len(),
        rule
    )
}

/// Returns `true` when `f` is a compiler-synthesized `__tool__` stateless effect wrapper function.
#[must_use]
pub fn is_synthesized_tool_fn(f: &FnDecl) -> bool {
    f.origin == FnOrigin::Synthesized && f.name.starts_with(SYNTH_TOOL_FN_PREFIX)
}

impl CoreProgramData {
    /// Iterates over World-1 functions, excluding synthesized `__tool__` handler wrappers.
    pub fn world1_fns(&self) -> impl Iterator<Item = &FnDecl> {
        self.fns.iter().filter(|f| !is_synthesized_tool_fn(f))
    }

    /// Looks up the compiler-synthesized stateless tool wrapper function for `(machine, rule)`.
    #[must_use]
    pub fn synthesized_tool_fn(&self, machine: &str, rule: &str) -> Option<&FnDecl> {
        let name = synthesized_tool_fn_name(machine, rule);
        self.fns
            .iter()
            .find(|f| f.origin == FnOrigin::Synthesized && f.name == name)
    }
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
    #[serde(skip)]
    inherited_recursion: Option<Arc<BTreeMap<String, RecursionClass>>>,
    #[serde(skip)]
    executable: ExecutableCache,
    #[serde(skip)]
    lean_structural: LeanStructuralCache,
}

/// A function component that Lean 4 defines as one `mutual` block by structural recursion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanStructuralScc {
    /// The member functions in name order, each with the index of its decreasing parameter.
    pub members: Vec<(String, usize)>,
}

/// Lazily computed [`CoreProgram::lean_structural_sccs`].
///
/// It is derived data: a clone starts empty, and it never takes part in comparison or output.
#[derive(Default)]
struct LeanStructuralCache(std::sync::OnceLock<Vec<LeanStructuralScc>>);

impl Clone for LeanStructuralCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl std::fmt::Debug for LeanStructuralCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("LeanStructuralCache")
    }
}

/// Lazily computed [`CoreProgram::executable`]; `None` when the program is its own closed form.
///
/// It is derived data: a clone starts empty, and it never takes part in comparison or output.
#[derive(Default)]
struct ExecutableCache(
    std::sync::OnceLock<Result<Option<Box<CoreProgram>>, super::LangError>>,
);

impl Clone for ExecutableCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl std::fmt::Debug for ExecutableCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ExecutableCache")
    }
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
        data: CoreProgramData,
        build_smt_plan: bool,
    ) -> Result<Self, super::LangError> {
        Self::seal_with_table(data, build_smt_plan, None, None)
    }

    /// Seals the closed form `data` of `self`, without an SMT plan.
    ///
    /// Specialization can turn the self-calls of `f<A, B>` that swap its arguments into a cycle of
    /// two instances without a checked decrease. `recursion` has the class that the seal of `self`
    /// admitted for the source of every function, and a function without a class of its own
    /// inherits it.
    pub(crate) fn seal_executable(
        &self,
        mut data: CoreProgramData,
        recursion: &BTreeMap<String, RecursionClass>,
    ) -> Result<Self, super::LangError> {
        Self::refresh_mutated_grammars(&self.data.grammars, &mut data.grammars);
        let sealed =
            Self::seal_with_table(data, false, None, Some(Arc::new(recursion.clone())))?;
        let _ = sealed.executable.0.set(Ok(None));
        Ok(sealed)
    }

    /// The closed program that every backend executes: without generic machines, const parameters
    /// or functions that depend on one, each replaced by the instances that the non-generic
    /// declarations reach. Functions that are generic only in types stay polymorphic.
    ///
    /// It is computed once per program, without an SMT plan, and is `self` when nothing is generic
    /// in this sense.
    ///
    /// # Errors
    ///
    /// Returns a refusal for a const argument without a value in range (`const-nat-out-of-range`),
    /// for more than [`MAX_INSTANCES`](super::instantiate::MAX_INSTANCES) machine and function
    /// instances (`instantiation-limit`), for an instance name that is already declared
    /// (`instantiate-name-collision`), for a use of a generic declaration that has no closed
    /// instance (`instantiate-open-argument`), or for any Core-IR invariant that the result
    /// violates.
    pub fn executable(&self) -> Result<&Self, super::LangError> {
        match self.executable.0.get_or_init(|| Ok(self.close()?.map(Box::new))) {
            Ok(closed) => Ok(closed.as_deref().unwrap_or(self)),
            Err(e) => Err(e.clone()),
        }
    }

    /// The multi-member function components that satisfy rules 1 to 6 of
    /// [`classify_lean_structural_scc`](super::analyze::classify_lean_structural_scc), in
    /// dependency order. It is computed once per program.
    #[must_use]
    pub fn lean_structural_sccs(&self) -> &[LeanStructuralScc] {
        self.lean_structural
            .0
            .get_or_init(|| super::analyze::classify_lean_structural_sccs(&self.data))
    }

    fn seal_with_table(
        mut data: CoreProgramData,
        _build_smt_plan: bool,
        precomputed: Option<super::core_hash::CoreDigestTable>,
        inherited: Option<Arc<BTreeMap<String, RecursionClass>>>,
    ) -> Result<Self, super::LangError> {
        super::lower::order_and_check_const_cycles(&mut data)?;
        super::const_eval::refresh_nat_values(&mut data);
        data.origins.retain_declared(&data.structs, &data.enums, &data.fns);
        data.cov_site_digest = super::coverage::assign_cov_sites(&mut data.fns);
        let (verify_res, (table, analysis)) = kayo_par::join(
            || -> Result<(), super::LangError> {
                super::core_hash::verify_owned(&data)?;
                super::lower::verify_core(&data)?;
                super::analyze::world2_order(&data)?;
                Ok(())
            },
            || {
                kayo_par::join(
                    || {
                        std::sync::Arc::new(precomputed.unwrap_or_else(|| {
                            super::core_hash::compute_digest_table(&data)
                        }))
                    },
                    || super::analyze::compute_effects_and_recursion(&data),
                )
            },
        );
        verify_res?;
        data.semantic_digest = table.world1_digest.to_string();
        data.fn_effects = analysis.fn_effects;
        data.fn_recursion = analysis.fn_recursion;
        let inherited_recursion = if let Some(classes) = inherited {
            let mut used = BTreeMap::new();
            for (name, class) in &mut data.fn_recursion {
                if *class == RecursionClass::Divergent
                    && let Some(admitted) = classes.get(name)
                {
                    class.clone_from(admitted);
                    used.insert(name.clone(), admitted.clone());
                }
            }
            if used.is_empty() {
                None
            } else if *classes == used {
                Some(classes)
            } else {
                Some(Arc::new(used))
            }
        } else {
            None
        };
        super::analyze::compute_module_digests_with_table(&mut data, &table);
        let mut sealed = Self {
            data,
            digests: Some(table),
            inherited_recursion,
            executable: ExecutableCache::default(),
            lean_structural: LeanStructuralCache::default(),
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
                    "recursive function(s) {} have no checked decrease: recurse structurally, use `#[decreases(...)]` on a function that only calls itself, or mark every function in the cycle `partial fn`",
                    divergent.join(", ")
                ),
            ));
        }
        if !analysis.cyclic_grammars.is_empty() {
            return Err(super::LangError::refusal(
                "non-terminating-recursion",
                super::Span::default(),
                format!(
                    "grammar(s) {} evaluate themselves through their own guards, item expressions, or scanner rules",
                    Vec::from_iter(analysis.cyclic_grammars).join(", ")
                ),
            ));
        }
        sealed.data.overlaps = super::analyze::compute_syntactic_overlaps(&sealed.data);
        super::lower::eval_and_seal_consts(&sealed)?;
        Ok(sealed)
    }

    fn refresh_mutated_grammars(old: &[CoreGrammar], draft: &mut [CoreGrammar]) {
        for g in draft {
            let old_match = old.iter().find(|og| og.name == g.name);
            let unchanged = old_match.is_some_and(|og| {
                super::core_hash::canon_core_grammar(og) == super::core_hash::canon_core_grammar(g)
                    && og.nonterms == g.nonterms
                    && og.tokens == g.tokens
            });
            if !unchanged {
                g.token_dfas.clear();
                for tok in &g.tokens {
                    if let Ok(dfa) = super::grammar_lr::compile_token_dfa(&tok.pattern) {
                        g.token_dfas.insert(tok.name.clone(), dfa);
                    }
                }
                g.lr_table = None;
                if !g.nonterms.is_empty() && g.source_kind != GrammarSourceKind::Bytes {
                    g.lr_table = Some(super::grammar_lr::cached_lalr1_table(g));
                }
                g.clear_runtime_cache();
            } else if old_match.is_some_and(|og| og != g) {
                // World-2 `format` (or direct `token_dfas`/`lr_table` edits) must still break
                // `Arc<OnceLock<...>>` aliasing on `runtime_cache` while untouched siblings keep
                // their warm compiled runtime.
                g.clear_runtime_cache();
            }
        }
    }

    /// Recomputes the `nat_value` of every constant of the edited `draft`, and refuses an edit that
    /// changes a value that type indices hold as a literal: the indices would keep the old value.
    fn refresh_type_index_consts(
        &self,
        draft: &mut CoreProgramData,
    ) -> Result<(), super::LangError> {
        super::const_eval::refresh_nat_values(draft);
        if draft.consts == self.data.consts {
            return Ok(());
        }
        let used = draft.type_index_consts();
        let old: BTreeMap<&str, Option<u64>> =
            self.data.consts.iter().map(|c| (c.name.as_str(), c.nat_value)).collect();
        match draft.consts.iter().find(|c| {
            used.contains(c.name.as_str())
                && old.get(c.name.as_str()).is_some_and(|value| *value != c.nat_value)
        }) {
            None => Ok(()),
            Some(c) => Err(super::LangError::refusal(
                "invalid-core",
                super::Span::default(),
                format!("the edit changes `const {}`, whose value indexes a type", c.name),
            )),
        }
    }

    fn unchanged_inherited_recursion(
        &self,
        draft: &CoreProgramData,
    ) -> Option<Arc<BTreeMap<String, RecursionClass>>> {
        let inherited = self.inherited_recursion.as_ref()?;
        let mut kept = BTreeMap::new();
        for (name, class) in inherited.iter() {
            let old = self.data.fns.iter().find(|f| f.name == *name);
            let new = draft.fns.iter().find(|f| f.name == *name);
            if old.is_some() && old == new {
                kept.insert(name.clone(), class.clone());
            }
        }
        if kept.is_empty() {
            None
        } else if kept.len() == inherited.len() {
            Some(Arc::clone(inherited))
        } else {
            Some(Arc::new(kept))
        }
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
        self.refresh_type_index_consts(&mut draft)?;
        Self::refresh_mutated_grammars(&self.data.grammars, &mut draft.grammars);
        let inherited = self.unchanged_inherited_recursion(&draft);
        Self::seal_with_table(draft, true, None, inherited)
    }

    /// Same as [`CoreProgram::try_reseal`], leaving the SMT plan without laws, bounds and pairs.
    ///
    /// Digests, verification, effects, overlaps and constants equal those of
    /// [`CoreProgram::try_reseal`]. The result must be resealed before it is passed to a prover.
    ///
    /// # Errors
    /// Returns [`LangError`](super::LangError) if the mutated program violates any Core-IR
    /// invariant.
    pub fn try_reseal_without_smt_plan(
        &self,
        mutate: impl FnOnce(&mut CoreProgramData),
    ) -> Result<Self, super::LangError> {
        let mut draft = self.data.clone();
        mutate(&mut draft);
        self.refresh_type_index_consts(&mut draft)?;
        Self::refresh_mutated_grammars(&self.data.grammars, &mut draft.grammars);
        let inherited = self.unchanged_inherited_recursion(&draft);
        Self::seal_with_table(draft, false, None, inherited)
    }

    /// Same contract and result as [`CoreProgram::try_reseal`],
    /// but rehashes only the World-1 declarations the edit actually changed.
    ///
    /// Changed declarations are found by structural comparison against `self`;
    /// unchanged ones reuse their cached interface/semantic digests and dependencies,
    /// and the Merkle-SCC stage reruns so every transitive digest in the
    /// reverse-dependency closure of the edit is recomputed.
    /// Verification, effects, recursion classes, module digests, coverage sites,
    /// the SMT plan and constants still run in full.
    /// Adding or removing a declaration, changing an interface digest,
    /// or a missing cached digest table falls back to a full seal.
    ///
    /// # Errors
    /// Returns [`LangError`](super::LangError) if the mutated program violates any Core-IR
    /// invariant.
    pub fn reseal_delta(
        &self,
        edit: impl FnOnce(&mut CoreProgramData),
    ) -> Result<Self, super::LangError> {
        let mut draft = self.data.clone();
        edit(&mut draft);
        self.refresh_type_index_consts(&mut draft)?;
        Self::refresh_mutated_grammars(&self.data.grammars, &mut draft.grammars);
        let delta = self.digests.as_deref().and_then(|old| {
            let changed = super::core_hash::changed_decl_keys(&self.data, &draft);
            super::core_hash::compute_digest_table_delta(&draft, old, &changed)
        });
        let inherited = self.unchanged_inherited_recursion(&draft);
        Self::seal_with_table(draft, true, delta, inherited)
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
            inherited_recursion: self.inherited_recursion.clone(),
            executable: ExecutableCache::default(),
            lean_structural: LeanStructuralCache::default(),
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

    /// Resolves a machine by exact name, falling back to a unique monomorphized instance whose
    /// [`CoreMachine::source_name`] equals `name` (returning `None` if zero or multiple instances
    /// match).
    #[must_use]
    pub fn resolve_machine(&self, name: &str) -> Option<&CoreMachine> {
        if let Some(exact) = self.data.machines.iter().find(|m| m.name == name) {
            return Some(exact);
        }
        let mut by_source = self
            .data
            .machines
            .iter()
            .filter(|m| m.source_name() == name);
        let first = by_source.next()?;
        by_source.next().is_none().then_some(first)
    }
}

impl CoreMachine {
    /// Name of the machine in source: its template if it is an instance.
    #[must_use]
    pub fn source_name(&self) -> &str {
        self.template.as_ref().map_or(&self.name, |t| &t.name)
    }

    /// Name of the machine that owns this machine's state enum: the machine itself, since every
    /// machine declares its own `states` block. `machines` is accepted for call-site stability.
    #[must_use]
    pub fn state_enum<'a>(&'a self, _machines: &'a [Self]) -> &'a str {
        &self.name
    }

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

#[cfg(test)]
mod float_literal_tests {
    use super::{FloatWidth, is_decimal_float_syntax};

    #[test]
    fn decimal_syntax_is_strict() {
        for ok in ["0", "1.5", "1.", ".5", "-0.0", "+2e10", "6.02E+23", "1e-7", "007.250"] {
            assert!(is_decimal_float_syntax(ok), "`{ok}` is decimal");
        }
        for bad in [
            "", ".", "-", "e5", ".e5", "1e", "1e+", "1.2.3", "0x1p3", "0x10", "inf", "-inf",
            "infinity", "NaN", "nan", "1e5.0", "1 ", " 1", "1_0", "--1", "+-1", "١",
            "1.0e9223372036854775808",
        ] {
            assert!(!is_decimal_float_syntax(bad), "`{bad}` is not decimal");
        }
    }

    #[test]
    fn normal_decimals_round_to_nearest_even() {
        assert_eq!(FloatWidth::F64.parse_decimal_bits("1.5"), Ok(1.5_f64.to_bits()));
        assert_eq!(FloatWidth::F64.parse_decimal_bits("0.1f64"), Ok(0.1_f64.to_bits()));
        assert_eq!(
            FloatWidth::F32.parse_decimal_bits("0.1f32"),
            Ok(u64::from(0.1_f32.to_bits()))
        );
        assert_eq!(FloatWidth::F64.parse_decimal_bits("-0.0"), Ok((-0.0_f64).to_bits()));
        assert_eq!(FloatWidth::F64.parse_decimal_bits("1e400"), Ok(f64::INFINITY.to_bits()));
        assert_eq!(
            FloatWidth::F32.parse_decimal_bits("-1e39"),
            Ok(u64::from(f32::NEG_INFINITY.to_bits()))
        );
        assert_eq!(FloatWidth::F64.parse_decimal_bits("1e-400"), Ok(0.0_f64.to_bits()));
        assert_eq!(
            FloatWidth::F32.parse_decimal_bits("16777217"),
            Ok(u64::from(16_777_216_f32.to_bits())),
            "f32 tie rounds to even"
        );
        assert_eq!(
            FloatWidth::F32.parse_decimal_bits("1.00000017881393432617187499"),
            Ok(u64::from(1.000_000_1_f32.to_bits())),
            "single decimal->f32 rounding, not via f64"
        );
    }

    #[test]
    fn underscores_are_digit_separators() {
        assert_eq!(FloatWidth::F64.parse_decimal_bits("1_000.25"), Ok(1000.25_f64.to_bits()));
        assert_eq!(FloatWidth::F64.parse_decimal_bits("1_0e1_0"), Ok(1e11_f64.to_bits()));
        assert!(FloatWidth::F64.parse_decimal_bits("_").is_err());
        assert!(FloatWidth::F64.parse_decimal_bits("_._").is_err());
    }

    #[test]
    fn hex_nan_and_inf_spellings_are_rejected() {
        for width in [FloatWidth::F32, FloatWidth::F64] {
            for bad in ["0x1p3", "0x1.8p1f64", "inf", "-inf", "infinity", "NaN", "nanf32", "+Inf"] {
                let err = width.parse_decimal_bits(bad).expect_err(bad);
                assert!(err.contains(bad), "error `{err}` names the literal");
            }
        }
        assert!(FloatWidth::F32.parse_decimal_bits("1.0").is_ok());
    }
}

#[cfg(test)]
mod reseal_without_smt_plan_tests {
    use crate::lang::elaborate_spec;

    #[test]
    fn only_the_smt_plan_differs_from_a_full_reseal() {
        let base = elaborate_spec(
            "const K: U8 = 3;
             fn inc(x: U8) -> U8 { x + K }
             machine M {
                 tapes { x: U8, }
                 rule low { x: n => n + 1, } where { requires n < 9; }
                 rule high { x: n => n - 1, } where { requires n > 5; }
             }
             law inc_grows: forall x: U8. x > 100 || inc(x) > x;
             test t { inc(1) }",
        )
        .expect("elaborate");
        let edit = |d: &mut super::CoreProgramData| {
            d.consts[0].value =
                super::Expr::Int(4, super::CoreTy::Int(super::IntWidth::U8));
        };
        let full = base.try_reseal(edit).expect("full reseal");
        let light = base.try_reseal_without_smt_plan(edit).expect("light reseal");
        assert_ne!(light.semantic_digest, base.semantic_digest);
        assert_eq!(light.compute_world1_digest(), full.compute_world1_digest());
        assert_eq!(light.overlaps, full.overlaps);
        assert_eq!(light, full);

        let invalid = |d: &mut super::CoreProgramData| {
            let duplicate = d.fns[0].clone();
            d.fns.push(duplicate);
        };
        assert_eq!(
            base.try_reseal_without_smt_plan(invalid).expect_err("duplicate").to_string(),
            base.try_reseal(invalid).expect_err("duplicate").to_string()
        );
    }
}

#[cfg(test)]
mod reseal_delta_tests {
    use std::collections::BTreeSet;

    use super::{CoreProgram, CoreProgramData};
    use crate::lang::ast::{DeclKey, DeclNamespace};
    use crate::lang::core_hash::{changed_decl_keys, compute_digest_table_delta};
    use crate::lang::elaborate_spec;

    const SPEC: &str = r"
enum Shape { Dot, Line(Int) }
const K: Int = 3;
const J: Int = 4;
fn inc(x: Int) -> Int { x + K }
fn dbl(x: Int) -> Int { x * 2 }
fn uses_inc(a: Int) -> Int { inc(a) + 1 }
fn leaf(a: Int) -> Int { a - 1 }
fn unused_helper(a: Int) -> Int { a }
fn len(s: Shape) -> Int { match s { Shape::Dot => 0, Shape::Line(n) => n } }
test t { uses_inc(1) == 5 }
";

    fn base() -> CoreProgram {
        elaborate_spec(SPEC).expect("elaborate reseal_delta fixture")
    }

    fn value(name: &str) -> DeclKey {
        (DeclNamespace::Value, name.to_owned())
    }

    fn take_body_of(d: &mut CoreProgramData, from: &str, into: &str) {
        let body = d.fns.iter().find(|f| f.name == from).expect("source fn").body.clone();
        d.fns.iter_mut().find(|f| f.name == into).expect("target fn").body = body;
    }

    fn assert_delta_equals_full(base: &CoreProgram, edit: fn(&mut CoreProgramData)) {
        let full = base.try_reseal(edit).expect("full reseal");
        let delta = base.reseal_delta(edit).expect("delta reseal");
        assert_eq!(delta.data, full.data, "sealed payload differs");
        assert_eq!(
            delta.digest_table_cached(),
            full.digest_table_cached(),
            "digest table differs"
        );
        assert_eq!(delta.semantic_digest, full.semantic_digest);
        assert_eq!(delta.cov_site_digest, full.cov_site_digest);
        assert_eq!(delta.fn_effects, full.fn_effects);
        assert_eq!(delta.fn_recursion, full.fn_recursion);

        let mut draft = base.data.clone();
        edit(&mut draft);
        let changed = changed_decl_keys(&base.data, &draft);
        let old = base.digest_table_cached().expect("sealed base caches its digest table");
        let new = full.digest_table_cached().expect("sealed program caches its digest table");
        let moved: BTreeSet<DeclKey> = new
            .defs
            .iter()
            .filter(|(k, d)| old.defs.get(*k).map(|o| o.transitive) != Some(d.transitive))
            .map(|(k, _)| k.clone())
            .collect();
        assert!(
            moved.is_subset(&old.reverse_closure(&changed)),
            "moved {moved:?} escapes the reverse closure of {changed:?}"
        );
    }

    #[test]
    fn reseal_delta_equals_seal_for_a_body_edit() {
        let base = base();
        let edit = |d: &mut CoreProgramData| take_body_of(d, "dbl", "inc");
        assert_delta_equals_full(&base, edit);

        let mut draft = base.data.clone();
        edit(&mut draft);
        let changed = changed_decl_keys(&base.data, &draft);
        assert_eq!(changed, BTreeSet::from([value("inc")]));
        let old = base.digest_table_cached().expect("digest table");
        assert!(
            compute_digest_table_delta(&draft, old, &changed).is_some(),
            "a body-only edit must take the incremental path"
        );
        let dependents = old.reverse_closure(&changed);
        assert!(dependents.contains(&value("uses_inc")));
        assert!(!dependents.contains(&value("leaf")));
        assert!(!dependents.contains(&value("dbl")));

        let delta = base.reseal_delta(edit).expect("delta reseal");
        let new = delta.digest_table_cached().expect("digest table");
        assert_ne!(new.defs[&value("inc")].semantic, old.defs[&value("inc")].semantic);
        assert_ne!(new.defs[&value("uses_inc")].transitive, old.defs[&value("uses_inc")].transitive);
        assert_eq!(new.defs[&value("leaf")], old.defs[&value("leaf")]);
        assert!(
            !new.direct_deps[&value("inc")].contains(&(DeclNamespace::Constant, "K".to_owned())),
            "the edited body no longer reads K"
        );
    }

    #[test]
    fn reseal_delta_equals_seal_for_a_const_edit() {
        let base = base();
        assert_delta_equals_full(&base, |d| {
            let j = d.consts.iter().find(|c| c.name == "J").expect("J").value.clone();
            d.consts.iter_mut().find(|c| c.name == "K").expect("K").value = j;
        });
    }

    #[test]
    fn reseal_delta_equals_seal_for_noop_and_world2_edits() {
        let base = base();
        assert_delta_equals_full(&base, |_| {});
        assert_delta_equals_full(&base, |d| d.tests.clear());
        let unchanged = base.reseal_delta(|_| {}).expect("noop delta");
        assert_eq!(unchanged.data, base.data);
        assert_eq!(unchanged.digest_table_cached(), base.digest_table_cached());
    }

    #[test]
    fn reseal_delta_falls_back_to_a_full_seal_when_declarations_come_or_go() {
        let base = base();
        let remove = |d: &mut CoreProgramData| d.fns.retain(|f| f.name != "unused_helper");
        let mut draft = base.data.clone();
        remove(&mut draft);
        let changed = changed_decl_keys(&base.data, &draft);
        assert_eq!(changed, BTreeSet::from([value("unused_helper")]));
        let old = base.digest_table_cached().expect("digest table");
        assert!(compute_digest_table_delta(&draft, old, &changed).is_none());
        assert_delta_equals_full(&base, remove);

        let duplicate = |d: &mut CoreProgramData| {
            let copy = d.fns.iter().find(|f| f.name == "leaf").expect("leaf").clone();
            d.fns.push(copy);
        };
        let mut draft = base.data.clone();
        duplicate(&mut draft);
        assert!(
            compute_digest_table_delta(&draft, old, &changed_decl_keys(&base.data, &draft)).is_none(),
            "a duplicated name must not reuse cached digests"
        );
        assert_eq!(
            base.reseal_delta(duplicate).is_ok(),
            base.try_reseal(duplicate).is_ok(),
            "delta and full seal must agree on accepting a duplicated declaration"
        );
    }

    #[test]
    fn reseal_delta_reports_the_same_refusal_as_a_full_seal() {
        let base = base();
        let break_it = |d: &mut CoreProgramData| take_body_of(d, "uses_inc", "inc");
        let full = base.try_reseal(break_it).map(|_| ()).map_err(|e| e.to_string());
        let delta = base.reseal_delta(break_it).map(|_| ()).map_err(|e| e.to_string());
        assert!(full.is_err(), "unbounded self-recursion through `inc` must be refused");
        assert_eq!(delta, full);
    }

    #[test]
    fn reseal_invalidates_runtime_cache_on_format_only_grammar_mutation() {
        let src = r#"
enum NumAst { Lit(Int) }
tokens NumLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar NumG: NumLex <-> NumAst {
    Num(n) <-> NumAst::Lit(n);
}
grammar SiblingG: NumLex <-> NumAst {
    Num(n) <-> NumAst::Lit(n);
}
"#;
        let parsed = crate::lang::parser::parse_program(src).expect("parse");
        let core = crate::lang::check_and_elaborate(&parsed).expect("elaborate");
        // Populate cached runtime & fmt policy on both grammars before resealing.
        let orig_policy = core.grammars[0].fmt_policy_blake3();
        let orig_sibling_rt = core.grammars[1].runtime_cache.runtime(&core.grammars[1]);
        let mutated = core
            .reseal_delta(|d| {
                d.grammars[0].format = Some(super::CoreFormatSpec {
                    directives: vec![super::CoreFormatDirective::TightBefore(vec![",".to_owned()])],
                });
            })
            .expect("reseal format-only mutation");
        let new_policy = mutated.grammars[0].fmt_policy_blake3();
        assert_ne!(
            orig_policy, new_policy,
            "format-only grammar mutation must invalidate cached fmt_policy_blake3"
        );
        // Unchanged sibling grammar preserves its warm compiled runtime across reseal.
        let new_sibling_rt = mutated.grammars[1].runtime_cache.runtime(&mutated.grammars[1]);
        assert!(
            std::sync::Arc::ptr_eq(&orig_sibling_rt, &new_sibling_rt),
            "unchanged sibling grammar should keep its warm CompiledGrammarRuntime across reseal"
        );
        // Alpha-renaming a capture variable (`n -> renamed_n`) is invariant under `canon_core_grammar`
        // but must still invalidate `runtime_cache` so `child_bindings` updates cleanly.
        let orig_rt = core.grammars[0].runtime_cache.runtime(&core.grammars[0]);
        let renamed = core
            .reseal_delta(|d| {
                let rename_rule = |r: &mut super::CoreGrammarRule| {
                    for item in &mut r.items {
                        if let super::GrammarItem::TokCap { var, .. } = item {
                            *var = "renamed_n".to_owned();
                        }
                    }
                    if let super::GrammarRhs::Ctor { args, .. } = &mut r.rhs {
                        args[0] = "renamed_n".to_owned();
                    }
                };
                if let Some(nt) = d.grammars[0].nonterms.first_mut()
                    && let Some(r) = nt.rules.first_mut()
                {
                    rename_rule(r);
                }
            })
            .expect("reseal capture rename");
        let renamed_rt = renamed.grammars[0].runtime_cache.runtime(&renamed.grammars[0]);
        assert!(
            !std::sync::Arc::ptr_eq(&orig_rt, &renamed_rt),
            "alpha-renaming capture variable must invalidate cached CompiledGrammarRuntime"
        );
        assert!(
            renamed_rt
                .prod_meta
                .iter()
                .any(|m| m.child_bindings.iter().any(|b| b.as_deref() == Some("renamed_n"))),
            "alpha-renaming capture variable must update cached child_bindings"
        );
        // Original CoreProgram's cached runtime must remain completely untouched.
        assert_eq!(core.grammars[0].fmt_policy_blake3(), orig_policy);
    }

    #[test]
    fn executable_reseal_preserves_inherited_recursion_without_masking_new_divergence() {
        let src = r"
#[decreases(k)]
fn swap<const A: Nat, const B: Nat>(k: U8) -> Int {
    if (k == 0) { A } else { swap::<B, A>(k - 1) }
}
fn plain(x: Int) -> Int { x }
test t { swap::<1, 2>(3) + plain(1) }
";
        let parsed = crate::lang::parser::parse_program(src).expect("parse");
        let core = crate::lang::check_and_elaborate(&parsed).expect("elaborate");
        let exe = core.executable().expect("closes");

        exe.try_reseal(|_| {}).expect("try_reseal preserves inherited recursion");
        exe.try_reseal_without_smt_plan(|_| {})
            .expect("try_reseal_without_smt_plan preserves inherited recursion");
        exe.reseal_delta(|_| {})
            .expect("reseal_delta preserves inherited recursion");
        exe.with_tests(vec![])
            .expect("with_tests")
            .try_reseal(|_| {})
            .expect("try_reseal after with_tests preserves inherited recursion");

        let make_plain_diverge = |d: &mut super::CoreProgramData| {
            let f = d
                .fns
                .iter_mut()
                .find(|f| f.name == "plain")
                .expect("plain fn");
            let x_var = super::CoreExpr::Var(
                super::VarId {
                    id: f.params[0].id,
                    name_hint: f.params[0].name.clone(),
                },
                super::CoreTy::Int(super::IntWidth::Int),
            );
            f.body = super::CoreExpr::Call {
                builtin: None,
                target: super::CalleeTarget::Fn("plain".to_owned()),
                callee: "plain".to_owned(),
                generic_args: Vec::new(),
                args: vec![x_var],
                result_ty: super::CoreTy::Int(super::IntWidth::Int),
            };
        };
        let err_exe = exe
            .try_reseal(make_plain_diverge)
            .expect_err("newly divergent non-inherited fn in executable must be refused");
        assert_eq!(err_exe.refusal_code(), Some("non-terminating-recursion"));

        let err_core = core
            .try_reseal(make_plain_diverge)
            .expect_err("newly divergent fn in base program must be refused");
        assert_eq!(err_core.refusal_code(), Some("non-terminating-recursion"));

        let break_swap = |d: &mut super::CoreProgramData| {
            let f = d
                .fns
                .iter_mut()
                .find(|f| f.name == "swap__1__2")
                .expect("swap__1__2 fn");
            f.decreases = None;
            let k_var = super::CoreExpr::Var(
                super::VarId {
                    id: f.params[0].id,
                    name_hint: f.params[0].name.clone(),
                },
                super::CoreTy::Int(super::IntWidth::U8),
            );
            f.body = super::CoreExpr::Call {
                builtin: None,
                target: super::CalleeTarget::Fn("swap__2__1".to_owned()),
                callee: "swap__2__1".to_owned(),
                generic_args: Vec::new(),
                args: vec![k_var],
                result_ty: super::CoreTy::Int(super::IntWidth::Int),
            };
        };
        assert_eq!(
            exe.try_reseal(break_swap)
                .expect_err("mutating inherited fn to diverge must be refused by try_reseal")
                .refusal_code(),
            Some("non-terminating-recursion")
        );
        assert_eq!(
            exe.try_reseal_without_smt_plan(break_swap)
                .expect_err("mutating inherited fn to diverge must be refused by try_reseal_without_smt_plan")
                .refusal_code(),
            Some("non-terminating-recursion")
        );
        assert_eq!(
            exe.reseal_delta(break_swap)
                .expect_err("mutating inherited fn to diverge must be refused by reseal_delta")
                .refusal_code(),
            Some("non-terminating-recursion")
        );
    }

    #[test]
    fn resolve_machine_handles_exact_unique_and_ambiguous_names() {
        let src = r"
machine Plain {
    tapes { x: Int, }
    rule bump(d: Int) { x: v => v + d, }
}
machine Single<const K: Nat> {
    tapes { x: Int, }
    rule bump { x: v => v + K, }
}
machine Multi<const K: Nat> {
    tapes { x: Int, }
    rule bump { x: v => v + K, }
}
test t {
    let p = Plain::init({ x: 0 });
    let s = Single::<1>::init({ x: 0 });
    let a = Multi::<1>::init({ x: 0 });
    let b = Multi::<2>::init({ x: 0 });
    p.last.tapes.x + s.last.tapes.x + a.last.tapes.x + b.last.tapes.x
}
";
        let core = elaborate_spec(src).expect("elaborate");
        let exe = core.executable().expect("closes");

        // Exact match on non-generic machine.
        let plain = exe.resolve_machine("Plain").expect("exact match");
        assert_eq!(plain.name, "Plain");
        assert_eq!(plain.source_name(), "Plain");

        // Missing machine name returns None.
        assert!(exe.resolve_machine("DoesNotExist").is_none());

        // Single monomorphized instance resolves by both source name and exact instance name.
        let single_by_source = exe
            .resolve_machine("Single")
            .expect("unique source_name fallback");
        assert_eq!(single_by_source.source_name(), "Single");
        assert_ne!(single_by_source.name, "Single");
        let single_by_exact = exe
            .resolve_machine(&single_by_source.name)
            .expect("exact monomorphized name");
        assert_eq!(single_by_exact.name, single_by_source.name);

        // Multiple monomorphized instances of the same template return None for source name,
        // while each individual instance still resolves by exact name.
        assert!(exe.resolve_machine("Multi").is_none());
        let multi_instances: Vec<&super::CoreMachine> = exe
            .machines
            .iter()
            .filter(|m| m.source_name() == "Multi")
            .collect();
        assert_eq!(multi_instances.len(), 2);
        for inst in multi_instances {
            let resolved = exe
                .resolve_machine(&inst.name)
                .expect("exact instance resolves");
            assert_eq!(resolved.name, inst.name);
        }
    }
}

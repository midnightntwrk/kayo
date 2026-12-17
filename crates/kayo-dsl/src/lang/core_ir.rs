#![forbid(unsafe_code)]
//! Canonical sealed Core-IR for `kayo-lang`.
//!
//! All surface sugar (`tapes { ..Group }`, `refines`/`override`/`remove`, `tokens` spreads,
//! constructor-keyed `precedence { ... }`, `mapping` decode/encode synthesis, `states { ... }`
//! typestate resolution) is checked and elaborated ONCE into [`CoreProgram`] so all four sibling
//! backends (`SymbolicLayer`, `NativeLayer`, `LeanLayer`, `ToolingLayer`) consume one tiny,
//! verified representation.

use crate::lang::ast::{
    Assoc, EnumDecl, Expr, FnDecl, GrammarItem, GrammarRhs, HookDecl, LawDecl, MappingDecl,
    QueryDecl, RuleDecl, StructDecl, TestDecl, TypeExpr, VariantDecl,
};
use serde::Serialize;
use std::collections::BTreeMap;

/// Fixed-width or unbounded integer width.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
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

    /// Bit width of a fixed-width integer (`None` for unbounded `Int`).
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
    /// Optional refinement header `(base_machine, projection_fn)`.
    pub refines: Option<(String, String)>,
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
    /// Precedence level (`1` = tightest .. `N` = loosest, `0` = atoms/brackets).
    pub level: usize,
    /// Associativity for infix rules.
    pub assoc: Assoc,
    /// Concrete syntax sequence.
    pub items: Vec<GrammarItem>,
    /// Target AST constructor or bracket variable.
    pub rhs: GrammarRhs,
}

/// Sealed nonterminal production group inside a [`CoreGrammar`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreNonTerm {
    /// Nonterminal name (first nonterminal is the start symbol).
    pub name: String,
    /// Target AST type produced by this nonterminal.
    pub ast_ty: String,
    /// Resolved productions sorted by descending precedence level.
    pub rules: Vec<CoreGrammarRule>,
}

/// Sealed concrete syntax grammar (`tokens` spreads + `precedence { ... }` validated & resolved).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreGrammar {
    /// Grammar name (synthesizes `*_parse`, `*_parse_str`, `*_lex`, and `*_highlight`).
    pub name: String,
    /// Target start AST enum type.
    pub ast_ty: String,
    /// Combined lexical tokens.
    pub tokens: Vec<CoreTokenSpec>,
    /// Resolved productions (for single-nonterminal grammars, identical to `nonterms[0].rules`;
    /// for multi-nonterminal grammars, flattened across all nonterminals for literal/scope lookup).
    pub rules: Vec<CoreGrammarRule>,
    /// All sealed nonterminals (`nonterms[0]` is always the start nonterminal).
    pub nonterms: Vec<CoreNonTerm>,
}

impl CoreGrammar {
    /// Returns `true` when this grammar declares multiple nonterminals or typed EBNF references.
    #[must_use]
    pub fn is_multi_nonterm(&self) -> bool {
        self.nonterms.len() > 1
            || self.nonterms.iter().any(|nt| {
                nt.rules.iter().any(|r| {
                    r.items
                        .iter()
                        .any(|it| matches!(it, GrammarItem::TypedNonTerm { .. }))
                })
            })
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

/// Sealed, statically validated `kayo-lang` Core-IR program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoreProgram {
    /// World-1 BLAKE3 hex semantic digest (excludes World-2 queries and tests!).
    pub semantic_digest: String,
    /// Struct declarations.
    pub structs: Vec<StructDecl>,
    /// Enum declarations.
    pub enums: Vec<EnumDecl>,
    /// Constants.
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
}

impl CoreProgram {
    /// Compute the deterministic World-1 BLAKE3 semantic digest (cache-isolated from World-2
    /// `queries` and `tests`!).
    #[must_use]
    pub fn compute_world1_digest(&self) -> String {
        #[derive(Serialize)]
        struct World1View<'a> {
            structs: &'a [StructDecl],
            enums: &'a [EnumDecl],
            consts: &'a [CoreConst],
            hooks: &'a [HookDecl],
            fns: &'a [FnDecl],
            mappings: &'a [MappingDecl],
            grammars: &'a [CoreGrammar],
            machines: &'a [CoreMachine],
            laws: &'a [LawDecl],
        }
        let view = World1View {
            structs: &self.structs,
            enums: &self.enums,
            consts: &self.consts,
            hooks: &self.hooks,
            fns: &self.fns,
            mappings: &self.mappings,
            grammars: &self.grammars,
            machines: &self.machines,
            laws: &self.laws,
        };
        let bytes = serde_json::to_vec(&view).unwrap_or_default();
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"kayo-lang:v2:world1-core-ir");
        hasher.update(&bytes);
        hasher.finalize().to_hex().to_string()
    }
}

use super::ast::{Assoc, Expr, GrammarItem, GrammarRhs, RuleDecl, TypeExpr, VariantDecl};
use super::core_ir::{CoreTape, CoreTokenSpec, GrammarSourceKind};
use serde::Serialize;
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StageMachine {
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
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StageGrammarRule {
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
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StageNonTerm {
    /// Nonterminal name (first nonterminal is the start symbol).
    pub name: String,
    /// Optional data-dependent parameters (`Nt(n: Int)`).
    pub params: Vec<crate::lang::ast::Param>,
    /// Target AST type produced by this nonterminal.
    pub ast_ty: String,
    /// Resolved productions sorted by descending precedence level.
    pub rules: Vec<StageGrammarRule>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StageGrammar {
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
    pub rules: Vec<StageGrammarRule>,
    /// All sealed nonterminals (`nonterms[0]` is always the start nonterminal).
    pub nonterms: Vec<StageNonTerm>,
    /// Optional co-located World-2 declarative `format { ... }` specification.
    pub format: Option<super::core_ir::CoreFormatSpec>,
}

impl StageMachine {
    /// Convert this staged machine back into a surface [`TopItem::Machine`].
    #[must_use]
    pub fn into_item(self) -> super::ast::TopItem {
        use super::ast::{MachineDecl, MachineItem, TapeDecl, TopItem};
        let span = super::Span::default();
        let tapes = self
            .tapes
            .into_iter()
            .map(|t| TapeDecl::Field {
                name: t.name,
                ty: t.ty,
                readonly: t.readonly,
                span,
            })
            .collect();
        let mut items = vec![MachineItem::Tapes(tapes, span)];
        if !self.states.is_empty() {
            items.push(MachineItem::States(self.states, span));
        }
        items.extend(
            self.rules
                .into_iter()
                .map(|r| MachineItem::Rule(Box::new(r))),
        );
        TopItem::Machine(MachineDecl {
            name: self.name,
            generic_params: Vec::new(),
            abi: None,
            hooks: self.hooks,
            refines: self.refines,
            emits: self.emits,
            items,
            // Opt-outs are read from the source program by `variant_cover`, not from stages.
            stuck: Vec::new(),
            span,
        })
    }
}

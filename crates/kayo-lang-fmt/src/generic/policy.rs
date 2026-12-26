#![forbid(unsafe_code)]
//! Precompiled integer-indexed formatting policy (`CompiledFormatPolicy`, `FMT-20`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use kayo_lang_core::lang::core_ir::{CoreFormatDirective, CoreGrammar, FormatTarget};
use kayo_lang_core::lang::cst::{EbnfListKind, GRAMMAR_NT_BASE, PrecArity};
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use kayo_lang_core::lang::grammar_lr::{CfgSym, CfgTerm};
use kayo_lang_core::lang::syntax_tree::SyntaxKind;

#[doc(hidden)]
#[must_use]
pub fn cached_format_policy_for(g: &CoreGrammar) -> Arc<CompiledFormatPolicy> {
    cached_format_policy(g)
}

// ---------------------------------------------------------------------------
// Precompiled integer-indexed formatting policy (`FMT-20`)
// ---------------------------------------------------------------------------

pub(super) const TF_SPACE_BEFORE: u8 = 1 << 0;
pub(super) const TF_SPACE_AFTER: u8 = 1 << 1;
pub(super) const TF_TIGHT_BEFORE: u8 = 1 << 2;
pub(super) const TF_TIGHT_AFTER: u8 = 1 << 3;
pub(super) const TF_TIGHT_INSIDE_OPEN: u8 = 1 << 4;
pub(super) const TF_SPACE_INSIDE_OPEN: u8 = 1 << 5;
pub(super) const TF_DEFAULT_NO_SPACE_BEFORE: u8 = 1 << 6;
pub(super) const TF_DEFAULT_NO_SPACE_AFTER: u8 = 1 << 7;

#[doc(hidden)]
pub const PF_TIGHT: u16 = 1 << 0;
#[doc(hidden)]
pub const PF_BLOCK: u16 = 1 << 1;
#[doc(hidden)]
pub const PF_INLINE: u16 = 1 << 2;
#[doc(hidden)]
pub const PF_LINE_NT: u16 = 1 << 3;
#[doc(hidden)]
pub const PF_SOFT_LINE: u16 = 1 << 4;
pub(super) const PF_VERBATIM: u16 = 1 << 5;
#[doc(hidden)]
pub const PF_CHAIN: u16 = 1 << 6;
pub(super) const PF_RECURSIVE_LIST: u16 = 1 << 7;
#[doc(hidden)]
pub const PF_STEERABLE: u16 = 1 << 8;
pub(super) const PF_STEERABLE_NO_TRAIL: u16 = 1 << 9;
#[doc(hidden)]
pub const PF_EBNF_SEP: u16 = 1 << 10;
/// Production is steerable in root scope, any named `in` scope, or is an EBNF separated list
/// (enables `O(N)` zero-alloc arena-flag fast path for `smashed-line` linting).
pub const PF_MAYBE_STEERABLE: u16 = 1 << 11;
/// EBNF separated list whose grammar admits one optional trailing separator (`{E sep?}*` /
/// `{E sep?}+`); always set together with [`PF_EBNF_SEP`] (`FMT-30`).
#[doc(hidden)]
pub const PF_EBNF_SEP_TRAILING: u16 = 1 << 12;

pub(super) const NO_SCOPE: u16 = u16::MAX;

#[derive(Debug, Default, Clone)]
pub(super) struct SpaceScope {
    pub(super) tight_before: BTreeSet<String>,
    pub(super) tight_after: BTreeSet<String>,
    pub(super) space_before: BTreeSet<String>,
    pub(super) space_after: BTreeSet<String>,
    pub(super) tight_inside: Vec<(String, String)>,
    pub(super) space_inside: Vec<(String, String)>,
    pub(super) steerable_targets: BTreeMap<String, bool>,
}

/// Dense integer-indexed scope compiled once per grammar (`term_flags[term_id]`: 1-byte `O(1)` lookup!).
#[derive(Debug, Default, Clone)]
pub(super) struct CompiledSpaceScope {
    pub(super) key: Option<String>,
    pub(super) term_flags: Vec<u8>,
    pub(super) tight_inside_brace: bool,
    pub(super) space_inside_brace: bool,
    pub(super) raw: SpaceScope,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ChildBindingAction {
    None,
    BlankLine,
    Line,
    Indent,
}

/// Static classification of a balanced `{ ... }` pair in a production's RHS (`FMT-30c` Pass 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BracePlanKind {
    /// Always formats as a multiline block (collapsing `{}` if empty and comment-free).
    AlwaysBlock,
    /// Formats as a block UNLESS a later sibling child starts with `{` at runtime
    /// (e.g. `KRuleBody::TransBrace`).
    BlockUnlessFollowedByBrace,
    /// Formats as a block ONLY when author-steered multiline (`open` trailing `\n` or `close`
    /// leading `\n`), e.g. non-last `{}` in `KRuleBody::TransIf` or `inline` without `space_inside`.
    SteeredBrace,
    /// Never promoted to a block by brace analysis (e.g. `inline` with `space_inside "{" "}"`
    /// or `tight_inside "{" "}"`); may still be a [`DelimSteerablePlan`].
    InlineOnly,
}

/// One precompiled `{ ... }` pair in a production's RHS (`FMT-30c` Pass 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BracePairPlan {
    pub(crate) open_idx: u16,
    pub(crate) close_idx: u16,
    pub(crate) kind: BracePlanKind,
}

/// One statically verified delimited steerable span `(open_idx..=close_idx)` whose inner RHS
/// is strictly `[SteerableList]` or `[Head, SepLit, SteerableList]` with zero nested delimiters
/// (`FMT-30c` Pass 0 — makes P0-1 nested-delimiter corruption structurally unrepresentable!).
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(clippy::struct_excessive_bools, reason = "compact Pass-0 plan flags precompiled once per grammar production")]
pub(crate) struct DelimSteerablePlan {
    pub(crate) open_idx: u16,
    pub(crate) close_idx: u16,
    pub(crate) is_brace: bool,
    pub(crate) is_head_tail: bool,
    pub(crate) list_nt: u16,
    pub(crate) sep_id: u16,
    pub(crate) sep_str: String,
    pub(crate) no_trailing_sep: bool,
    pub(crate) scope_cov_key: Option<String>,
    pub(crate) list_nonterm: String,
    pub(crate) is_ebnf_sep: bool,
}

/// Precompiled per-production layout plan computed ONCE from `prod.rhs` + format directives
/// (`FMT-30c` Pass 0).
#[derive(Debug, Clone, Default)]
pub(crate) struct ProdLayoutPlan {
    pub(crate) brace_plans: Vec<BracePairPlan>,
    pub(crate) delim_steerables: Vec<DelimSteerablePlan>,
}

#[doc(hidden)]
#[derive(Debug, Clone, Default)]
pub struct ProdFormatInfo {
    pub flags: u16,
    /// LHS nonterminal ID from `LrTable::cfg.prods[prod_idx].lhs` (enables O(1) `same_nt` check).
    pub(super) lhs_nt: u16,
    pub(super) scope_ids: [u16; 2],
    /// Bitmask of `group` equivalence families (bit `k` set iff member of family `k`; up to 64
    /// families, falling back to `group_families` if > 64).
    pub group_mask: u64,
    pub(super) group_key: Option<String>,
    /// Separator string for list productions (`None` defaults to `","`).
    pub(crate) sep_str: Option<String>,
    /// Precomputed interned `sep_id` into `CompiledFormatPolicy::sep_table` (`FMT-31`).
    pub(crate) sep_id: u16,
    /// Exact CFG reachability answer for whether `lhs_nt` accepts a trailing `sep` (`FMT-31`).
    pub(crate) can_trailing_sep: bool,
    /// Coverage directive keys cached when `collect_coverage == true`.
    pub(super) tight_cov_key: Option<String>,
    pub(super) block_cov_key: Option<String>,
    pub(super) inline_cov_key: Option<String>,
    pub(super) soft_line_cov_key: Option<String>,
    pub(super) verbatim_cov_key: Option<String>,
}

/// 2-bit L1-resident spacing & merge-safety classification for `(prev_tid, next_tid)` pairs at
/// root scope (`FMT-32`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum RootSpace {
    /// Tight (`no space`) AND statically proven merge-free under every lexer/comment/hazard DFA!
    NoSpaceSafe = 0b00,
    /// Space required.
    Space = 0b01,
    /// Tight (`no space`), but Pass 2 must check `tokens_merge_under_lexer` dynamically.
    NoSpaceCheckMerge = 0b10,
}

#[doc(hidden)]
#[derive(Debug, Default, Clone)]
pub struct CompiledFormatPolicy {
    /// Compiled scopes: index `0` is ALWAYS the root scope; `1..` are named `in <target> { ... }` scopes.
    pub(super) scopes: Vec<CompiledSpaceScope>,
    /// Precomputed per-production integer flags indexed by `prod_idx = kind.0 - GRAMMAR_NT_BASE`.
    pub(super) prod_info: Vec<ProdFormatInfo>,
    /// Precomputed per-production child binding actions indexed by `[prod_idx][child_idx]`.
    pub(super) prod_child_actions: Vec<Vec<(ChildBindingAction, Option<String>)>>,
    /// Per-scope steerable lookup (`scope_idx -> prod_idx -> Option<bool>` only for scopes that
    /// actually declare scoped `steerable`).
    pub(super) scoped_steerable: Vec<Option<Vec<Option<bool>>>>,
    /// Per-terminal default no-space flags (`TF_DEFAULT_NO_SPACE_{BEFORE,AFTER}`).
    pub(super) default_term_flags: Vec<u8>,
    /// Group targets & families (fallback when > 64 group families exist).
    pub(super) group_targets: BTreeSet<String>,
    pub(super) group_families: Vec<BTreeSet<String>>,
    /// Declared directive keys (for `FMT-2` hillclimb completeness).
    pub(super) declared_keys: Vec<String>,
    /// Multi-character lexer merge hazards (`||`, `==`, `->`, ...).
    pub(super) merge_hazards: BTreeSet<String>,
    /// All separator literals used by grammar list rules (for token-spelling fidelity oracle).
    pub(super) separators: BTreeSet<String>,
    /// Interned separator string table indexed by `sep_id: u16` (index `0` is always `","`).
    pub(crate) sep_table: Vec<String>,
    /// Terminal IDs parallel to `sep_table` (`u16::MAX` when separator is not a CFG literal).
    pub(crate) sep_tids: Vec<u16>,
    /// Precompiled per-production layout plans indexed by `prod_idx` (`FMT-30c` Pass 0).
    pub(crate) prod_plans: Vec<ProdLayoutPlan>,
    /// Per-production coverage keys indexed by `prod_idx` (see
    /// [`super::coverage::production_coverage_key`]).
    pub(super) prod_cov_keys: Vec<String>,
    /// Static `can_derive_empty[nt]` fixed-point over `cfg.prods` (valid even on `KLT3` tables).
    #[cfg(test)]
    pub(crate) nt_can_derive_empty: Vec<bool>,
    /// L1-resident packed bitmatrix (`prev_tid * root_space_stride + next_tid`) caching the exact
    /// root-scope + default spacing decision (`true` = insert space) in 1 load + 1 shift (`FMT-27`).
    root_space_bits: Vec<u64>,
    root_space_stride: usize,
}

pub(super) fn cached_format_policy(g: &CoreGrammar) -> Arc<CompiledFormatPolicy> {
    g.runtime_cache
        .format_policy(g, CompiledFormatPolicy::from_grammar)
}

impl CompiledFormatPolicy {
    /// Returns `true` when at least one production in this grammar is steerable (either via
    /// `steerable` format directives or an EBNF separated list), enabling `smashed-line` linting
    /// and steerable-list multiline sweeps.
    #[must_use]
    pub fn has_steerable_productions(&self) -> bool {
        self.prod_info
            .iter()
            .any(|pf| (pf.flags & PF_MAYBE_STEERABLE) != 0)
    }
}

fn format_target_key(t: &FormatTarget) -> String {
    match t {
        FormatTarget::Ctor { enum_name, variant } => format!("{enum_name}::{variant}"),
        FormatTarget::CtorField {
            enum_name,
            variant,
            field,
        } => format!("{enum_name}::{variant}.{field}"),
        FormatTarget::NonTerm(nt) => nt.clone(),
    }
}

#[derive(Default)]
struct RawPolicyBuilder {
    root_scope: SpaceScope,
    scoped: BTreeMap<String, SpaceScope>,
    tight_targets: BTreeSet<String>,
    block_targets: BTreeSet<String>,
    inline_targets: BTreeSet<String>,
    indent_targets: BTreeSet<String>,
    line_targets: BTreeSet<String>,
    soft_line_targets: BTreeSet<String>,
    blank_line_targets: BTreeSet<String>,
    chain_targets: BTreeSet<String>,
    group_targets: BTreeSet<String>,
    group_families: Vec<BTreeSet<String>>,
    steerable_targets: BTreeMap<String, bool>,
    verbatim_targets: BTreeSet<String>,
    declared_keys: Vec<String>,
}

impl RawPolicyBuilder {
    fn scope_mut(&mut self, scope: Option<&str>) -> &mut SpaceScope {
        match scope {
            Some(k) => self.scoped.entry(k.to_owned()).or_default(),
            None => &mut self.root_scope,
        }
    }

    #[expect(clippy::too_many_lines, reason = "dispatches all declarative format directives")]
    fn apply_directive(&mut self, scope: Option<&str>, dir: &CoreFormatDirective) {
        let prefix = scope.map_or_else(String::new, |s| format!("in:{s}:"));
        match dir {
            CoreFormatDirective::TightBefore(lits) => {
                for l in lits {
                    self.declared_keys.push(format!("{prefix}tight_before:{l}"));
                    self.scope_mut(scope).tight_before.insert(l.clone());
                }
            }
            CoreFormatDirective::TightAfter(lits) => {
                for l in lits {
                    self.declared_keys.push(format!("{prefix}tight_after:{l}"));
                    self.scope_mut(scope).tight_after.insert(l.clone());
                }
            }
            CoreFormatDirective::TightAround(lits) => {
                for l in lits {
                    self.declared_keys.push(format!("{prefix}tight_around:{l}"));
                    let sc = self.scope_mut(scope);
                    sc.tight_before.insert(l.clone());
                    sc.tight_after.insert(l.clone());
                }
            }
            CoreFormatDirective::SpaceBefore(lits) => {
                for l in lits {
                    self.declared_keys.push(format!("{prefix}space_before:{l}"));
                    self.scope_mut(scope).space_before.insert(l.clone());
                }
            }
            CoreFormatDirective::SpaceAfter(lits) => {
                for l in lits {
                    self.declared_keys.push(format!("{prefix}space_after:{l}"));
                    self.scope_mut(scope).space_after.insert(l.clone());
                }
            }
            CoreFormatDirective::TightInside { open, close } => {
                self.declared_keys
                    .push(format!("{prefix}tight_inside:{open}:{close}"));
                self.scope_mut(scope)
                    .tight_inside
                    .push((open.clone(), close.clone()));
            }
            CoreFormatDirective::SpaceInside { open, close } => {
                self.declared_keys
                    .push(format!("{prefix}space_inside:{open}:{close}"));
                self.scope_mut(scope)
                    .space_inside
                    .push((open.clone(), close.clone()));
            }
            CoreFormatDirective::Scoped { scopes, directives } => {
                for sc in scopes {
                    let sk = format_target_key(sc);
                    for inner in directives {
                        self.apply_directive(Some(&sk), inner);
                    }
                }
            }
            CoreFormatDirective::Tight(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("tight:{k}"));
                    self.tight_targets.insert(k);
                }
            }
            CoreFormatDirective::Line(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("line:{k}"));
                    self.line_targets.insert(k);
                }
            }
            CoreFormatDirective::SoftLine(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("soft_line:{k}"));
                    self.soft_line_targets.insert(k);
                }
            }
            CoreFormatDirective::BlankLine(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("blank_line:{k}"));
                    self.blank_line_targets.insert(k);
                }
            }
            CoreFormatDirective::Chain(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("chain:{k}"));
                    self.chain_targets.insert(k);
                }
            }
            CoreFormatDirective::Group(ts) => {
                let mut fam = BTreeSet::new();
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("group:{k}"));
                    self.group_targets.insert(k.clone());
                    fam.insert(k);
                }
                if !fam.is_empty() {
                    self.group_families.push(fam);
                }
            }
            CoreFormatDirective::Block(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("block:{k}"));
                    self.block_targets.insert(k);
                }
            }
            CoreFormatDirective::Inline(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("inline:{k}"));
                    self.inline_targets.insert(k);
                }
            }
            CoreFormatDirective::Indent(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("indent:{k}"));
                    self.indent_targets.insert(k);
                }
            }
            CoreFormatDirective::Steerable {
                no_trailing_sep,
                targets,
            } => {
                for t in targets {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}steerable:{k}"));
                    if scope.is_some() {
                        self.scope_mut(scope)
                            .steerable_targets
                            .insert(k, *no_trailing_sep);
                    } else {
                        self.steerable_targets.insert(k, *no_trailing_sep);
                    }
                }
            }
            CoreFormatDirective::Verbatim(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("verbatim:{k}"));
                    self.verbatim_targets.insert(k);
                }
            }
        }
    }
}

fn compile_space_scope(
    key: Option<String>,
    raw: SpaceScope,
    terms: &[CfgTerm],
) -> CompiledSpaceScope {
    let mut term_flags = vec![0u8; terms.len()];
    for (tid, term) in terms.iter().enumerate() {
        let lit_opt = match term {
            CfgTerm::Lit(s) => Some(s.as_str()),
            CfgTerm::Tok(_) | CfgTerm::Eof => None,
        };
        let Some(lit) = lit_opt else {
            continue;
        };
        let mut f = 0u8;
        if raw.space_before.contains(lit) {
            f |= TF_SPACE_BEFORE;
        }
        if raw.space_after.contains(lit) {
            f |= TF_SPACE_AFTER;
        }
        if raw.tight_before.contains(lit) {
            f |= TF_TIGHT_BEFORE;
        }
        if raw.tight_after.contains(lit) {
            f |= TF_TIGHT_AFTER;
        }
        if raw.tight_inside.iter().any(|(o, _)| o == lit) {
            f |= TF_TIGHT_INSIDE_OPEN;
        }
        if raw.space_inside.iter().any(|(o, _)| o == lit) {
            f |= TF_SPACE_INSIDE_OPEN;
        }
        term_flags[tid] = f;
    }
    let tight_inside_brace = raw.tight_inside.iter().any(|(o, _)| o == "{");
    let space_inside_brace = raw.space_inside.iter().any(|(o, _)| o == "{");
    CompiledSpaceScope {
        key,
        term_flags,
        tight_inside_brace,
        space_inside_brace,
        raw,
    }
}

impl CompiledFormatPolicy {
    pub(crate) fn declared_keys_cloned(&self) -> Vec<String> {
        self.declared_keys.clone()
    }

    pub(crate) const fn separators(&self) -> &BTreeSet<String> {
        &self.separators
    }

    pub(crate) fn from_grammar(g: &CoreGrammar, rt: &CompiledGrammarRuntime) -> Self {
        Self::from_spec_and_runtime(g.format.as_ref(), rt)
    }

    #[expect(clippy::too_many_lines, reason = "precompiles per-production and per-terminal format tables")]
    pub(crate) fn from_spec_and_runtime(
        spec: Option<&kayo_lang_core::lang::core_ir::CoreFormatSpec>,
        rt: &CompiledGrammarRuntime,
    ) -> Self {
        let mut raw = RawPolicyBuilder::default();
        if let Some(spec) = spec {
            for dir in &spec.directives {
                raw.apply_directive(None, dir);
            }
        }
        raw.declared_keys.sort();
        raw.declared_keys.dedup();

        let terms = &rt.table.cfg.terms;
        let mut default_term_flags = vec![0u8; terms.len()];
        for (tid, term) in terms.iter().enumerate() {
            if let CfgTerm::Lit(s) = term {
                let mut f = 0u8;
                if matches!(s.as_str(), "," | ";" | ")" | "]") {
                    f |= TF_DEFAULT_NO_SPACE_BEFORE;
                }
                if matches!(s.as_str(), "(" | "[") {
                    f |= TF_DEFAULT_NO_SPACE_AFTER;
                }
                default_term_flags[tid] = f;
            }
        }

        // Index 0 = root scope; 1.. = named scopes.
        let mut scopes = Vec::with_capacity(1 + raw.scoped.len());
        scopes.push(compile_space_scope(None, raw.root_scope, terms));
        let mut scope_name_to_id: BTreeMap<String, u16> = BTreeMap::new();
        for (name, sc) in raw.scoped {
            let sid = u16::try_from(scopes.len()).unwrap_or(NO_SCOPE);
            scope_name_to_id.insert(name.clone(), sid);
            scopes.push(compile_space_scope(Some(name), sc, terms));
        }

        let mut separators = BTreeSet::new();
        let mut prod_info = Vec::with_capacity(rt.prod_meta.len());
        let mut prod_child_actions = Vec::with_capacity(rt.prod_meta.len());

        for (prod_idx, m) in rt.prod_meta.iter().enumerate() {
            if let Some(sep) = &m.default_sep {
                separators.insert(sep.clone());
            }
            let mut flags = 0u16;
            if m.is_recursive_list {
                flags |= PF_RECURSIVE_LIST;
            }
            let mut scope_ids = [NO_SCOPE; 2];
            let mut slot = 0usize;
            if let Some(ctor) = &m.ctor
                && let Some(&sid) = scope_name_to_id.get(ctor)
            {
                scope_ids[slot] = sid;
                slot += 1;
            }
            if let Some(&sid) = scope_name_to_id.get(&m.nonterm)
                && slot < 2
            {
                scope_ids[slot] = sid;
            }

            let tight_cov_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.tight_targets.contains(*c))
                .or_else(|| {
                    raw.tight_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if tight_cov_key.is_some() || m.prec_arity == PrecArity::Unary {
                flags |= PF_TIGHT;
            }

            let block_cov_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.block_targets.contains(*c))
                .or_else(|| {
                    raw.block_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if block_cov_key.is_some() {
                flags |= PF_BLOCK;
            }

            let inline_cov_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.inline_targets.contains(*c))
                .or_else(|| {
                    raw.inline_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if inline_cov_key.is_some() {
                flags |= PF_INLINE;
            }

            if raw.line_targets.contains(&m.nonterm) {
                flags |= PF_LINE_NT;
            }

            let soft_line_cov_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.soft_line_targets.contains(*c))
                .or_else(|| {
                    raw.soft_line_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if soft_line_cov_key.is_some() {
                flags |= PF_SOFT_LINE;
            }

            let verbatim_cov_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.verbatim_targets.contains(*c))
                .or_else(|| {
                    raw.verbatim_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if verbatim_cov_key.is_some() {
                flags |= PF_VERBATIM;
            }

            if m.ctor
                .as_deref()
                .is_some_and(|c| raw.chain_targets.contains(c))
                || raw.chain_targets.contains(&m.nonterm)
            {
                flags |= PF_CHAIN;
            }

            if let Some(&no_trail) = raw
                .steerable_targets
                .get(&m.nonterm)
                .or_else(|| m.ctor.as_deref().and_then(|c| raw.steerable_targets.get(c)))
            {
                flags |= PF_STEERABLE;
                if no_trail {
                    flags |= PF_STEERABLE_NO_TRAIL;
                }
            }
            match &m.ebnf_list {
                EbnfListKind::Sep(_) => flags |= PF_EBNF_SEP,
                EbnfListKind::SepTrailing(_) => flags |= PF_EBNF_SEP | PF_EBNF_SEP_TRAILING,
                EbnfListKind::None | EbnfListKind::Many => {}
            }

            let mut group_mask = 0u64;
            let group_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.group_targets.contains(*c))
                .or_else(|| {
                    raw.group_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                })
                .map(str::to_owned);
            if let Some(gk) = &group_key {
                for (fidx, fam) in raw.group_families.iter().enumerate() {
                    if fidx < 64 && fam.contains(gk) {
                        group_mask |= 1u64 << fidx;
                    }
                }
            }

            let lhs_nt = rt
                .table
                .cfg
                .prods
                .get(prod_idx)
                .map_or(u16::MAX, |p| u16::try_from(p.lhs).unwrap_or(u16::MAX));

            prod_info.push(ProdFormatInfo {
                flags,
                lhs_nt,
                scope_ids,
                group_mask,
                group_key,
                sep_str: m.default_sep.clone(),
                sep_id: 0,
                can_trailing_sep: false,
                tight_cov_key,
                block_cov_key,
                inline_cov_key,
                soft_line_cov_key,
                verbatim_cov_key,
            });

            let mut row = Vec::with_capacity(m.child_bindings.len());
            for field_opt in &m.child_bindings {
                let mut act = (ChildBindingAction::None, None);
                if let (Some(ctor), Some(field)) = (&m.ctor, field_opt) {
                    let bk = format!("{ctor}.{field}");
                    if raw.blank_line_targets.contains(&bk) {
                        act = (ChildBindingAction::BlankLine, Some(bk));
                    } else if raw.line_targets.contains(&bk) {
                        act = (ChildBindingAction::Line, Some(bk));
                    } else if raw.indent_targets.contains(&bk) {
                        act = (ChildBindingAction::Indent, Some(bk));
                    }
                }
                row.push(act);
            }
            prod_child_actions.push(row);
        }

        // Precompute per-scope steerable flags indexed by `prod_idx` and mark `PF_MAYBE_STEERABLE`.
        let scoped_steerable: Vec<Option<Vec<Option<bool>>>> = scopes
            .iter()
            .map(|sc| {
                if sc.raw.steerable_targets.is_empty() {
                    return None;
                }
                let table = rt
                    .prod_meta
                    .iter()
                    .enumerate()
                    .map(|(pidx, m)| {
                        let found = sc
                            .raw
                            .steerable_targets
                            .get(&m.nonterm)
                            .copied()
                            .or_else(|| {
                                m.ctor
                                    .as_deref()
                                    .and_then(|c| sc.raw.steerable_targets.get(c).copied())
                            });
                        if found.is_some()
                            && let Some(pf) = prod_info.get_mut(pidx)
                        {
                            pf.flags |= PF_MAYBE_STEERABLE;
                        }
                        found
                    })
                    .collect();
                Some(table)
            })
            .collect();
        // Propagate inferred separators from delegate nonterminals into optional/unit wrapper
        // steerable lists (e.g., `ArgsOpt -> ArgsNE | ε` inherits `ArgsNE`'s `";"` or `"|"`)
        // before falling back to `","`.
        let mut nt_sep: Vec<Option<String>> = vec![None; rt.table.cfg.nonterms.len()];
        for pf in &prod_info {
            let lhs = usize::from(pf.lhs_nt);
            if lhs < nt_sep.len()
                && nt_sep[lhs].is_none()
                && let Some(s) = &pf.sep_str
            {
                nt_sep[lhs] = Some(s.clone());
            }
        }
        for _ in 0..4 {
            let mut changed = false;
            for prod in &rt.table.cfg.prods {
                if prod.rhs.len() == 1
                    && let kayo_lang_core::lang::grammar_lr::CfgSym::NonTerm(child_nt) = prod.rhs[0]
                    && prod.lhs < nt_sep.len()
                    && child_nt < nt_sep.len()
                    && nt_sep[prod.lhs].is_none()
                    && let Some(s) = nt_sep[child_nt].clone()
                {
                    nt_sep[prod.lhs] = Some(s);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let grammar_has_comma = rt.table.cfg.lit_to_term.contains_key(",");
        for pf in &mut prod_info {
            if (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0 {
                pf.flags |= PF_MAYBE_STEERABLE;
            }
            if pf.sep_str.is_none() {
                let lhs = usize::from(pf.lhs_nt);
                if let Some(Some(inferred)) = nt_sep.get(lhs) {
                    pf.sep_str = Some(inferred.clone());
                    separators.insert(inferred.clone());
                } else if (pf.flags & PF_MAYBE_STEERABLE) != 0 && grammar_has_comma {
                    separators.insert(",".to_owned());
                }
            }
        }

        // Precompute L1-resident 2-bit matrix for root-scope spacing + static merge-freedom
        // (`FMT-27`/`FMT-32`): eliminates >95% of `tokens_merge_under_lexer` DFA walks in Pass 2!
        let root_space_stride = terms.len();
        let merge_safe = rt.build_pair_merge_safe_matrix();
        let total_2bits = root_space_stride.saturating_mul(root_space_stride);
        let mut root_space_bits = vec![0u64; total_2bits.div_ceil(32)];
        let root_tf = &scopes[0].term_flags;
        for p in 0..root_space_stride {
            let pf_root = root_tf[p];
            let pf_def = default_term_flags[p];
            let row_base = p * root_space_stride;
            for n in 0..root_space_stride {
                let nf_root = root_tf[n];
                let nf_def = default_term_flags[n];
                let want_space = if (nf_root & TF_SPACE_BEFORE) != 0 || (pf_root & TF_SPACE_AFTER) != 0
                {
                    true
                } else if (nf_root & TF_TIGHT_BEFORE) != 0 || (pf_root & TF_TIGHT_AFTER) != 0 {
                    false
                } else {
                    !((nf_def & TF_DEFAULT_NO_SPACE_BEFORE) != 0
                        || (pf_def & TF_DEFAULT_NO_SPACE_AFTER) != 0)
                };
                let cell_idx = row_base + n;
                let code: u64 = if want_space {
                    u64::from(RootSpace::Space as u8)
                } else if merge_safe[cell_idx] {
                    u64::from(RootSpace::NoSpaceSafe as u8)
                } else {
                    u64::from(RootSpace::NoSpaceCheckMerge as u8)
                };
                if code != 0 {
                    root_space_bits[cell_idx >> 5] |= code << ((cell_idx & 31) * 2);
                }
            }
        }

        let mut sep_table: Vec<String> = vec![",".to_owned()];
        for s in &separators {
            if !sep_table.contains(s) {
                sep_table.push(s.clone());
            }
        }
        #[cfg_attr(not(test), expect(unused_variables, reason = "only exposed for Pass-0 tests"))]
        let (nt_can_derive_empty, prod_plans) = compile_prod_layout_plans(
            rt,
            &scopes,
            &mut prod_info,
            &scoped_steerable,
            &mut sep_table,
        );
        let sep_tids: Vec<u16> = sep_table
            .iter()
            .map(|s| {
                rt.table
                    .cfg
                    .terms
                    .iter()
                    .position(|t| matches!(t, CfgTerm::Lit(lit) if lit == s))
                    .and_then(|i| u16::try_from(i).ok())
                    .unwrap_or(u16::MAX)
            })
            .collect();

        Self {
            scopes,
            prod_info,
            prod_child_actions,
            scoped_steerable,
            default_term_flags,
            group_targets: raw.group_targets,
            group_families: raw.group_families,
            declared_keys: raw.declared_keys,
            merge_hazards: rt.merge_hazards.clone(),
            separators,
            sep_table,
            sep_tids,
            prod_plans,
            prod_cov_keys: super::coverage::production_coverage_keys(rt),
            #[cfg(test)]
            nt_can_derive_empty,
            root_space_bits,
            root_space_stride,
        }
    }

    /// Returns the interned separator text for `sep_id`.
    #[inline]
    pub(crate) fn sep_text(&self, sep_id: u16) -> &str {
        self.sep_table
            .get(usize::from(sep_id))
            .map_or(",", String::as_str)
    }

    /// Returns the compiled terminal ID for `sep_id` (`u16::MAX` if not a CFG literal).
    #[inline]
    pub(crate) fn sep_tid(&self, sep_id: u16) -> u16 {
        self.sep_tids
            .get(usize::from(sep_id))
            .copied()
            .unwrap_or(u16::MAX)
    }

    /// Returns the precompiled Pass-0 [`ProdLayoutPlan`] for `prod_idx`.
    #[inline]
    pub(crate) fn layout_plan(&self, prod_idx: usize) -> Option<&ProdLayoutPlan> {
        self.prod_plans.get(prod_idx)
    }

    /// `O(1)` L1-resident 2-bit lookup for root-scope spacing + static merge-safety (`None` if
    /// either terminal ID is synthetic `u16::MAX` / out of bounds).
    #[inline]
    pub(super) fn root_space_mode(&self, prev_tid: u16, next_tid: u16) -> Option<RootSpace> {
        let p = usize::from(prev_tid);
        let n = usize::from(next_tid);
        let stride = self.root_space_stride;
        if p < stride && n < stride {
            let cell_idx = p * stride + n;
            let bits = ((self.root_space_bits[cell_idx >> 5] >> ((cell_idx & 31) * 2)) & 0b11) as u8;
            Some(match bits {
                0b00 => RootSpace::NoSpaceSafe,
                0b01 => RootSpace::Space,
                _ => RootSpace::NoSpaceCheckMerge,
            })
        } else {
            None
        }
    }

    #[doc(hidden)]
    #[inline]
    #[must_use]
    pub fn prod_info_for(&self, kind: SyntaxKind) -> Option<(usize, &ProdFormatInfo)> {
        if kind.0 < GRAMMAR_NT_BASE {
            return None;
        }
        let idx = usize::from(kind.0 - GRAMMAR_NT_BASE);
        self.prod_info.get(idx).map(|p| (idx, p))
    }

    #[inline]
    pub(super) fn same_group_family(&self, a: &ProdFormatInfo, b: &ProdFormatInfo) -> bool {
        if (a.group_mask & b.group_mask) != 0 {
            return true;
        }
        if self.group_families.len() > 64
            && let (Some(ka), Some(kb)) = (&a.group_key, &b.group_key)
        {
            if ka == kb {
                return self.group_targets.contains(ka);
            }
            return self
                .group_families
                .iter()
                .any(|fam| fam.contains(ka) && fam.contains(kb));
        }
        false
    }
}

/// Computes `can_derive_empty[nt]` and `can_start_with_brace[nt]` via fixed-point iteration over
/// `cfg.prods` (independent of `cfg.nullable`/`cfg.first`, which `KLT3` does not serialize), then
/// compiles one [`ProdLayoutPlan`] per production (`FMT-30c` Pass 0).
#[expect(
    clippy::too_many_lines,
    reason = "single-pass Pass-0 static layout plan compiler over CFG productions"
)]
fn compile_prod_layout_plans(
    rt: &CompiledGrammarRuntime,
    scopes: &[CompiledSpaceScope],
    prod_info: &mut [ProdFormatInfo],
    scoped_steerable: &[Option<Vec<Option<bool>>>],
    sep_table: &mut Vec<String>,
) -> (Vec<bool>, Vec<ProdLayoutPlan>) {
    let cfg = &rt.table.cfg;
    let terms = &cfg.terms;
    let num_nt = cfg.nonterms.len();

    // 1. Fixed-point `can_derive_empty[nt]`
    let mut can_derive_empty = vec![false; num_nt];
    let mut changed = true;
    while changed {
        changed = false;
        for prod in &cfg.prods {
            if prod.lhs < num_nt && !can_derive_empty[prod.lhs] {
                let nullable = prod.rhs.iter().all(|sym| match *sym {
                    CfgSym::Term(_) => false,
                    CfgSym::NonTerm(nt) => can_derive_empty.get(nt).copied().unwrap_or(false),
                });
                if nullable {
                    can_derive_empty[prod.lhs] = true;
                    changed = true;
                }
            }
        }
    }

    // 2. Fixed-point `can_start_with_brace[nt]`
    let open_brace_tid = terms
        .iter()
        .position(|t| matches!(t, CfgTerm::Lit(s) if s == "{"));
    let mut can_start_with_brace = vec![false; num_nt];
    if let Some(btid) = open_brace_tid {
        let mut changed_b = true;
        while changed_b {
            changed_b = false;
            for prod in &cfg.prods {
                if prod.lhs >= num_nt || can_start_with_brace[prod.lhs] {
                    continue;
                }
                for sym in &prod.rhs {
                    match *sym {
                        CfgSym::Term(tid) => {
                            if tid == btid {
                                can_start_with_brace[prod.lhs] = true;
                                changed_b = true;
                            }
                            break;
                        }
                        CfgSym::NonTerm(nt) => {
                            if can_start_with_brace.get(nt).copied().unwrap_or(false) {
                                can_start_with_brace[prod.lhs] = true;
                                changed_b = true;
                                break;
                            }
                            if !can_derive_empty.get(nt).copied().unwrap_or(false) {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // Index productions per LHS nonterminal for O(1) steerable lookup on child NTs.
    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); num_nt];
    for (pi, prod) in cfg.prods.iter().enumerate() {
        if prod.lhs < num_nt {
            prods_by_lhs[prod.lhs].push(pi);
        }
    }

    let term_lit = |sym: CfgSym| -> Option<&str> {
        match sym {
            CfgSym::Term(tid) => match terms.get(tid) {
                Some(CfgTerm::Lit(s)) => Some(s.as_str()),
                _ => None,
            },
            CfgSym::NonTerm(_) => None,
        }
    };

    let intern_sep = |sep_table: &mut Vec<String>, sep: &str| -> u16 {
        if let Some(i) = sep_table.iter().position(|s| s == sep) {
            u16::try_from(i).unwrap_or(0)
        } else {
            let idx = u16::try_from(sep_table.len()).unwrap_or(0);
            sep_table.push(sep.to_owned());
            idx
        }
    };

    // Exact CFG check: `list_nt` accepts a trailing `sep` iff some spine-reachable NT `A`
    // (reachable via unit productions `X -> Y` or tail-factor helpers `X -> ... Y` where `Y` has a
    // production starting with `sep`) has a production containing `Lit(sep)` followed solely by
    // zero or more nullable nonterminals (`FMT-31`).
    let can_accept_trailing_sep = |list_nt: usize, sep: &str| -> bool {
        let mut visited = vec![false; num_nt];
        let mut queue = Vec::with_capacity(8);
        if list_nt < num_nt {
            visited[list_nt] = true;
            queue.push(list_nt);
        }
        let mut head = 0usize;
        while head < queue.len() {
            let nt = queue[head];
            head += 1;
            let Some(pids) = prods_by_lhs.get(nt) else {
                continue;
            };
            let nt_is_recursive = pids.iter().any(|&p| {
                cfg.prods
                    .get(p)
                    .is_some_and(|pr| pr.rhs.contains(&CfgSym::NonTerm(nt)))
            });
            for &pi in pids {
                let Some(prod) = cfg.prods.get(pi) else {
                    continue;
                };
                for (k, &sym) in prod.rhs.iter().enumerate() {
                    if term_lit(sym) == Some(sep) {
                        let rest_nullable = prod.rhs[k + 1..].iter().all(|&s| match s {
                            CfgSym::Term(_) => false,
                            CfgSym::NonTerm(rnt) => {
                                can_derive_empty.get(rnt).copied().unwrap_or(false)
                            }
                        });
                        if rest_nullable {
                            return true;
                        }
                    }
                }
                // Follow unit wrapper `A -> B` ONLY when `A` is non-recursive (e.g. optional
                // wrapper `Args -> ArgsNE | ε`). Never follow a recursive list's base-case
                // element rule (`StmtList -> Stmt`) into the element grammar!
                if !nt_is_recursive
                    && let [CfgSym::NonTerm(b)] = prod.rhs.as_slice()
                    && *b < num_nt
                    && !visited[*b]
                {
                    visited[*b] = true;
                    queue.push(*b);
                }
                // Follow tail-factor helper `A -> ... B` where `B` starts with `sep`.
                if let Some(&CfgSym::NonTerm(b)) = prod.rhs.last()
                    && b < num_nt
                    && !visited[b]
                    && prods_by_lhs.get(b).is_some_and(|bpids| {
                        bpids.iter().any(|&bpi| {
                            cfg.prods
                                .get(bpi)
                                .and_then(|bp| bp.rhs.first().copied())
                                .and_then(term_lit)
                                == Some(sep)
                        })
                    })
                {
                    visited[b] = true;
                    queue.push(b);
                }
            }
        }
        false
    };

    // Precompute `sep_id` and `can_trailing_sep` onto every `ProdFormatInfo` once in Pass 0!
    for pf in prod_info.iter_mut() {
        let sep = pf.sep_str.as_deref().unwrap_or(",");
        pf.sep_id = intern_sep(sep_table, sep);
        if (pf.flags & PF_MAYBE_STEERABLE) != 0 && usize::from(pf.lhs_nt) < num_nt {
            pf.can_trailing_sep = (pf.flags & PF_EBNF_SEP_TRAILING) != 0
                || can_accept_trailing_sep(usize::from(pf.lhs_nt), sep);
        }
    }

    let mut plans = Vec::with_capacity(prod_info.len());
    for (prod_idx, pf) in prod_info.iter().enumerate() {
        let Some(prod) = cfg.prods.get(prod_idx) else {
            plans.push(ProdLayoutPlan::default());
            continue;
        };

        // Scope brace flags matching `scope_has_{tight,space}_inside_brace`.
        let scope_tight_brace = pf
            .scope_ids
            .iter()
            .any(|&sid| sid != NO_SCOPE && scopes[usize::from(sid)].tight_inside_brace)
            || scopes.first().is_some_and(|s| s.tight_inside_brace);
        let scope_space_brace = pf
            .scope_ids
            .iter()
            .any(|&sid| sid != NO_SCOPE && scopes[usize::from(sid)].space_inside_brace)
            || scopes.first().is_some_and(|s| s.space_inside_brace);

        let is_block_node = (pf.flags & PF_BLOCK) != 0;
        let is_inline_node = (pf.flags & PF_INLINE) != 0;

        // A. Balanced delimiter matching via stack (`()`, `[]`, `{}`).
        let mut stack: Vec<(usize, &'static str)> = Vec::new();
        let mut balanced_delims: Vec<(usize, usize, bool)> = Vec::new();

        for (i, &sym) in prod.rhs.iter().enumerate() {
            let Some(lit) = term_lit(sym) else {
                continue;
            };
            match lit {
                "(" => stack.push((i, ")")),
                "[" => stack.push((i, "]")),
                "{" => stack.push((i, "}")),
                ")" | "]" | "}" => {
                    if let Some(pos) = stack.iter().rposition(|&(_, exp)| exp == lit) {
                        let (oi, _) = stack.remove(pos);
                        stack.truncate(pos);
                        balanced_delims.push((oi, i, lit == "}"));
                    }
                }
                _ => {}
            }
        }
        balanced_delims.sort_by_key(|&(oi, ci, _)| (oi, ci));
        let raw_braces: Vec<(usize, usize)> = balanced_delims
            .iter()
            .filter(|&&(_, _, is_brace)| is_brace)
            .map(|&(oi, ci, _)| (oi, ci))
            .collect();

        // B. Compile `brace_plans` with exact 1:1 equivalence to `analyze_brace_layout`.
        let raw_count = raw_braces.len();
        let mut brace_plans = Vec::with_capacity(raw_count);
        for (p_idx, &(oi, ci)) in raw_braces.iter().enumerate() {
            let is_last = p_idx + 1 == raw_count;
            let kind = if is_block_node {
                BracePlanKind::AlwaysBlock
            } else if is_last {
                if is_inline_node {
                    if scope_space_brace {
                        BracePlanKind::InlineOnly
                    } else {
                        BracePlanKind::SteeredBrace
                    }
                } else if scope_tight_brace || scope_space_brace {
                    BracePlanKind::InlineOnly
                } else {
                    let tail_can_brace = raw_count == 1
                        && prod.rhs[ci + 1..].iter().any(|&sym| match sym {
                            CfgSym::Term(tid) => Some(tid) == open_brace_tid,
                            CfgSym::NonTerm(nt) => {
                                can_start_with_brace.get(nt).copied().unwrap_or(false)
                            }
                        });
                    if tail_can_brace {
                        BracePlanKind::BlockUnlessFollowedByBrace
                    } else {
                        BracePlanKind::AlwaysBlock
                    }
                }
            } else {
                BracePlanKind::SteeredBrace
            };
            brace_plans.push(BracePairPlan {
                open_idx: u16::try_from(oi).unwrap_or(u16::MAX),
                close_idx: u16::try_from(ci).unwrap_or(u16::MAX),
                kind,
            });
        }

        // C. Compile statically verified `delim_steerables` (strictly `[SteerableList]` or
        //    `[Head, SepLit, SteerableList]` with zero nested delimiters in `inner`).
        let mut delim_steerables = Vec::new();
        for &(oi, ci, is_brace) in &balanced_delims {
            let inner = &prod.rhs[oi + 1..ci];
            let (is_head_tail, list_nt, head_sep_lit) = match inner {
                [CfgSym::NonTerm(nt)] => (false, *nt, None),
                [head, sep_sym, CfgSym::NonTerm(nt)] => {
                    if let Some(hlit) = term_lit(*head)
                        && matches!(hlit, "{" | "}" | "(" | ")" | "[" | "]")
                    {
                        continue;
                    }
                    let Some(slit) = term_lit(*sep_sym) else {
                        continue;
                    };
                    (true, *nt, Some(slit))
                }
                _ => continue,
            };

            let Some(list_prods) = prods_by_lhs.get(list_nt) else {
                continue;
            };
            // Resolve steerable policy for `list_nt` inside this production's `scope_ids`.
            let mut resolved: Option<(String, bool, Option<String>, String, bool)> = None;
            // First check scoped `steerable` overrides on `pf.scope_ids`.
            'scope_loop: for &sid in &pf.scope_ids {
                if sid == NO_SCOPE {
                    continue;
                }
                if let Some(Some(tbl)) = scoped_steerable.get(usize::from(sid)) {
                    for &lpi in list_prods {
                        if let Some(Some(no_trail)) = tbl.get(lpi) {
                            let lpf = &prod_info[lpi];
                            let sep = lpf
                                .sep_str
                                .clone()
                                .or_else(|| {
                                    list_prods
                                        .iter()
                                        .find_map(|&p| prod_info[p].sep_str.clone())
                                })
                                .unwrap_or_else(|| ",".to_owned());
                            let nonterm = rt
                                .prod_meta
                                .get(lpi)
                                .map_or_else(String::new, |m| m.nonterm.clone());
                            resolved = Some((
                                sep,
                                *no_trail,
                                scopes[usize::from(sid)].key.clone(),
                                nonterm,
                                false,
                            ));
                            break 'scope_loop;
                        }
                    }
                }
            }
            if resolved.is_none() {
                for &lpi in list_prods {
                    let lpf = &prod_info[lpi];
                    if (lpf.flags & PF_STEERABLE) != 0 {
                        let sep = lpf
                            .sep_str
                            .clone()
                            .or_else(|| {
                                list_prods
                                    .iter()
                                    .find_map(|&p| prod_info[p].sep_str.clone())
                            })
                            .unwrap_or_else(|| ",".to_owned());
                        let no_trail = (lpf.flags & PF_STEERABLE_NO_TRAIL) != 0;
                        let nonterm = rt
                            .prod_meta
                            .get(lpi)
                            .map_or_else(String::new, |m| m.nonterm.clone());
                        resolved = Some((sep, no_trail, None, nonterm, false));
                        break;
                    }
                }
            }
            if resolved.is_none() {
                for &lpi in list_prods {
                    let lpf = &prod_info[lpi];
                    if (lpf.flags & PF_EBNF_SEP) != 0 {
                        let sep = lpf
                            .sep_str
                            .clone()
                            .or_else(|| {
                                list_prods
                                    .iter()
                                    .find_map(|&p| prod_info[p].sep_str.clone())
                            })
                            .unwrap_or_else(|| ",".to_owned());
                        let nonterm = rt
                            .prod_meta
                            .get(lpi)
                            .map_or_else(String::new, |m| m.nonterm.clone());
                        let explicit_no_trail = (lpf.flags & PF_EBNF_SEP_TRAILING) == 0;
                        resolved = Some((sep, explicit_no_trail, None, nonterm, true));
                        break;
                    }
                }
            }

            let Some((sep_str, explicit_no_trail, scope_cov_key, list_nonterm, is_ebnf_sep)) =
                resolved
            else {
                continue;
            };
            if let Some(slit) = head_sep_lit
                && slit != sep_str
            {
                continue;
            }
            let no_trailing_sep =
                explicit_no_trail || !can_accept_trailing_sep(list_nt, &sep_str);
            let sep_id = intern_sep(sep_table, &sep_str);
            delim_steerables.push(DelimSteerablePlan {
                open_idx: u16::try_from(oi).unwrap_or(u16::MAX),
                close_idx: u16::try_from(ci).unwrap_or(u16::MAX),
                is_brace,
                is_head_tail,
                list_nt: u16::try_from(list_nt).unwrap_or(u16::MAX),
                sep_id,
                sep_str,
                no_trailing_sep,
                scope_cov_key,
                list_nonterm,
                is_ebnf_sep,
            });
        }

        plans.push(ProdLayoutPlan {
            brace_plans,
            delim_steerables,
        });
    }

    (can_derive_empty, plans)
}

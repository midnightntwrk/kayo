#![forbid(unsafe_code)]
//! Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`].
//!
//! Extracted from `lang/cst.rs` (and re-exported there for backwards compatibility) so BOTH the
//! native `kayo-lang` formatter (`fmt/kayo.rs`) and the generic DSL formatter share the exact same
//! [`FmtBuffer`], comment-attachment oracle, `// kayo-fmt: off/on` toggles, and `smashed-line`
//! lint thresholds.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};

use super::lint::{
    GIANT_ATOM_MIN_LEN, SMASHED_LINE_MAX_CHARS, SMASHED_LIST_MIN_ITEMS, SmashedLineLint,
    token_leading_fmt_toggle, update_fmt_off_from_element,
};
use super::oracle::{check_comment_attachment_fidelity, first_diff_line};
use super::trivia_emit::{
    FmtBuffer, first_non_empty_token, first_token, first_token_of_element, last_non_empty_token,
    node_has_comments, write_element_verbatim,
};
use crate::lang::core_ir::{CoreFormatDirective, CoreGrammar, FormatTarget};
use crate::lang::cst::{
    EbnfListKind, GRAMMAR_EOF_KIND, GRAMMAR_ERROR_KIND, GrammarCstResult, PrecArity,
    cached_prod_meta, parse_grammar_cst_resilient,
};
use crate::lang::grammar_lr::{CfgAction, CfgSym, CfgTerm, cached_lalr1_table};
use crate::lang::syntax_tree::{GreenElement, GreenNode, GreenToken, offset_to_line_col};
use crate::lang::trivia::TriviaKind;

/// Coverage & lint summary produced by formatting any user-defined [`CoreGrammar`] (`FMT-1`/`FMT-2`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GenericFmtCoverage {
    /// Production labels (`Enum::Variant` or `CfgProd::label`) formatted.
    pub prods_hit: BTreeSet<String>,
    /// Declared `format { ... }` directive keys exercised during formatting.
    pub directives_hit: BTreeSet<String>,
    /// Adjacent terminal-class pairs `(prev, next)` formatted.
    pub token_pairs_hit: BTreeSet<(String, String)>,
}

impl GenericFmtCoverage {
    /// Merges another [`GenericFmtCoverage`] into `self`.
    pub fn merge(&mut self, other: &Self) {
        self.prods_hit.extend(other.prods_hit.iter().cloned());
        self.directives_hit
            .extend(other.directives_hit.iter().cloned());
        self.token_pairs_hit
            .extend(other.token_pairs_hit.iter().cloned());
    }
}

/// Detailed result of formatting a user-defined [`CoreGrammar`] source string.
#[derive(Debug, Clone)]
pub struct GenericFormatDetailed {
    /// Canonical formatted source text.
    pub formatted: String,
    /// `true` if `formatted == input` (already a fixed point).
    pub unchanged: bool,
    /// Coverage recorded across productions, `format { ... }` directives, and terminal pairs.
    pub coverage: GenericFmtCoverage,
    /// Generic `smashed-line` lints emitted for crammed single-line steerable lists.
    pub lints: Vec<SmashedLineLint>,
}

/// Deliberate generic-formatter fault injections used by `kayo hillclimb` (`FMT-2`) to verify
/// any user-DSL `fmt` corpus kills 100% of formatter regressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GenericFmtMutantKind {
    /// Omit trailing separator on multi-line steerable lists (when trailing sep is enabled).
    DropSteerableTrailingSep,
    /// Drop indentation inside multi-line `block` / `indent` regions.
    DropBlockIndent,
    /// Collapse multi-line steerable lists back to a single line.
    CollapseMultilineSteerable,
    /// Drop same-line trailing comments.
    DropTrailingComment,
    /// Insert spurious space on tight pairs (`tight` / `tight_before` / `tight_inside`).
    BreakTightPair,
}

impl GenericFmtMutantKind {
    /// Exhaustive list of generic formatter mutants.
    pub const ALL: &'static [Self] = &[
        Self::DropSteerableTrailingSep,
        Self::DropBlockIndent,
        Self::CollapseMultilineSteerable,
        Self::DropTrailingComment,
        Self::BreakTightPair,
    ];

    /// Stable mutant identifier for `hillclimb` reports.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::DropSteerableTrailingSep => "generic-fmt-mut::drop-steerable-trailing-sep",
            Self::DropBlockIndent => "generic-fmt-mut::drop-block-indent",
            Self::CollapseMultilineSteerable => "generic-fmt-mut::collapse-multiline-steerable",
            Self::DropTrailingComment => "generic-fmt-mut::drop-trailing-comment",
            Self::BreakTightPair => "generic-fmt-mut::break-tight-pair",
        }
    }
}

/// Enumerates all user-declared production labels in `g` (used by `FMT-2` generic completeness).
#[must_use]
pub fn grammar_production_labels(g: &CoreGrammar) -> Vec<String> {
    let table = cached_lalr1_table(g);
    let metas = cached_prod_meta(g, &table);
    let mut labels = BTreeSet::new();
    for (idx, prod) in table.cfg.prods.iter().enumerate() {
        if matches!(prod.action, CfgAction::UserRule { .. })
            && let Some(m) = metas.prod_meta.get(idx)
        {
            labels.insert(m.label.clone());
        }
    }
    labels.into_iter().collect()
}

/// Enumerates all declared `format { ... }` directive keys in `g` (for `FMT-2` completeness).
#[must_use]
pub fn grammar_format_directive_keys(g: &CoreGrammar) -> Vec<String> {
    cached_format_policy(g).declared_keys.clone()
}

/// Enumerates reachable adjacent terminal-class pairs `(prev, next)` directly from `g`'s
/// `LR(1)` automaton / `FIRST` + `FOLLOW` sets (for `FMT-2` generic token-boundary completeness).
#[must_use]
pub fn reachable_terminal_pairs(g: &CoreGrammar) -> Vec<(String, String)> {
    let table = cached_lalr1_table(g);
    let mut pairs = BTreeSet::new();
    let term_class = |tid: usize| -> Option<String> {
        match &table.cfg.terms[tid] {
            CfgTerm::Eof => None,
            CfgTerm::Lit(s) => Some(format!("lit:{s}")),
            CfgTerm::Tok(name) => Some(format!("tok:{name}")),
        }
    };
    for prod in &table.cfg.prods {
        for i in 0..prod.rhs.len().saturating_sub(1) {
            let left_terms: Vec<usize> = match prod.rhs[i] {
                CfgSym::Term(t) => vec![t],
                CfgSym::NonTerm(_) => continue,
            };
            let right_terms: Vec<usize> = match prod.rhs[i + 1] {
                CfgSym::Term(t) => vec![t],
                CfgSym::NonTerm(nt) => table.cfg.first[nt].iter().copied().collect(),
            };
            for &lt in &left_terms {
                for &rt in &right_terms {
                    if let (Some(a), Some(b)) = (term_class(lt), term_class(rt)) {
                        pairs.insert((a, b));
                    }
                }
            }
        }
    }
    pairs.into_iter().collect()
}

/// Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`]
/// (`FMT-1`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or if the self-check oracle disagrees.
pub fn format_grammar_source(g: &CoreGrammar, src: &str) -> Result<String, String> {
    format_grammar_internal(g, src, None, false).map(|d| d.formatted)
}

/// Formats `src` under `g`, returning formatted output together with [`GenericFmtCoverage`] and
/// generic `smashed-line` lints (`FMT-1`/`FMT-2`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_detailed(
    g: &CoreGrammar,
    src: &str,
) -> Result<GenericFormatDetailed, String> {
    format_grammar_internal(g, src, None, true)
}

/// Formats `src` under `g` with a deliberate [`GenericFmtMutantKind`] fault injected (`FMT-2`).
///
/// # Errors
/// Returns an error message when parsing fails or the self-check oracle kills the mutant.
pub fn format_grammar_source_with_mutant(
    g: &CoreGrammar,
    src: &str,
    mutant: GenericFmtMutantKind,
) -> Result<String, String> {
    format_grammar_internal(g, src, Some(mutant), false).map(|d| d.formatted)
}

/// Compiler-verified cleanup for any user-defined [`CoreGrammar`] (`FMT-13`): expands every
/// generic [`SmashedLineLint`] single-line steerable list by inserting a steering newline and
/// verifying AST equality + re-parse + idempotence.
///
/// # Errors
/// Returns an error message on parse failure or AST drift.
pub fn expand_grammar_smashed_lines(g: &CoreGrammar, src: &str) -> Result<(String, usize), String> {
    let initial = format_grammar_source_detailed(g, src)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut edited = initial.formatted.clone();
    let mut spans: Vec<(usize, usize)> = initial.lints.iter().map(|l| (l.start, l.end)).collect();
    spans.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut expanded = 0usize;
    for (s, e) in spans {
        if e > s && e <= edited.len() && edited.is_char_boundary(s) {
            edited.insert(s, '\n');
            expanded += 1;
        }
    }
    let after = format_grammar_source_detailed(g, &edited)?;
    let before_cst = parse_grammar_cst_resilient(g, &initial.formatted);
    let after_cst = parse_grammar_cst_resilient(g, &after.formatted);
    if before_cst.ast != after_cst.ast {
        return Err("generic expand-smashed drifted AST".to_owned());
    }
    Ok((after.formatted, expanded))
}

fn format_grammar_internal(
    g: &CoreGrammar,
    src: &str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<GenericFormatDetailed, String> {
    let before = parse_grammar_cst_resilient(g, src);
    if !before.is_ok() {
        let first = before
            .diagnostics
            .first()
            .map_or_else(|| "parse failed".to_owned(), |d| d.message.clone());
        return Err(first);
    }
    let policy = cached_format_policy(g);
    let (formatted, coverage, lints) =
        format_grammar_cst_once(&before, &policy, src, mutant, collect_coverage);
    if formatted == src && mutant.is_none() {
        return Ok(GenericFormatDetailed {
            formatted,
            unchanged: true,
            coverage,
            lints,
        });
    }
    let after = parse_grammar_cst_resilient(g, &formatted);
    if !after.is_ok() {
        let diag = after
            .diagnostics
            .first()
            .map_or_else(|| "unknown".to_owned(), |d| d.message.clone());
        return Err(format!(
            "generic formatter self-check failed: output did not re-parse ({diag}):\n{formatted}"
        ));
    }
    if before.ast != after.ast
        && !asts_equivalent_modulo_trailing_sep(before.ast.as_ref(), after.ast.as_ref())
    {
        return Err("generic formatter self-check failed: AST drifted".to_owned());
    }
    if let Err(detail) = check_comment_attachment_fidelity(&before.root, &after.root) {
        return Err(format!(
            "generic formatter self-check failed: comments changed ({detail})"
        ));
    }
    let (second, _, after_lints) =
        format_grammar_cst_once(&after, &policy, &formatted, mutant, false);
    if second != formatted {
        return Err(format!(
            "generic formatter self-check failed: output is not idempotent ({})",
            first_diff_line(&formatted, &second)
        ));
    }
    Ok(GenericFormatDetailed {
        formatted,
        unchanged: false,
        coverage,
        lints: after_lints,
    })
}

#[derive(Debug, Default, Clone)]
struct SpaceScope {
    tight_before: BTreeSet<String>,
    tight_after: BTreeSet<String>,
    space_before: BTreeSet<String>,
    space_after: BTreeSet<String>,
    tight_inside: Vec<(String, String)>,
    space_inside: Vec<(String, String)>,
    steerable_targets: BTreeMap<String, bool>,
}

#[derive(Debug, Default, Clone)]
struct CompiledFormatPolicy {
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
    steerable_targets: BTreeMap<String, bool>,
    verbatim_targets: BTreeSet<String>,
    declared_keys: Vec<String>,
}

fn cached_format_policy(g: &CoreGrammar) -> Arc<CompiledFormatPolicy> {
    static CACHE: OnceLock<Mutex<BTreeMap<String, Arc<CompiledFormatPolicy>>>> = OnceLock::new();
    let key = g.fmt_policy_blake3();
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Arc::clone(hit);
    }
    let compiled = Arc::new(CompiledFormatPolicy::from_grammar(g));
    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 64 {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&compiled));
    }
    compiled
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

impl CompiledFormatPolicy {
    fn from_grammar(g: &CoreGrammar) -> Self {
        let mut policy = Self::default();
        let Some(spec) = &g.format else {
            return policy;
        };
        for dir in &spec.directives {
            policy.apply_directive(None, dir);
        }
        policy.declared_keys.sort();
        policy.declared_keys.dedup();
        policy
    }

    fn scope_mut(&mut self, scope: Option<&str>) -> &mut SpaceScope {
        match scope {
            Some(k) => self.scoped.entry(k.to_owned()).or_default(),
            None => &mut self.root_scope,
        }
    }

    fn apply_directive(&mut self, scope: Option<&str>, dir: &CoreFormatDirective) {
        let prefix = scope.map_or_else(String::new, |s| format!("in:{s}:"));
        match dir {
            CoreFormatDirective::TightBefore(_)
            | CoreFormatDirective::TightAfter(_)
            | CoreFormatDirective::TightAround(_)
            | CoreFormatDirective::SpaceBefore(_)
            | CoreFormatDirective::SpaceAfter(_)
            | CoreFormatDirective::TightInside { .. }
            | CoreFormatDirective::SpaceInside { .. } => {
                self.apply_spacing_directive(scope, &prefix, dir);
            }
            CoreFormatDirective::Scoped { scopes, directives } => {
                for sc in scopes {
                    let sk = format_target_key(sc);
                    for inner in directives {
                        self.apply_directive(Some(&sk), inner);
                    }
                }
            }
            _ => self.apply_layout_directive(scope, &prefix, dir),
        }
    }

    fn apply_spacing_directive(
        &mut self,
        scope: Option<&str>,
        prefix: &str,
        dir: &CoreFormatDirective,
    ) {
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
            _ => {}
        }
    }

    fn apply_layout_directive(
        &mut self,
        scope: Option<&str>,
        prefix: &str,
        dir: &CoreFormatDirective,
    ) {
        match dir {
            CoreFormatDirective::Tight(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}tight:{k}"));
                    self.tight_targets.insert(k);
                }
            }
            CoreFormatDirective::Line(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}line:{k}"));
                    self.line_targets.insert(k);
                }
            }
            CoreFormatDirective::SoftLine(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}soft_line:{k}"));
                    self.soft_line_targets.insert(k);
                }
            }
            CoreFormatDirective::BlankLine(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}blank_line:{k}"));
                    self.blank_line_targets.insert(k);
                }
            }
            CoreFormatDirective::Chain(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}chain:{k}"));
                    self.chain_targets.insert(k);
                }
            }
            CoreFormatDirective::Group(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}group:{k}"));
                    self.group_targets.insert(k);
                }
            }
            CoreFormatDirective::Block(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}block:{k}"));
                    self.block_targets.insert(k);
                }
            }
            CoreFormatDirective::Inline(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}inline:{k}"));
                    self.inline_targets.insert(k);
                }
            }
            CoreFormatDirective::Indent(ts) => {
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}indent:{k}"));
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
                    self.declared_keys.push(format!("{prefix}verbatim:{k}"));
                    self.verbatim_targets.insert(k);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GenericFmtToggle {
    Active,
    VerbatimOff,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DelimListMode {
    Steerable,
    ForceMultilineBlock,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TightMode {
    Normal,
    ShallowTight,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpenedInside {
    Tight,
    Space,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpaceOverride {
    Tight,
    Space,
}

fn format_grammar_cst_once<'a>(
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (String, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let mut f = GenericCstFormatter {
        cst,
        policy,
        src,
        mutant,
        collect_coverage,
        buf: FmtBuffer::new(cst.root.text_len + 64, 4),
        prev_text: None,
        prev_had_trailing_trivia: false,
        prev_space_after: None,
        fmt_toggle: GenericFmtToggle::Active,
        current_node_scopes: [None, None],
        current_node_tight: TightMode::Normal,
        active_tight_inside: Vec::new(),
        active_space_inside: Vec::new(),
        just_opened_inside: None,
        coverage: GenericFmtCoverage::default(),
        lints: Vec::new(),
    };
    f.fmt_node(&cst.root, 0, DelimListMode::Steerable);
    if !f.buf.out.is_empty() && !f.buf.out.ends_with('\n') {
        f.buf.out.push('\n');
    }
    (f.buf.out, f.coverage, f.lints)
}

struct GenericCstFormatter<'a> {
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    buf: FmtBuffer,
    prev_text: Option<&'a str>,
    prev_had_trailing_trivia: bool,
    /// Trailing space/tight override carried from the previous token across child-node entry
    /// (e.g., `!` in `!b`, `-` in `-1`, `.` in `forall x: U8. { ... }`).
    prev_space_after: Option<SpaceOverride>,
    fmt_toggle: GenericFmtToggle,
    /// Shallow scopes active ONLY for direct token children of the current production (fixes E4).
    current_node_scopes: [Option<(&'a str, &'a SpaceScope)>; 2],
    /// Shallow tight mode active ONLY for internal boundaries of the current production (fixes E3).
    current_node_tight: TightMode,
    active_tight_inside: Vec<&'a str>,
    active_space_inside: Vec<&'a str>,
    just_opened_inside: Option<OpenedInside>,
    coverage: GenericFmtCoverage,
    lints: Vec<SmashedLineLint>,
}

impl<'a> GenericCstFormatter<'a> {
    fn effective_indent(&self) -> usize {
        if self.mutant == Some(GenericFmtMutantKind::DropBlockIndent) {
            0
        } else {
            self.buf.indent
        }
    }

    fn ensure_newline(&mut self) {
        self.buf.ensure_newline();
        self.prev_text = None;
        self.prev_space_after = None;
    }

    fn ensure_blank_line(&mut self) {
        self.buf.ensure_blank_line();
        self.prev_text = None;
        self.prev_space_after = None;
    }

    fn record_directive(&mut self, prefix: Option<&str>, kind: &str, arg: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{arg}"),
            None => format!("{kind}:{arg}"),
        };
        self.coverage.directives_hit.insert(key);
    }

    fn record_pair_directive(&mut self, prefix: Option<&str>, kind: &str, a: &str, b: &str) {
        if !self.collect_coverage {
            return;
        }
        let key = match prefix {
            Some(s) => format!("in:{s}:{kind}:{a}:{b}"),
            None => format!("{kind}:{a}:{b}"),
        };
        self.coverage.directives_hit.insert(key);
    }

    fn match_tight_inside_opener(&self, text: &str) -> Option<(Option<&'a str>, &'a str)> {
        for (sk, sc) in self.current_node_scopes.into_iter().flatten() {
            for (open, close) in &sc.tight_inside {
                if open == text {
                    return Some((Some(sk), close.as_str()));
                }
            }
        }
        for (open, close) in &self.policy.root_scope.tight_inside {
            if open == text {
                return Some((None, close.as_str()));
            }
        }
        None
    }

    fn match_space_inside_opener(&self, text: &str) -> Option<(Option<&'a str>, &'a str)> {
        for (sk, sc) in self.current_node_scopes.into_iter().flatten() {
            for (open, close) in &sc.space_inside {
                if open == text {
                    return Some((Some(sk), close.as_str()));
                }
            }
        }
        for (open, close) in &self.policy.root_scope.space_inside {
            if open == text {
                return Some((None, close.as_str()));
            }
        }
        None
    }

    fn check_scope_space(
        &mut self,
        sk: Option<&str>,
        sc: &SpaceScope,
        prev: &str,
        next: &str,
    ) -> Option<bool> {
        if sc.space_before.contains(next) {
            self.record_directive(sk, "space_before", next);
            return Some(true);
        }
        if sc.space_after.contains(prev) {
            self.record_directive(sk, "space_after", prev);
            return Some(true);
        }
        if sc.tight_before.contains(next) {
            self.record_directive(sk, "tight_before", next);
            self.record_directive(sk, "tight_around", next);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        if sc.tight_after.contains(prev) {
            self.record_directive(sk, "tight_after", prev);
            self.record_directive(sk, "tight_around", prev);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        None
    }

    fn decide_space(
        &mut self,
        prev: &str,
        next: &str,
        adjacent_raw: bool,
        at_first_child: bool,
    ) -> bool {
        if self.just_opened_inside == Some(OpenedInside::Tight) {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if self.just_opened_inside == Some(OpenedInside::Space) {
            if self.active_space_inside.last().is_some_and(|c| *c == next) {
                return false;
            }
            return true;
        }
        if self.active_tight_inside.last().is_some_and(|c| *c == next) {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if self.active_space_inside.last().is_some_and(|c| *c == next) {
            return true;
        }
        // Honor scoped `space_after` / `tight_after` / `ShallowTight` carried from `prev` token
        // (e.g. `forall x: U8. {`, `!b`, `-1`) BEFORE falling through to root rules!
        if let Some(ov) = self.prev_space_after {
            return match ov {
                SpaceOverride::Space => true,
                SpaceOverride::Tight => self.mutant == Some(GenericFmtMutantKind::BreakTightPair),
            };
        }
        if !at_first_child && self.current_node_tight == TightMode::ShallowTight {
            return self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        }
        if prev == ">" && next == ">" && adjacent_raw {
            return false;
        }
        // Explicit `in Scope { tight_before / space_before }` applies even at `idx == 0`
        // (e.g. `KOptRuleParams` starting with `(` or `KOptTypeParams::Some` starting with `<`),
        // whereas `ShallowTight` above is strictly internal (`!at_first_child`).
        let scopes = self.current_node_scopes;
        for (sk, sc) in scopes.into_iter().flatten() {
            if let Some(decision) = self.check_scope_space(Some(sk), sc, prev, next) {
                return decision;
            }
        }
        if let Some(decision) = self.check_scope_space(None, &self.policy.root_scope, prev, next) {
            return decision;
        }
        if matches!(next, "," | ";" | ")" | "]") {
            return false;
        }
        if matches!(prev, "(" | "[") {
            return false;
        }
        true
    }

    fn compute_space_after_override(&mut self, text: &str, has_more_siblings: bool) -> Option<SpaceOverride> {
        let scopes = self.current_node_scopes;
        for (sk, sc) in scopes.into_iter().flatten() {
            if sc.space_after.contains(text) {
                self.record_directive(Some(sk), "space_after", text);
                return Some(SpaceOverride::Space);
            }
            if sc.tight_after.contains(text) {
                self.record_directive(Some(sk), "tight_after", text);
                self.record_directive(Some(sk), "tight_around", text);
                return Some(SpaceOverride::Tight);
            }
        }
        if has_more_siblings && self.current_node_tight == TightMode::ShallowTight {
            return Some(SpaceOverride::Tight);
        }
        None
    }

    fn lookup_steerable(&self, nt: &str, ctor: Option<&str>) -> Option<bool> {
        for (_, sc) in self.current_node_scopes.into_iter().flatten() {
            if let Some(&no_trail) = sc.steerable_targets.get(nt) {
                return Some(no_trail);
            }
            if let Some(c) = ctor
                && let Some(&no_trail) = sc.steerable_targets.get(c)
            {
                return Some(no_trail);
            }
        }
        self.policy
            .steerable_targets
            .get(nt)
            .copied()
            .or_else(|| ctor.and_then(|c| self.policy.steerable_targets.get(c).copied()))
    }

    fn try_emit_fmt_off_element(&mut self, el: &GreenElement) -> bool {
        let leading_toggle = first_token_of_element(el).and_then(token_leading_fmt_toggle);
        if leading_toggle == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        if self.fmt_toggle == GenericFmtToggle::Active && leading_toggle != Some(true) {
            return false;
        }
        let mut raw = String::new();
        write_element_verbatim(&mut raw, el);
        let slice = if self.buf.out.ends_with('\n') {
            if let Some(rest) = raw.strip_prefix("\r\n") {
                rest
            } else if let Some(rest) = raw.strip_prefix('\n') {
                rest
            } else {
                raw.as_str()
            }
        } else {
            raw.as_str()
        };
        self.buf.push_verbatim(slice);
        self.prev_text = None;
        self.fmt_toggle = if update_fmt_off_from_element(el, true) {
            GenericFmtToggle::VerbatimOff
        } else {
            GenericFmtToggle::Active
        };
        true
    }

    fn fmt_node(&mut self, node: &'a GreenNode, byte_start: usize, list_mode: DelimListMode) {
        // E13: Preserve resilient CPCT+ error subtrees verbatim.
        if node.kind == GRAMMAR_ERROR_KIND {
            let raw = node.full_text();
            self.buf.push_verbatim(&raw);
            self.prev_text = None;
            return;
        }

        let meta = self.cst.prod_info(node.kind);
        if let Some(m) = meta {
            if self.collect_coverage {
                self.coverage.prods_hit.insert(m.label.clone());
            }
            if self.try_fmt_verbatim_or_steerable(node, byte_start, m, list_mode) {
                return;
            }
            if self.try_fmt_chain(node, byte_start, m) {
                return;
            }
        }

        let saved_scopes = self.current_node_scopes;
        let saved_tight = self.current_node_tight;
        let (is_block_node, is_inline_node, is_line_nt) = self.enter_node_policy(meta);

        // E12: Dual-brace production (e.g. `KRuleBody::TransBrace`: `{ init } { diffs }`):
        // if a production has 2 `{...}` pairs and the second pair is non-empty, keep the first
        // pair inline and format only the last pair as a block.
        let brace_info = analyze_brace_layout(node, is_block_node, is_inline_node, self);

        // E5: Handle delimited non-block inline `{ ... }` containers owning a direct steerable list
        // (while `(...)` and `[...]` steerable pairs are handled per-span in `fmt_node_children`
        // so productions with BOTH `(` KParamList `)` AND `{` KBlock `}` like `KFnDecl::Fn` format
        // multi-line parameter lists with proper indentation!).
        if !brace_info.format_as_block
            && self.try_fmt_delimited_steerable_container(node, byte_start)
        {
            self.current_node_scopes = saved_scopes;
            self.current_node_tight = saved_tight;
            return;
        }

        self.fmt_node_children(node, byte_start, meta, &brace_info, is_line_nt);

        // `soft_line <Target>`: emit trailing newline iff the node's final token had a trailing `\n`.
        if let Some(m) = meta {
            let soft_hit = m
                .ctor
                .as_deref()
                .filter(|c| self.policy.soft_line_targets.contains(*c))
                .or_else(|| {
                    self.policy
                        .soft_line_targets
                        .contains(&m.nonterm)
                        .then_some(m.nonterm.as_str())
                });
            if let Some(key) = soft_hit {
                self.record_directive(None, "soft_line", key);
                if super::trivia_emit::last_token(node)
                    .is_some_and(GreenToken::has_trailing_newline)
                {
                    self.ensure_newline();
                }
            }
        }

        self.current_node_scopes = saved_scopes;
        self.current_node_tight = saved_tight;
    }

    /// Formats `chain <Ctor, ...>` author-steered flat-indented infix chains (`|>`, `&&`, `||`, `==>`).
    fn try_fmt_chain(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
        m: &'a crate::lang::cst::GrammarProdMeta,
    ) -> bool {
        let Some(ctor) = m.ctor.as_deref() else {
            return false;
        };
        if !self.policy.chain_targets.contains(ctor) || node.children.len() != 3 {
            return false;
        }
        let mut head: Option<(usize, &'a GreenElement)> = None;
        let mut links: Vec<(&'a GreenToken, usize, &'a GreenElement)> = Vec::new();
        self.flatten_chain(node, byte_start, &mut head, &mut links);
        let Some((head_off, head_el)) = head else {
            return false;
        };
        if links.is_empty() {
            return false;
        }

        let mut any_break = false;
        let mut step_breaks: Vec<(bool, bool)> = Vec::with_capacity(links.len());
        let mut prev_el = head_el;
        for &(op_tok, _, rhs_el) in &links {
            let break_before = op_tok.has_leading_newline()
                || super::trivia_emit::last_token_of_element(prev_el)
                    .is_some_and(GreenToken::has_trailing_newline);
            let break_after = op_tok.has_trailing_newline()
                || first_token_of_element(rhs_el).is_some_and(GreenToken::has_leading_newline);
            if break_before || break_after {
                any_break = true;
            }
            step_breaks.push((break_before, break_after));
            prev_el = rhs_el;
        }
        if !any_break {
            return false;
        }

        self.record_directive(None, "chain", ctor);
        match head_el {
            GreenElement::Node(n) => self.fmt_node(n, head_off, DelimListMode::Steerable),
            GreenElement::Token(t) => self.emit_token(t),
        }
        for ((op_tok, rhs_off, rhs_el), (break_before, break_after)) in
            links.into_iter().zip(step_breaks)
        {
            if break_before {
                self.buf.indent += 1;
                self.ensure_newline();
                self.emit_token(op_tok);
                self.buf.indent = self.buf.indent.saturating_sub(1);
            } else {
                self.emit_token(op_tok);
                if break_after {
                    self.ensure_newline();
                }
            }
            match rhs_el {
                GreenElement::Node(n) => self.fmt_node(n, rhs_off, DelimListMode::Steerable),
                GreenElement::Token(t) => self.emit_token(t),
            }
        }
        true
    }

    fn flatten_chain(
        &self,
        node: &'a GreenNode,
        byte_start: usize,
        head: &mut Option<(usize, &'a GreenElement)>,
        links: &mut Vec<(&'a GreenToken, usize, &'a GreenElement)>,
    ) {
        if node.children.len() == 3
            && let GreenElement::Token(op_tok) = &node.children[1]
            && self
                .cst
                .prod_info(node.kind)
                .and_then(|m| m.ctor.as_deref())
                .is_some_and(|c| self.policy.chain_targets.contains(c))
        {
            let lhs = &node.children[0];
            let rhs = &node.children[2];
            let lhs_len = lhs.text_len();
            let op_len = op_tok.text_len;
            let rhs_off = byte_start + lhs_len + op_len;

            if let GreenElement::Node(lhs_node) = lhs
                && lhs_node.children.len() == 3
                && self
                    .cst
                    .prod_info(lhs_node.kind)
                    .and_then(|m| m.ctor.as_deref())
                    .is_some_and(|c| self.policy.chain_targets.contains(c))
            {
                self.flatten_chain(lhs_node, byte_start, head, links);
            } else {
                *head = Some((byte_start, lhs));
            }
            if let GreenElement::Node(rhs_node) = rhs
                && rhs_node.children.len() == 3
                && self
                    .cst
                    .prod_info(rhs_node.kind)
                    .and_then(|m| m.ctor.as_deref())
                    .is_some_and(|c| self.policy.chain_targets.contains(c))
            {
                let mut rhs_head = None;
                let mut rhs_links = Vec::new();
                self.flatten_chain(rhs_node, rhs_off, &mut rhs_head, &mut rhs_links);
                if let Some((rh_off, rh_el)) = rhs_head {
                    links.push((op_tok, rh_off, rh_el));
                    links.extend(rhs_links);
                    return;
                }
            }
            links.push((op_tok, rhs_off, rhs));
        }
    }

    fn try_fmt_verbatim_or_steerable(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
        m: &'a crate::lang::cst::GrammarProdMeta,
        list_mode: DelimListMode,
    ) -> bool {
        if let Some(ctor) = &m.ctor
            && self.policy.verbatim_targets.contains(ctor)
        {
            self.record_directive(None, "verbatim", ctor);
            self.emit_verbatim_node(node);
            return true;
        }
        if self.policy.verbatim_targets.contains(&m.nonterm) {
            self.record_directive(None, "verbatim", &m.nonterm);
            self.emit_verbatim_node(node);
            return true;
        }
        if let Some(no_trailing_sep) = self.lookup_steerable(&m.nonterm, m.ctor.as_deref()) {
            self.record_directive(None, "steerable", &m.nonterm);
            let sep = match &m.ebnf_list {
                EbnfListKind::Sep(s) => s.as_str(),
                _ => ",",
            };
            if self.try_fmt_steerable_list(node, byte_start, sep, no_trailing_sep, list_mode) {
                return true;
            }
        } else if let EbnfListKind::Sep(sep) = &m.ebnf_list {
            // Default implicit EBNF `{E sep}*` to `no_trailing_sep = true` (fixes KORE!).
            if self.try_fmt_steerable_list(node, byte_start, sep, true, list_mode) {
                return true;
            }
        }
        false
    }

    fn enter_node_policy(
        &mut self,
        meta: Option<&'a crate::lang::cst::GrammarProdMeta>,
    ) -> (bool, bool, bool) {
        let mut new_scopes: [Option<(&'a str, &'a SpaceScope)>; 2] = [None, None];
        let mut slot = 0usize;
        let mut is_tight = false;
        let mut is_block = false;
        let mut is_inline = false;
        let mut is_line_nt = false;

        if let Some(m) = meta {
            if let Some(ctor) = &m.ctor
                && let Some(sc) = self.policy.scoped.get(ctor)
            {
                new_scopes[slot] = Some((ctor.as_str(), sc));
                slot += 1;
            }
            if let Some(sc) = self.policy.scoped.get(&m.nonterm)
                && slot < 2
            {
                new_scopes[slot] = Some((m.nonterm.as_str(), sc));
            }
            is_tight = m
                .ctor
                .as_ref()
                .is_some_and(|c| self.policy.tight_targets.contains(c))
                || self.policy.tight_targets.contains(&m.nonterm)
                || m.prec_arity == PrecArity::Unary;
            if let Some(c) = &m.ctor {
                if self.policy.tight_targets.contains(c) {
                    self.record_directive(None, "tight", c);
                }
                if self.policy.block_targets.contains(c) {
                    self.record_directive(None, "block", c);
                    is_block = true;
                }
                if self.policy.inline_targets.contains(c) {
                    self.record_directive(None, "inline", c);
                    is_inline = true;
                }
            }
            if self.policy.block_targets.contains(&m.nonterm) {
                self.record_directive(None, "block", &m.nonterm);
                is_block = true;
            }
            if self.policy.inline_targets.contains(&m.nonterm) {
                self.record_directive(None, "inline", &m.nonterm);
                is_inline = true;
            }
            if self.policy.line_targets.contains(&m.nonterm) {
                self.record_directive(None, "line", &m.nonterm);
                is_line_nt = true;
            }
        }

        // Shallow scopes & shallow tight: active ONLY for this node's direct children!
        self.current_node_scopes = new_scopes;
        self.current_node_tight = if is_tight {
            TightMode::ShallowTight
        } else {
            TightMode::Normal
        };
        (is_block, is_inline, is_line_nt)
    }

    fn fmt_node_children(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
        meta: Option<&'a crate::lang::cst::GrammarProdMeta>,
        brace_info: &BraceLayout,
        is_line_nt: bool,
    ) {
        let mut cur_offset = byte_start;
        let mut prev_was_nonempty_blank_list = false;
        let mut inside_block_braces = false;
        let mut idx = 0usize;

        while idx < node.children.len() {
            let el = &node.children[idx];
            let el_len = el.text_len();
            if inside_block_braces && self.try_emit_fmt_off_element(el) {
                cur_offset += el_len;
                idx += 1;
                continue;
            }

            // E5b: Handle `(...)` / `[...]` steerable parameter/arg lists inside productions that
            // ALSO own a `{ ... }` block (e.g. `KFnDecl::Fn`, `KTopItem::Query`).
            if matches!(el, GreenElement::Token(t) if matches!(&*t.text, "(" | "["))
                && let Some((close_idx, consumed_bytes)) =
                    self.try_fmt_inline_delim_span(node, idx, cur_offset)
            {
                cur_offset += consumed_bytes;
                idx = close_idx + 1;
                continue;
            }

            // Check `blank_line` / `line` / `indent` directives on `Ctor.field` bindings.
            if self.try_fmt_child_binding(
                meta,
                idx,
                el,
                cur_offset,
                &mut prev_was_nonempty_blank_list,
            ) {
                cur_offset += el_len;
                idx += 1;
                continue;
            }

            let child_list_mode = if inside_block_braces {
                DelimListMode::ForceMultilineBlock
            } else {
                DelimListMode::Steerable
            };

            match el {
                GreenElement::Node(child) => {
                    // E8: Preserve single author blank line inside `block` / `line` bodies.
                    if (inside_block_braces || is_line_nt)
                        && first_token(child).is_some_and(GreenToken::has_leading_blank_line)
                        && !self.buf.out.ends_with("{\n")
                        && self.buf.at_line_start()
                    {
                        self.ensure_blank_line();
                    }
                    self.fmt_node(child, cur_offset, child_list_mode);
                    // E2: Suppress newline before a terminator token (`;`, `,`).
                    let next_is_terminator = node.children.get(idx + 1).is_some_and(|n| {
                        matches!(n, GreenElement::Token(t) if matches!(&*t.text, ";" | ","))
                    });
                    if is_line_nt
                        && node.children.len() == 2
                        && !next_is_terminator
                        && idx + 1 < node.children.len()
                        && self.cst.prod_info(child.kind).map(|cm| cm.nonterm.as_str())
                            != meta.map(|m| m.nonterm.as_str())
                    {
                        self.ensure_newline();
                    }
                }
                GreenElement::Token(tok) => {
                    if let Some((_, _, is_empty)) = brace_info.block_open(idx) {
                        self.emit_token(tok);
                        if !is_empty {
                            self.ensure_newline();
                            self.buf.indent += 1;
                            inside_block_braces = true;
                        }
                    } else if let Some((_, _, is_empty)) = brace_info.block_close(idx) {
                        inside_block_braces = false;
                        if is_empty {
                            self.prev_text = None;
                            self.emit_token(tok);
                        } else {
                            if token_leading_fmt_toggle(tok) == Some(false) {
                                self.fmt_toggle = GenericFmtToggle::Active;
                            }
                            self.buf
                                .emit_dangling_leading_comments(tok, self.effective_indent());
                            self.buf.indent = self.buf.indent.saturating_sub(1);
                            self.ensure_newline();
                            self.emit_token_skip_leading_comments(tok);
                        }
                    } else {
                        let has_more = idx + 1 < node.children.len();
                        self.emit_token_in_node(tok, idx == 0, has_more);
                        if (inside_block_braces || is_line_nt) && &*tok.text == ";" {
                            self.ensure_newline();
                        }
                    }
                }
            }
            cur_offset += el_len;
            idx += 1;
        }
    }

    /// Formats a `(...)` or `[...]` slice inside `node.children` starting at `open_idx` when it
    /// encloses a multi-line steerable list, bumping indentation cleanly even inside block-owning
    /// productions like `KFnDecl::Fn`.
    fn try_fmt_inline_delim_span(
        &mut self,
        node: &'a GreenNode,
        open_idx: usize,
        open_offset: usize,
    ) -> Option<(usize, usize)> {
        let GreenElement::Token(open_tok) = &node.children[open_idx] else {
            return None;
        };
        let expected_close = match &*open_tok.text {
            "(" => ")",
            "[" => "]",
            _ => return None,
        };
        let mut close_idx = None;
        for (i, el) in node.children.iter().enumerate().skip(open_idx + 1) {
            if let GreenElement::Token(t) = el
                && &*t.text == expected_close
            {
                close_idx = Some(i);
                break;
            }
        }
        let close_idx = close_idx?;
        if close_idx <= open_idx + 1 {
            return None;
        }
        let GreenElement::Token(close_tok) = &node.children[close_idx] else {
            return None;
        };
        let inner = &node.children[open_idx + 1..close_idx];
        let mut sep_str: &str = ",";
        let mut no_trailing_sep = false;
        let mut found_steerable = false;
        for el in inner {
            if let GreenElement::Node(n) = el
                && let Some(cm) = self.cst.prod_info(n.kind)
            {
                if let Some(nt_flag) = self.lookup_steerable(&cm.nonterm, cm.ctor.as_deref()) {
                    found_steerable = true;
                    no_trailing_sep = nt_flag;
                    if let EbnfListKind::Sep(s) = &cm.ebnf_list {
                        sep_str = s.as_str();
                    }
                    break;
                }
                if let EbnfListKind::Sep(s) = &cm.ebnf_list {
                    found_steerable = true;
                    no_trailing_sep = true;
                    sep_str = s.as_str();
                    break;
                }
            }
        }
        if !found_steerable {
            return None;
        }

        let mut items: Vec<(usize, &'a GreenElement)> = Vec::new();
        let mut seps: Vec<&'a GreenToken> = Vec::new();
        let mut cur = open_offset + open_tok.text_len;
        for el in inner {
            let len = el.text_len();
            collect_inner_steerable_elements(self.cst, el, cur, sep_str, &mut items, &mut seps);
            cur += len;
        }
        if items.is_empty() {
            return None;
        }
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(Some(open_tok), Some(close_tok), &items, &seps);
        let has_trailing_sep = seps.len() >= items.len();
        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        if collapse || !(has_trailing_sep || has_newline || has_line_comment) {
            return None;
        }

        self.emit_token_plain(open_tok);
        self.ensure_newline();
        self.buf.indent += 1;
        self.emit_steerable_multiline_items(&items, &seps, sep_str, no_trailing_sep);

        if token_leading_fmt_toggle(close_tok) == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        self.buf
            .emit_dangling_leading_comments(close_tok, self.effective_indent());
        self.buf.indent = self.buf.indent.saturating_sub(1);
        self.ensure_newline();
        self.emit_token_skip_leading_comments(close_tok);

        let consumed: usize = node.children[open_idx..=close_idx]
            .iter()
            .map(GreenElement::text_len)
            .sum();
        Some((close_idx, consumed))
    }

    fn try_fmt_child_binding(
        &mut self,
        meta: Option<&'a crate::lang::cst::GrammarProdMeta>,
        idx: usize,
        el: &'a GreenElement,
        cur_offset: usize,
        prev_was_nonempty_blank_list: &mut bool,
    ) -> bool {
        let Some(m) = meta else {
            return false;
        };
        let Some(ctor) = m.ctor.as_deref() else {
            return false;
        };
        let Some(field) = m.child_bindings.get(idx).and_then(Option::as_deref) else {
            return false;
        };
        let GreenElement::Node(child_node) = el else {
            return false;
        };
        let bk = format!("{ctor}.{field}");
        if self.policy.blank_line_targets.contains(&bk) {
            self.record_directive(None, "blank_line", &bk);
            // E1: Emit blank line between consecutive non-empty sibling `blank_line` lists
            // (e.g. `KProgram::Program.items` followed by `KProgram::Program.tests`).
            if *prev_was_nonempty_blank_list && child_node.text_len > 0 {
                self.ensure_blank_line();
            }
            let emitted = self.fmt_vertical_list(child_node, cur_offset, true);
            if emitted > 0 {
                *prev_was_nonempty_blank_list = true;
            }
            return true;
        }
        if self.policy.line_targets.contains(&bk) {
            self.record_directive(None, "line", &bk);
            self.fmt_vertical_list(child_node, cur_offset, false);
            return true;
        }
        if self.policy.indent_targets.contains(&bk) {
            self.record_directive(None, "indent", &bk);
            self.ensure_newline();
            self.buf.indent += 1;
            self.fmt_node(child_node, cur_offset, DelimListMode::Steerable);
            self.buf.indent = self.buf.indent.saturating_sub(1);
            self.ensure_newline();
            return true;
        }
        false
    }

    /// E5: Handles delimited containers `open ... close` (`(...)`, `[...]`, inline `{...}`) that
    /// directly own a steerable list child (or head+tail tuple `open a "," rest close`), inspecting
    /// ONLY shallow delimiter + list-level trivia and bumping `self.buf.indent` when multi-line.
    fn try_fmt_delimited_steerable_container(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
    ) -> bool {
        let Some((open_idx, close_idx, open_tok, close_tok)) = find_delim_pair(node) else {
            return false;
        };
        if close_idx <= open_idx + 1 {
            return false;
        }
        let inner = &node.children[open_idx + 1..close_idx];

        // Identify either a single steerable list child OR a head + "," + tail steerable list.
        let mut sep_str: &str = ",";
        let mut no_trailing_sep = false;
        let mut found_steerable = false;
        for el in inner {
            if let GreenElement::Node(n) = el
                && let Some(cm) = self.cst.prod_info(n.kind)
            {
                if let Some(nt_flag) = self.lookup_steerable(&cm.nonterm, cm.ctor.as_deref()) {
                    found_steerable = true;
                    no_trailing_sep = nt_flag;
                    if let EbnfListKind::Sep(s) = &cm.ebnf_list {
                        sep_str = s.as_str();
                    }
                    break;
                }
                if let EbnfListKind::Sep(s) = &cm.ebnf_list {
                    found_steerable = true;
                    no_trailing_sep = true;
                    sep_str = s.as_str();
                    break;
                }
            }
        }
        if !found_steerable {
            return false;
        }

        // Collect flattened items and direct separator tokens across `inner`.
        let mut items: Vec<(usize, &'a GreenElement)> = Vec::new();
        let mut seps: Vec<&'a GreenToken> = Vec::new();
        let mut cur = byte_start;
        for el in &node.children[..=open_idx] {
            cur += el.text_len();
        }
        for el in inner {
            let len = el.text_len();
            collect_inner_steerable_elements(self.cst, el, cur, sep_str, &mut items, &mut seps);
            cur += len;
        }
        if items.is_empty() {
            return false;
        }

        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(Some(open_tok), Some(close_tok), &items, &seps);
        let has_trailing_sep = seps.len() >= items.len();

        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        let is_multiline = !collapse && (has_trailing_sep || has_newline || has_line_comment);
        if !is_multiline {
            return false;
        }

        // Emit prefix children up to `open_idx`.
        let mut prefix_off = byte_start;
        for el in &node.children[..open_idx] {
            let len = el.text_len();
            match el {
                GreenElement::Node(n) => self.fmt_node(n, prefix_off, DelimListMode::Steerable),
                GreenElement::Token(t) => self.emit_token(t),
            }
            prefix_off += len;
        }
        self.emit_token_plain(open_tok);
        self.ensure_newline();
        self.buf.indent += 1;

        self.emit_steerable_multiline_items(&items, &seps, sep_str, no_trailing_sep);

        if token_leading_fmt_toggle(close_tok) == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        self.buf
            .emit_dangling_leading_comments(close_tok, self.effective_indent());
        self.buf.indent = self.buf.indent.saturating_sub(1);
        self.ensure_newline();
        self.emit_token_skip_leading_comments(close_tok);

        let mut suffix_off = byte_start;
        for el in &node.children[..=close_idx] {
            suffix_off += el.text_len();
        }
        for el in &node.children[close_idx + 1..] {
            let len = el.text_len();
            match el {
                GreenElement::Node(n) => self.fmt_node(n, suffix_off, DelimListMode::Steerable),
                GreenElement::Token(t) => self.emit_token(t),
            }
            suffix_off += len;
        }
        true
    }

    fn emit_steerable_multiline_items(
        &mut self,
        items: &[(usize, &'a GreenElement)],
        seps: &[&'a GreenToken],
        sep: &str,
        no_trailing_sep: bool,
    ) {
        let emit_trailing = !no_trailing_sep
            && self.mutant != Some(GenericFmtMutantKind::DropSteerableTrailingSep);
        let len = items.len();
        for (idx, &(off, item)) in items.iter().enumerate() {
            if self.try_emit_fmt_off_element(item) {
                continue;
            }
            if first_token_of_element(item).is_some_and(GreenToken::has_leading_blank_line)
                && self.buf.at_line_start()
                && !self.buf.out.ends_with("{\n")
            {
                self.ensure_blank_line();
            }
            match item {
                GreenElement::Node(n) => self.fmt_node(n, off, DelimListMode::Steerable),
                GreenElement::Token(t) => self.emit_token(t),
            }
            let is_last = idx + 1 == len;
            if !is_last || emit_trailing {
                if let Some(&sep_tok) = seps.get(idx) {
                    self.emit_token(sep_tok);
                } else {
                    self.buf.insert_sep_at_last_token(sep);
                }
            }
            self.ensure_newline();
        }
    }

    fn emit_verbatim_node(&mut self, node: &'a GreenNode) {
        let Some(first) = first_non_empty_token(node) else {
            return;
        };
        let last = last_non_empty_token(node).unwrap_or(first);

        // Emit leading comments of first token via shared FmtBuffer (no raw.trim() teleport!).
        let res = self.buf.emit_leading_comments(
            first,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line || res.emitted_inline_block {
            self.prev_text = None;
        }
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text
            && self.decide_space(prev, &first.text, false, true)
        {
            self.buf.out.push(' ');
        }

        // Emit exact interior bytes from first.text through last.text (preserving raw interior
        // spacing verbatim while handling boundary trivia cleanly).
        let raw = node.full_text();
        let lead_trim = first.leading_len;
        let trail_len = last.text_len - last.leading_len - last.text.len();
        let end = raw.len().saturating_sub(trail_len);
        let interior = raw.get(lead_trim..end).unwrap_or(raw.trim());
        self.buf.push_token_text(interior);

        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments(last, drop);
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(&last.text);
            self.prev_had_trailing_trivia = !last.trailing.is_empty();
            self.prev_space_after = None;
        }
    }

    fn fmt_vertical_list(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
        blank_lines: bool,
    ) -> usize {
        let mut items: Vec<(usize, &'a GreenNode)> = Vec::new();
        collect_repeated_items(self.cst, node, byte_start, &mut items);
        let count = items.len();
        if count > 0 && !self.buf.at_line_start() {
            self.ensure_newline();
        }
        let mut prev_group_key: Option<&'a str> = None;
        for (idx, (off, item)) in items.into_iter().enumerate() {
            // Check `// kayo-fmt: off` on vertical list items.
            let leading_toggle = first_token(item).and_then(token_leading_fmt_toggle);
            if leading_toggle == Some(false) {
                self.fmt_toggle = GenericFmtToggle::Active;
            }
            if self.fmt_toggle == GenericFmtToggle::VerbatimOff || leading_toggle == Some(true) {
                if idx > 0 && self.fmt_toggle == GenericFmtToggle::Active && blank_lines {
                    self.ensure_blank_line();
                }
                let raw = item.full_text();
                let emitted = if self.buf.out.ends_with("\n\n") {
                    raw.trim_start_matches(['\n', '\r'])
                } else {
                    raw.as_str()
                };
                self.buf.push_verbatim(emitted);
                self.ensure_newline();
                self.fmt_toggle = if super::lint::update_fmt_off_from_node(item, true) {
                    GenericFmtToggle::VerbatimOff
                } else {
                    GenericFmtToggle::Active
                };
                prev_group_key = None;
                continue;
            }

            let cur_key = self.item_group_key(item);
            if idx > 0 {
                let grouped = cur_key.is_some_and(|c| {
                    prev_group_key.is_some_and(|pk| {
                        self.policy.group_targets.contains(c)
                            && self.policy.group_targets.contains(pk)
                            && (pk == c || both_same_group_family(pk, c))
                    })
                });
                let author_blank = first_token(item).is_some_and(GreenToken::has_leading_blank_line);
                if grouped && !author_blank {
                    if let Some(c) = cur_key {
                        self.record_directive(None, "group", c);
                    }
                    self.ensure_newline();
                } else if blank_lines || author_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
            }
            self.fmt_node(item, off, DelimListMode::Steerable);
            self.ensure_newline();
            prev_group_key = cur_key;
        }
        count
    }

    /// E11: Resolves the constructor key for `group` matching, unwrapping left-factored wrapper
    /// productions (e.g. `KGrammarItemDecl::IdentRule` -> `KGrammarIdentTail::*`) when the outer
    /// ctor is not directly in `group_targets`.
    fn item_group_key(&self, item: &'a GreenNode) -> Option<&'a str> {
        let outer = self.cst.prod_info(item.kind).and_then(|m| m.ctor.as_deref());
        if let Some(c) = outer
            && self.policy.group_targets.contains(c)
        {
            return Some(c);
        }
        for el in &item.children {
            if let GreenElement::Node(n) = el
                && let Some(c) = self.cst.prod_info(n.kind).and_then(|m| m.ctor.as_deref())
                && self.policy.group_targets.contains(c)
            {
                return Some(c);
            }
        }
        outer
    }

    fn try_fmt_steerable_list(
        &mut self,
        node: &'a GreenNode,
        byte_start: usize,
        sep: &str,
        no_trailing_sep: bool,
        list_mode: DelimListMode,
    ) -> bool {
        let mut items: Vec<(usize, &'a GreenElement)> = Vec::new();
        let mut seps: Vec<&'a GreenToken> = Vec::new();
        collect_separated_items(self.cst, node, byte_start, sep, &mut items, &mut seps);
        if items.is_empty() {
            return false;
        }
        let has_trailing_sep = seps.len() >= items.len();
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(None, None, &items, &seps);

        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        let force_block = list_mode == DelimListMode::ForceMultilineBlock;
        let is_multiline =
            !collapse && (force_block || has_trailing_sep || has_newline || has_line_comment);

        if is_multiline {
            if !self.buf.at_line_start() {
                self.ensure_newline();
            }
            self.emit_steerable_multiline_items(&items, &seps, sep, no_trailing_sep);
        } else {
            let start_out = self.buf.out.len();
            let len = items.len();
            for (idx, (off, item)) in items.into_iter().enumerate() {
                match item {
                    GreenElement::Node(n) => self.fmt_node(n, off, DelimListMode::Steerable),
                    GreenElement::Token(t) => self.emit_token(t),
                }
                if idx + 1 < len {
                    if let Some(&sep_tok) = seps.get(idx) {
                        self.emit_token(sep_tok);
                    } else {
                        self.buf.push_token_text(sep);
                        self.prev_text = Some(if sep == "," { "," } else { ";" });
                    }
                }
            }
            let rendered_width = self.buf.out.len().saturating_sub(start_out);
            if len >= SMASHED_LIST_MIN_ITEMS
                && rendered_width > SMASHED_LINE_MAX_CHARS
                && !has_giant_token(node)
            {
                let (line, col) = offset_to_line_col(self.src, byte_start);
                self.lints.push(SmashedLineLint {
                    start: byte_start,
                    end: byte_start + node.text_len,
                    line,
                    col,
                    kind: self.cst.kind_name(node.kind),
                    item_count: len,
                    width: rendered_width,
                    message: format!(
                        "{len}-item {} crammed onto one {rendered_width}-char line; add a newline or trailing `{sep}` to expand",
                        self.cst.kind_name(node.kind)
                    ),
                });
            }
        }
        true
    }

    fn emit_token_skip_leading_comments(&mut self, tok: &'a GreenToken) {
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        }
        self.buf.push_token_text(&tok.text);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments(tok, drop);
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(&tok.text);
            self.prev_had_trailing_trivia = !tok.trailing.is_empty();
            self.prev_space_after = None;
        }
    }

    fn emit_token_plain(&mut self, tok: &'a GreenToken) {
        let res = self.buf.emit_leading_comments(
            tok,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line || res.emitted_inline_block {
            self.prev_text = None;
            self.prev_space_after = None;
        }
        let text: &'a str = &tok.text;
        let adjacent_raw = !self.prev_had_trailing_trivia && tok.leading.is_empty();
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text {
            if self.collect_coverage {
                self.coverage
                    .token_pairs_hit
                    .insert((prev.to_owned(), text.to_owned()));
            }
            if self.decide_space(prev, text, adjacent_raw, false) {
                self.buf.out.push(' ');
            }
        }
        self.buf.push_token_text(text);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments(tok, drop);
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(text);
            self.prev_had_trailing_trivia = !tok.trailing.is_empty();
            self.prev_space_after = None;
        }
    }

    fn emit_token(&mut self, tok: &'a GreenToken) {
        self.emit_token_in_node(tok, false, false);
    }

    fn emit_token_in_node(&mut self, tok: &'a GreenToken, at_first_child: bool, has_more_siblings: bool) {
        if tok.kind == GRAMMAR_EOF_KIND {
            self.buf.emit_eof_comments(tok, self.effective_indent());
            self.prev_text = None;
            self.prev_space_after = None;
            return;
        }

        let res = self.buf.emit_leading_comments(
            tok,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line || res.emitted_inline_block {
            self.prev_text = None;
            self.prev_space_after = None;
        }

        let text: &'a str = &tok.text;
        let adjacent_raw = !self.prev_had_trailing_trivia && tok.leading.is_empty();

        let closing_tight = self.active_tight_inside.last().is_some_and(|c| *c == text);
        let closing_space = self.active_space_inside.last().is_some_and(|c| *c == text);

        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text {
            if self.collect_coverage {
                self.coverage
                    .token_pairs_hit
                    .insert((prev.to_owned(), text.to_owned()));
            }
            if self.decide_space(prev, text, adjacent_raw, at_first_child) {
                self.buf.out.push(' ');
            }
        }

        self.just_opened_inside = None;
        if closing_tight {
            self.active_tight_inside.pop();
        } else if closing_space {
            self.active_space_inside.pop();
        } else if let Some((sk, close)) = self.match_tight_inside_opener(text) {
            self.record_pair_directive(sk, "tight_inside", text, close);
            self.active_tight_inside.push(close);
            self.just_opened_inside = Some(OpenedInside::Tight);
        } else if let Some((sk, close)) = self.match_space_inside_opener(text) {
            self.record_pair_directive(sk, "space_inside", text, close);
            self.active_space_inside.push(close);
            self.just_opened_inside = Some(OpenedInside::Space);
        }

        let space_after_ov = self.compute_space_after_override(text, has_more_siblings);
        self.buf.push_token_text(text);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments(tok, drop);
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(text);
            self.prev_had_trailing_trivia = !tok.trailing.is_empty();
            self.prev_space_after = space_after_ov;
        }
    }
}

struct BraceLayout {
    format_as_block: bool,
    /// `(open_idx, close_idx, is_empty)` for every `{ ... }` pair in `node.children` that should
    /// be formatted as a multi-line indented block.
    block_pairs: Vec<(usize, usize, bool)>,
}

impl BraceLayout {
    fn block_open(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.block_pairs.iter().copied().find(|&(o, _, _)| o == idx)
    }

    fn block_close(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.block_pairs.iter().copied().find(|&(_, c, _)| c == idx)
    }
}

fn analyze_brace_layout(
    node: &GreenNode,
    is_block_node: bool,
    is_inline_node: bool,
    f: &GenericCstFormatter<'_>,
) -> BraceLayout {
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    let mut cur_open: Option<usize> = None;
    for (idx, el) in node.children.iter().enumerate() {
        if let GreenElement::Token(t) = el {
            if &*t.text == "{" && cur_open.is_none() {
                cur_open = Some(idx);
            } else if &*t.text == "}"
                && let Some(oi) = cur_open.take()
            {
                pairs.push((oi, idx));
            }
        }
    }
    if pairs.is_empty() {
        return BraceLayout {
            format_as_block: false,
            block_pairs: Vec::new(),
        };
    }

    let last_pair_idx = pairs.len() - 1;
    let mut block_pairs = Vec::new();
    for (p_idx, &(oi, ci)) in pairs.iter().enumerate() {
        let is_last = p_idx == last_pair_idx;
        let followed_by_brace_child = pairs.len() == 1
            && node.children[ci + 1..]
                .iter()
                .any(|el| first_token_of_element(el).is_some_and(|t| &*t.text == "{"));
        let brace_styled_inline = is_inline_node
            || followed_by_brace_child
            || f.match_tight_inside_opener("{").is_some()
            || f.match_space_inside_opener("{").is_some();

        let open_nl = matches!(&node.children[oi], GreenElement::Token(t) if t.has_trailing_newline());
        let close_nl = matches!(&node.children[ci], GreenElement::Token(t) if t.has_leading_newline());
        let steered_multiline = open_nl || close_nl;

        let as_block = if is_block_node {
            true
        } else if is_last {
            !brace_styled_inline
                || (is_inline_node
                    && steered_multiline
                    && f.match_space_inside_opener("{").is_none())
        } else {
            // Earlier `{ ... }` pairs in multi-brace productions (`if c { t } else { f } { diffs }`)
            // are steerable: multi-line iff the author placed a newline after `{` or before `}`.
            steered_multiline
        };
        if !as_block {
            continue;
        }
        let inner_empty = node.children[oi + 1..ci]
            .iter()
            .all(|el| el.text_len() == 0 && !element_has_comments(el));
        let close_has_comments = matches!(
            &node.children[ci],
            GreenElement::Token(t)
                if t.leading
                    .iter()
                    .any(crate::lang::syntax_tree::TriviaItem::is_comment)
        );
        block_pairs.push((oi, ci, inner_empty && !close_has_comments));
    }

    BraceLayout {
        format_as_block: !block_pairs.is_empty(),
        block_pairs,
    }
}

fn shallow_steerable_trivia(
    open_tok: Option<&GreenToken>,
    close_tok: Option<&GreenToken>,
    items: &[(usize, &GreenElement)],
    seps: &[&GreenToken],
) -> (bool, bool) {
    let mut has_newline = open_tok.is_some_and(GreenToken::has_trailing_newline)
        || close_tok.is_some_and(GreenToken::has_leading_newline);
    let mut has_line_comment = open_tok.is_some_and(|t| {
        t.trailing
            .iter()
            .any(|tr| tr.kind == TriviaKind::LineComment)
    }) || close_tok.is_some_and(|t| {
        t.leading
            .iter()
            .any(|tr| tr.kind == TriviaKind::LineComment)
    });
    for sep_tok in seps {
        if sep_tok.has_leading_newline() || sep_tok.has_trailing_newline() {
            has_newline = true;
        }
        if sep_tok.has_line_comment() {
            has_line_comment = true;
        }
    }
    for &(_, item) in items {
        if let Some(ft) = first_token_of_element(item) {
            if ft.has_leading_newline() {
                has_newline = true;
            }
            if ft.leading.iter().any(|t| t.kind == TriviaKind::LineComment) {
                has_line_comment = true;
            }
        }
        if let Some(lt) = super::trivia_emit::last_token_of_element(item) {
            if lt.has_trailing_newline() {
                has_newline = true;
            }
            if lt
                .trailing
                .iter()
                .any(|t| t.kind == TriviaKind::LineComment)
            {
                has_line_comment = true;
            }
        }
    }
    (has_newline, has_line_comment)
}

fn find_delim_pair(node: &GreenNode) -> Option<(usize, usize, &GreenToken, &GreenToken)> {
    let mut open: Option<(usize, &GreenToken, &str)> = None;
    for (idx, el) in node.children.iter().enumerate() {
        if let GreenElement::Token(t) = el {
            match &*t.text {
                "(" => open = Some((idx, t, ")")),
                "[" => open = Some((idx, t, "]")),
                "{" => open = Some((idx, t, "}")),
                close => {
                    if let Some((oi, ot, expected)) = open
                        && close == expected
                    {
                        return Some((oi, idx, ot, t));
                    }
                }
            }
        }
    }
    None
}

fn element_has_comments(el: &GreenElement) -> bool {
    match el {
        GreenElement::Token(t) => t.has_comments(),
        GreenElement::Node(n) => node_has_comments(n),
    }
}

fn has_giant_token(node: &GreenNode) -> bool {
    node.children.iter().any(|el| match el {
        GreenElement::Node(n) => has_giant_token(n),
        GreenElement::Token(t) => t.text.len() >= GIANT_ATOM_MIN_LEN,
    })
}

fn both_same_group_family(a: &str, b: &str) -> bool {
    let is_grammar_rule = |s: &str| {
        s == "KGrammarItemDecl::InlineToken"
            || s.starts_with("KGrammarItemDecl::Rule")
            || s.starts_with("KGrammarIdentTail::")
    };
    is_grammar_rule(a) && is_grammar_rule(b)
}

fn collect_repeated_items<'a>(
    cst: &GrammarCstResult,
    node: &'a GreenNode,
    byte_start: usize,
    out: &mut Vec<(usize, &'a GreenNode)>,
) {
    let is_list_wrapper = cst
        .prod_info(node.kind)
        .is_some_and(|m| m.ebnf_list == EbnfListKind::Many || m.nonterm.ends_with("List"));
    if is_list_wrapper {
        let mut off = byte_start;
        for el in &node.children {
            let len = el.text_len();
            if let GreenElement::Node(n) = el {
                collect_repeated_items(cst, n, off, out);
            }
            off += len;
        }
    } else if !node.children.is_empty() {
        out.push((byte_start, node));
    }
}

fn collect_inner_steerable_elements<'a>(
    cst: &GrammarCstResult,
    el: &'a GreenElement,
    byte_start: usize,
    sep: &str,
    items: &mut Vec<(usize, &'a GreenElement)>,
    seps: &mut Vec<&'a GreenToken>,
) {
    match el {
        GreenElement::Token(t) if &*t.text == sep => seps.push(t),
        GreenElement::Node(n)
            if cst
                .prod_info(n.kind)
                .is_some_and(|m| matches!(m.ebnf_list, EbnfListKind::Sep(_)) || m.nonterm.ends_with("List")) =>
        {
            collect_separated_items(cst, n, byte_start, sep, items, seps);
        }
        other if other.text_len() > 0 => items.push((byte_start, other)),
        _ => {}
    }
}

/// Compares two reduced grammar ASTs allowing canonical trailing-separator normalization
/// (`ListTy::Cons(x, ListTy::Nil) == ListTy::Single(x)`), which occurs whenever a hand-written
/// LR(1) list nonterminal distinguishes `Single(x)` from `Cons(x, Nil)` on trailing commas.
fn asts_equivalent_modulo_trailing_sep(
    a: Option<&crate::lang::core_eval::Val>,
    b: Option<&crate::lang::core_eval::Val>,
) -> bool {
    use crate::lang::core_eval::Val;
    fn norm(v: &Val) -> Val {
        match v {
            Val::List(xs) => Val::List(xs.iter().map(norm).collect()),
            Val::Tuple(a, b) => Val::Tuple(Box::new(norm(a)), Box::new(norm(b))),
            Val::Some(inner) => Val::Some(Box::new(norm(inner))),
            Val::Ctor(e, variant, args) => {
                let nargs: Vec<Val> = args.iter().map(norm).collect();
                if variant == "Cons"
                    && nargs.len() == 2
                    && matches!(&nargs[1], Val::Ctor(e2, v2, a2) if e2 == e && v2 == "Nil" && a2.is_empty())
                {
                    return Val::Ctor(e.clone(), "Single".to_owned(), vec![nargs[0].clone()]);
                }
                Val::Ctor(e.clone(), variant.clone(), nargs)
            }
            other => other.clone(),
        }
    }
    match (a, b) {
        (Some(va), Some(vb)) => norm(va) == norm(vb),
        (None, None) => true,
        _ => false,
    }
}

fn collect_separated_items<'a>(
    cst: &GrammarCstResult,
    node: &'a GreenNode,
    byte_start: usize,
    sep: &str,
    items: &mut Vec<(usize, &'a GreenElement)>,
    seps: &mut Vec<&'a GreenToken>,
) {
    let my_nt = cst.prod_info(node.kind).map(|m| m.nonterm.as_str());
    let mut off = byte_start;
    for el in &node.children {
        let len = el.text_len();
        match el {
            GreenElement::Token(t) if &*t.text == sep => seps.push(t),
            GreenElement::Node(n)
                if cst.prod_info(n.kind).map(|m| m.nonterm.as_str()) == my_nt
                    || cst
                        .prod_info(n.kind)
                        .is_some_and(|m| matches!(m.ebnf_list, EbnfListKind::Sep(_))) =>
            {
                collect_separated_items(cst, n, off, sep, items, seps);
            }
            other if other.text_len() > 0 => {
                items.push((off, other));
            }
            _ => {}
        }
        off += len;
    }
}

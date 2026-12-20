#![forbid(unsafe_code)]
//! Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`].
//!
//! Powered by Wave B's flat index-based [`SyntaxArena`] (`FMT-20`) and integer-indexed
//! [`CompiledFormatPolicy`] (`prod_flags` + per-scope dense `term_flags` tables) so every node and
//! token formatting decision runs in `O(1)` with zero per-node `BTreeSet<String>` lookups and zero
//! recursive tree scans.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use super::lint::{
    GIANT_ATOM_MIN_LEN, LintTextEdit, SMASHED_LINE_MAX_CHARS, SMASHED_LIST_MIN_ITEMS,
    SmashedLineLint, arena_token_leading_fmt_toggle, arena_token_trailing_fmt_toggle,
    collect_fmt_off_byte_ranges_arena, update_fmt_off_from_arena_child,
};
use super::oracle::{
    check_comment_attachment_fidelity_arena, check_token_spelling_fidelity_arena, first_diff_line,
};
use super::trivia_emit::FmtBuffer;
use crate::lang::core_ir::{CoreFormatDirective, CoreGrammar, FormatTarget};
use crate::lang::cst::{
    EbnfListKind, GRAMMAR_EOF_KIND, GRAMMAR_ERROR_KIND, GRAMMAR_NT_BASE, GrammarCstResult,
    PrecArity, parse_grammar_cst_resilient, parse_grammar_cst_with_options,
};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::grammar_lr::{CfgAction, CfgTerm};
use crate::lang::syntax_tree::{
    ARENA_NO_TOKEN, ArenaChild, NodeId, SyntaxArena, SyntaxKind, TokenId, offset_to_line_col,
};
use crate::lang::trivia::TriviaKind;

/// High-level declarative `format { ... }` directive category for 2D formatter coverage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FmtDirectiveKind {
    /// `block` multi-line brace layout.
    Block,
    /// `inline` single-line brace layout.
    Inline,
    /// `line` one-item-per-line vertical layout.
    Line,
    /// `soft_line` author-steered trailing newline.
    SoftLine,
    /// `blank_line` vertical list separated by blank lines.
    BlankLine,
    /// `chain` flat-indented infix operator chain.
    Chain,
    /// `group` adjacent declaration grouping.
    Group,
    /// `steerable` trailing-sep / newline-steered list.
    Steerable,
    /// `tight` zero-space production/group layout.
    Tight,
}

impl FmtDirectiveKind {
    /// All canonical directive kinds in deterministic order.
    pub const ALL: &'static [Self] = &[
        Self::Block,
        Self::Inline,
        Self::Line,
        Self::SoftLine,
        Self::BlankLine,
        Self::Chain,
        Self::Group,
        Self::Steerable,
        Self::Tight,
    ];

    /// Stable lowercase identifier for coverage keys (`fmt_2d::<dir>::<trivia>`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Block => "block",
            Self::Inline => "inline",
            Self::Line => "line",
            Self::SoftLine => "soft_line",
            Self::BlankLine => "blank_line",
            Self::Chain => "chain",
            Self::Group => "group",
            Self::Steerable => "steerable",
            Self::Tight => "tight",
        }
    }

    #[must_use]
    const fn bit(self) -> u16 {
        match self {
            Self::Block => 1 << 0,
            Self::Inline => 1 << 1,
            Self::Line => 1 << 2,
            Self::SoftLine => 1 << 3,
            Self::BlankLine => 1 << 4,
            Self::Chain => 1 << 5,
            Self::Group => 1 << 6,
            Self::Steerable => 1 << 7,
            Self::Tight => 1 << 8,
        }
    }
}

/// Zero-allocation `Copy` bitset of active enclosing [`FmtDirectiveKind`]s during CST walks
/// (shared by 2D formatter coverage and `[[fmt_pattern]]` matching).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DirectiveMask(u16);

impl DirectiveMask {
    /// Empty directive set.
    pub const EMPTY: Self = Self(0);

    const INLINE_SCOPED_BITS: u16 = FmtDirectiveKind::Chain.bit()
        | FmtDirectiveKind::Tight.bit()
        | FmtDirectiveKind::Steerable.bit()
        | FmtDirectiveKind::Group.bit();

    /// Returns a new mask with `d` enabled.
    #[must_use]
    pub const fn with(self, d: FmtDirectiveKind) -> Self {
        Self(self.0 | d.bit())
    }

    /// Returns `true` if `d` is active in this mask.
    #[must_use]
    pub const fn contains(self, d: FmtDirectiveKind) -> bool {
        (self.0 & d.bit()) != 0
    }

    /// Strips outer inline/chain/steerable/group directives when entering a nested `Block`/`Inline`.
    #[must_use]
    pub const fn scope_at_block_boundary(self) -> Self {
        Self(self.0 & !Self::INLINE_SCOPED_BITS)
    }

    /// Iterates every active [`FmtDirectiveKind`] in canonical order without duplicates.
    pub fn iter(self) -> impl Iterator<Item = FmtDirectiveKind> {
        FmtDirectiveKind::ALL
            .iter()
            .copied()
            .filter(move |&d| self.contains(d))
    }
}

/// Concrete Roslyn/Biome trivia and structural shape classification for 2D formatter coverage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FmtTriviaShape {
    /// Leading `//` comment on its own line.
    OwnLineComment,
    /// Trailing `//` comment on the same line as a token.
    TrailingLineComment,
    /// Inline `/* ... */` comment on the same line before a following token.
    InlineBlockComment,
    /// Leading `/* ... */` comment occurring after a newline (e.g. `\n /* c */ ;`).
    NewlineBlockComment,
    /// Own-line `// kayo-fmt: off` directive in leading trivia.
    FmtOffOwnLine,
    /// Trailing `// kayo-fmt: off` directive on the same line as code.
    FmtOffTrailing,
    /// Preserved blank line in leading trivia.
    BlankLine,
    /// Comment attached to the synthetic `Eof` token.
    EofComment,
    /// Empty container/list (0 elements).
    Empty,
    /// Single-element container/list.
    SingleElem,
    /// Multi-line container/chain/list.
    MultiLine,
}

impl FmtTriviaShape {
    /// Exhaustive list of all trivia & container shapes.
    pub const ALL: &'static [Self] = &[
        Self::OwnLineComment,
        Self::TrailingLineComment,
        Self::InlineBlockComment,
        Self::NewlineBlockComment,
        Self::FmtOffOwnLine,
        Self::FmtOffTrailing,
        Self::BlankLine,
        Self::EofComment,
        Self::Empty,
        Self::SingleElem,
        Self::MultiLine,
    ];

    /// Stable `snake_case` identifier for coverage keys.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::OwnLineComment => "own_line_comment",
            Self::TrailingLineComment => "trailing_line_comment",
            Self::InlineBlockComment => "inline_block_comment",
            Self::NewlineBlockComment => "newline_block_comment",
            Self::FmtOffOwnLine => "fmt_off_own_line",
            Self::FmtOffTrailing => "fmt_off_trailing",
            Self::BlankLine => "blank_line",
            Self::EofComment => "eof_comment",
            Self::Empty => "empty",
            Self::SingleElem => "single_elem",
            Self::MultiLine => "multi_line",
        }
    }

    /// Returns `true` for trivia shapes that require at least one comment token in the grammar.
    #[must_use]
    pub const fn is_comment_shape(self) -> bool {
        matches!(
            self,
            Self::OwnLineComment
                | Self::TrailingLineComment
                | Self::InlineBlockComment
                | Self::NewlineBlockComment
                | Self::FmtOffOwnLine
                | Self::FmtOffTrailing
                | Self::EofComment
        )
    }
}

/// Enumerates genuinely achievable `(FmtDirectiveKind, FmtTriviaShape)` 2D coverage cells for a
/// grammar based strictly on the directive kinds declared in its `format { ... }` block.
#[must_use]
#[expect(clippy::too_many_lines, reason = "maps declared format directives to applicable 2D trivia shapes")]
pub fn applicable_directive_trivia_pairs(
    declared_keys: &[String],
) -> Vec<(FmtDirectiveKind, FmtTriviaShape)> {
    let mut kinds = BTreeSet::new();
    for k in declared_keys {
        let bare = k.rsplit_once(':').map_or(k.as_str(), |(lhs, _)| {
            lhs.rsplit_once(':').map_or(lhs, |(_, verb)| verb)
        });
        let verb = k
            .strip_prefix("in:")
            .and_then(|rest| rest.split_once(':'))
            .map_or(k.as_str(), |(_, tail)| tail)
            .split(':')
            .next()
            .unwrap_or(bare);
        match verb {
            "block" => {
                kinds.insert(FmtDirectiveKind::Block);
            }
            "inline" => {
                kinds.insert(FmtDirectiveKind::Inline);
            }
            "line" => {
                kinds.insert(FmtDirectiveKind::Line);
            }
            "soft_line" => {
                kinds.insert(FmtDirectiveKind::SoftLine);
            }
            "blank_line" => {
                kinds.insert(FmtDirectiveKind::BlankLine);
            }
            "chain" => {
                kinds.insert(FmtDirectiveKind::Chain);
            }
            "group" => {
                kinds.insert(FmtDirectiveKind::Group);
            }
            "steerable" => {
                kinds.insert(FmtDirectiveKind::Steerable);
            }
            "tight" => {
                kinds.insert(FmtDirectiveKind::Tight);
            }
            _ => {}
        }
    }

    let mut out = Vec::new();
    for kind in kinds {
        let shapes: &[FmtTriviaShape] = match kind {
            FmtDirectiveKind::Block => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::InlineBlockComment,
                FmtTriviaShape::NewlineBlockComment,
                FmtTriviaShape::FmtOffOwnLine,
                FmtTriviaShape::BlankLine,
                FmtTriviaShape::Empty,
                FmtTriviaShape::MultiLine,
            ],
            FmtDirectiveKind::Steerable => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::InlineBlockComment,
                FmtTriviaShape::NewlineBlockComment,
                FmtTriviaShape::FmtOffOwnLine,
                FmtTriviaShape::Empty,
                FmtTriviaShape::SingleElem,
                FmtTriviaShape::MultiLine,
            ],
            FmtDirectiveKind::Inline => &[
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::InlineBlockComment,
                FmtTriviaShape::Empty,
                FmtTriviaShape::SingleElem,
            ],
            FmtDirectiveKind::Line | FmtDirectiveKind::BlankLine => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::BlankLine,
                FmtTriviaShape::FmtOffOwnLine,
            ],
            FmtDirectiveKind::Chain => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::MultiLine,
            ],
            FmtDirectiveKind::Group => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::BlankLine,
            ],
            FmtDirectiveKind::Tight => &[
                FmtTriviaShape::TrailingLineComment,
                FmtTriviaShape::InlineBlockComment,
            ],
            FmtDirectiveKind::SoftLine => &[
                FmtTriviaShape::OwnLineComment,
                FmtTriviaShape::TrailingLineComment,
            ],
        };
        for &shape in shapes {
            out.push((kind, shape));
        }
    }
    out
}

/// Coarse terminal role used for bounded 2D LR-reachable spacing-boundary coverage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpacingTokenRole {
    /// Identifier, keyword, or scalar literal atom (identical spacing behavior).
    Atom,
    /// Opening delimiter (`(`, `[`, `{`).
    OpenDelim,
    /// Closing delimiter (`)`, `]`, `}`).
    CloseDelim,
    /// Operator or punctuation token.
    Punct,
}

impl SpacingTokenRole {
    /// Classifies a `CfgTerm` into its coarse spacing role (`None` for `Eof`).
    #[must_use]
    pub fn of_term(term: &CfgTerm) -> Option<Self> {
        match term {
            CfgTerm::Eof => None,
            CfgTerm::Tok(_) => Some(Self::Atom),
            CfgTerm::Lit(s) => match s.as_str() {
                "(" | "[" | "{" => Some(Self::OpenDelim),
                ")" | "]" | "}" => Some(Self::CloseDelim),
                _ if s
                    .as_bytes()
                    .first()
                    .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_') =>
                {
                    Some(Self::Atom)
                }
                _ => Some(Self::Punct),
            },
        }
    }

    /// Stable short role tag.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Atom => "atom",
            Self::OpenDelim => "open",
            Self::CloseDelim => "close",
            Self::Punct => "punct",
        }
    }
}

fn collect_directional_spacing_lits(declared_keys: &[String]) -> (BTreeSet<&str>, BTreeSet<&str>) {
    let mut check_before = BTreeSet::new();
    let mut check_after = BTreeSet::new();
    for include_scoped in [false, true] {
        for k in declared_keys {
            if !include_scoped && k.starts_with("in:") {
                continue;
            }
            if let Some((_, tail)) = k.rsplit_once(':') {
                if k.contains("tight_before:") || k.contains("space_before:") {
                    check_before.insert(tail);
                }
                if k.contains("tight_after:") || k.contains("space_after:") {
                    check_after.insert(tail);
                }
                if k.contains("tight_around:") {
                    check_before.insert(tail);
                    check_after.insert(tail);
                }
            }
        }
        if !check_before.is_empty() || !check_after.is_empty() {
            break;
        }
    }
    (check_before, check_after)
}

/// Computes exact `LR(1)`-reachable 2D spacing boundary obligations for every spacing-directive
/// literal `L` declared in `format { ... }`, respecting directive direction:
/// - `tight_before` / `space_before` -> `(prev_role -> lit:L)`
/// - `tight_after` / `space_after` -> `(lit:L -> next_role)`
/// - `tight_around` -> both directions
#[must_use]
pub(crate) fn reachable_lr_spacing_boundaries(
    rt: &CompiledGrammarRuntime,
    declared_keys: &[String],
) -> Vec<(String, String)> {
    let (check_before, check_after) = collect_directional_spacing_lits(declared_keys);
    if check_before.is_empty() && check_after.is_empty() {
        return Vec::new();
    }

    let table = &rt.table;
    let mut out = BTreeSet::new();
    for row in &table.actions {
        for (&a_tid, &act) in row {
            let crate::lang::grammar_lr::LrAction::Shift(s1) = act else {
                continue;
            };
            let Some(a_term) = table.cfg.terms.get(a_tid) else {
                continue;
            };
            let Some(a_role) = SpacingTokenRole::of_term(a_term) else {
                continue;
            };
            let a_after = matches!(a_term, CfgTerm::Lit(s) if check_after.contains(s.as_str()));
            let Some(next_row) = table.actions.get(s1) else {
                continue;
            };
            for (&b_tid, &next_act) in next_row {
                if matches!(
                    next_act,
                    crate::lang::grammar_lr::LrAction::NonAssocError
                        | crate::lang::grammar_lr::LrAction::Accept
                ) {
                    continue;
                }
                let Some(b_term) = table.cfg.terms.get(b_tid) else {
                    continue;
                };
                let Some(b_role) = SpacingTokenRole::of_term(b_term) else {
                    continue;
                };
                if a_after && let CfgTerm::Lit(a_lit) = a_term {
                    out.insert((format!("lit:{a_lit}"), format!("role:{}", b_role.name())));
                }
                if let CfgTerm::Lit(b_lit) = b_term
                    && check_before.contains(b_lit.as_str())
                {
                    out.insert((format!("role:{}", a_role.name()), format!("lit:{b_lit}")));
                }
            }
        }
    }
    out.into_iter().collect()
}

/// Computes exact observed adjacent terminal-class pairs `(prev, next)` from raw terminal-ID
/// pairs recorded during formatting (eliminates `tok:*` conflation).
#[must_use]
pub(crate) fn observed_terminal_pairs(
    rt: &CompiledGrammarRuntime,
    term_pairs: &BTreeSet<(u16, u16)>,
) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for &(a_tid, b_tid) in term_pairs {
        if let (Some(a), Some(b)) = (
            rt.table.term_class(usize::from(a_tid)),
            rt.table.term_class(usize::from(b_tid)),
        ) {
            out.insert((a, b));
        }
    }
    out
}

/// Computes observed 2D spacing boundary pairs `(prev_role -> lit:L)` and `(lit:L -> next_role)`
/// from exact terminal-ID pairs recorded during formatting.
#[must_use]
pub(crate) fn observed_spacing_boundaries(
    rt: &CompiledGrammarRuntime,
    term_pairs: &BTreeSet<(u16, u16)>,
    declared_keys: &[String],
) -> BTreeSet<(String, String)> {
    let (check_before, check_after) = collect_directional_spacing_lits(declared_keys);
    if check_before.is_empty() && check_after.is_empty() {
        return BTreeSet::new();
    }
    let mut out = BTreeSet::new();
    for &(a_tid, b_tid) in term_pairs {
        let Some(a_term) = rt.table.cfg.terms.get(usize::from(a_tid)) else {
            continue;
        };
        let Some(b_term) = rt.table.cfg.terms.get(usize::from(b_tid)) else {
            continue;
        };
        let Some(a_role) = SpacingTokenRole::of_term(a_term) else {
            continue;
        };
        let Some(b_role) = SpacingTokenRole::of_term(b_term) else {
            continue;
        };
        if let CfgTerm::Lit(a_lit) = a_term
            && check_after.contains(a_lit.as_str())
        {
            out.insert((format!("lit:{a_lit}"), format!("role:{}", b_role.name())));
        }
        if let CfgTerm::Lit(b_lit) = b_term
            && check_before.contains(b_lit.as_str())
        {
            out.insert((format!("role:{}", a_role.name()), format!("lit:{b_lit}")));
        }
    }
    out
}

/// Coverage & lint summary produced by formatting any user-defined [`CoreGrammar`] (`FMT-1`/`FMT-2`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GenericFmtCoverage {
    /// Production labels (`Enum::Variant` or `CfgProd::label`) formatted.
    pub prods_hit: BTreeSet<String>,
    /// Declared `format { ... }` directive keys exercised during formatting.
    pub directives_hit: BTreeSet<String>,
    /// Adjacent formatted token-text pairs `(prev, next)`.
    pub token_pairs_hit: BTreeSet<(String, String)>,
    /// Exact adjacent `CfgTerm` ID pairs `(prev_tid, next_tid)` (eliminates `tok:*` conflation).
    pub token_term_pairs_hit: BTreeSet<(u16, u16)>,
    /// 1D trivia & container shapes observed across formatted CSTs.
    pub trivia_shapes_hit: BTreeSet<FmtTriviaShape>,
    /// 2D `(FmtDirectiveKind, FmtTriviaShape)` interactions observed across formatted CSTs.
    pub directive_trivia_hits: BTreeSet<(FmtDirectiveKind, FmtTriviaShape)>,
    /// Formable multi-char punctuation / comment `merge_hazards` observed during formatting.
    pub merge_hazards_hit: BTreeSet<String>,
}

impl GenericFmtCoverage {
    /// Merges another [`GenericFmtCoverage`] into `self`.
    pub fn merge(&mut self, other: &Self) {
        self.prods_hit.extend(other.prods_hit.iter().cloned());
        self.directives_hit
            .extend(other.directives_hit.iter().cloned());
        self.token_pairs_hit
            .extend(other.token_pairs_hit.iter().cloned());
        self.token_term_pairs_hit
            .extend(other.token_term_pairs_hit.iter().copied());
        self.trivia_shapes_hit
            .extend(other.trivia_shapes_hit.iter().copied());
        self.directive_trivia_hits
            .extend(other.directive_trivia_hits.iter().copied());
        self.merge_hazards_hit
            .extend(other.merge_hazards_hit.iter().cloned());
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
    /// Disable the lexer-aware maximal-munch guard (`| |` glues to `||`).
    DropMaximalMunchGuard,
    /// Ignore `// kayo-fmt: off` inside multi-line steerable lists.
    DropFmtOffInSteerable,
    /// Collapse author blank lines between consecutive `group`-family items.
    DropGroupBlankLineSplit,
    /// Expand empty `{}` blocks onto two lines instead of collapsing them.
    DropEmptyBraceCollapse,
    /// Append synthesized trailing separators after trailing line comments instead of before.
    DropTrailingSepBeforeComment,
}

impl GenericFmtMutantKind {
    /// Exhaustive list of generic formatter mutants.
    pub const ALL: &'static [Self] = &[
        Self::DropSteerableTrailingSep,
        Self::DropBlockIndent,
        Self::CollapseMultilineSteerable,
        Self::DropTrailingComment,
        Self::BreakTightPair,
        Self::DropMaximalMunchGuard,
        Self::DropFmtOffInSteerable,
        Self::DropGroupBlankLineSplit,
        Self::DropEmptyBraceCollapse,
        Self::DropTrailingSepBeforeComment,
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
            Self::DropMaximalMunchGuard => "generic-fmt-mut::drop-maximal-munch-guard",
            Self::DropFmtOffInSteerable => "generic-fmt-mut::drop-fmt-off-in-steerable",
            Self::DropGroupBlankLineSplit => "generic-fmt-mut::drop-group-blank-line-split",
            Self::DropEmptyBraceCollapse => "generic-fmt-mut::drop-empty-brace-collapse",
            Self::DropTrailingSepBeforeComment => {
                "generic-fmt-mut::drop-trailing-sep-before-comment"
            }
        }
    }
}

/// Returns the subset of [`GenericFmtMutantKind`] faults applicable to `g` based strictly on its
/// compiled tokens, `format { ... }` directives, and grammar merge hazards (so non-C DSLs without
/// comments, braces, or `group` directives never get impossible mutants).
#[must_use]
pub fn grammar_applicable_fmt_mutants(g: &CoreGrammar) -> Vec<GenericFmtMutantKind> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let has_comments = !rt.comment_skips.is_empty();
    let has_steerable = policy
        .prod_info
        .iter()
        .any(|pf| (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0);
    let has_steerable_trail = policy
        .prod_info
        .iter()
        .any(|pf| (pf.flags & PF_STEERABLE) != 0 && (pf.flags & PF_STEERABLE_NO_TRAIL) == 0);
    let has_block = policy
        .prod_info
        .iter()
        .any(|pf| (pf.flags & PF_BLOCK) != 0);
    let has_indent = has_block
        || policy.prod_child_actions.iter().any(|row| {
            row.iter()
                .any(|(act, _)| *act == ChildBindingAction::Indent)
        });
    let has_group = policy.prod_info.iter().any(|pf| pf.group_mask != 0);
    let has_tight = policy.prod_info.iter().any(|pf| (pf.flags & PF_TIGHT) != 0)
        || policy.scopes.iter().any(|sc| {
            !sc.raw.tight_before.is_empty()
                || !sc.raw.tight_after.is_empty()
                || !sc.raw.tight_inside.is_empty()
        });
    let has_hazards = !grammar_formable_merge_hazards(g).is_empty();

    let mut out = Vec::new();
    if has_steerable_trail {
        out.push(GenericFmtMutantKind::DropSteerableTrailingSep);
    }
    if has_indent {
        out.push(GenericFmtMutantKind::DropBlockIndent);
    }
    if has_steerable {
        out.push(GenericFmtMutantKind::CollapseMultilineSteerable);
    }
    if has_comments {
        out.push(GenericFmtMutantKind::DropTrailingComment);
    }
    if has_tight {
        out.push(GenericFmtMutantKind::BreakTightPair);
    }
    if has_hazards {
        out.push(GenericFmtMutantKind::DropMaximalMunchGuard);
    }
    if has_comments && has_steerable {
        out.push(GenericFmtMutantKind::DropFmtOffInSteerable);
    }
    if has_group {
        out.push(GenericFmtMutantKind::DropGroupBlankLineSplit);
    }
    if has_block {
        out.push(GenericFmtMutantKind::DropEmptyBraceCollapse);
    }
    if has_comments && has_steerable_trail {
        out.push(GenericFmtMutantKind::DropTrailingSepBeforeComment);
    }
    out
}

/// Enumerates all user-declared production labels in `g` (used by `FMT-2` generic completeness).
#[must_use]
pub fn grammar_production_labels(g: &CoreGrammar) -> Vec<String> {
    let rt = g.runtime_cache.runtime(g);
    let mut labels = BTreeSet::new();
    for (idx, prod) in rt.table.cfg.prods.iter().enumerate() {
        if matches!(prod.action, CfgAction::UserRule { .. })
            && let Some(m) = rt.prod_meta.get(idx)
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

/// Enumerates exact `LALR(1)`-reachable adjacent terminal-class pairs `(prev, next)` directly from
/// `g`'s compiled automaton (covering `Term -> Term`, `Term -> FIRST(NT)`, `LAST(NT) -> Term`,
/// and `LAST(NT1) -> FIRST(NT2)` while respecting `precedence` and `non_assoc`).
#[must_use]
pub fn reachable_terminal_pairs(g: &CoreGrammar) -> Vec<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    rt.table.lr_reachable_terminal_pairs()
}

/// Enumerates all positive (Shift/Reduce, excluding `non_assoc`) resolved `LR(1)` conflict keys
/// in `g`'s compiled automaton.
#[must_use]
pub fn grammar_positive_resolved_conflicts(g: &CoreGrammar) -> Vec<String> {
    let rt = g.runtime_cache.runtime(g);
    rt.positive_resolved_conflict_keys()
}

/// Synthesizes shortest LALR(1) BFS token skeletons (`<prefix> · <lookahead>`) for a set of
/// uncovered positive resolved `LR(1)` conflict keys in `g`.
#[must_use]
pub fn grammar_lr_conflict_skeletons(
    g: &CoreGrammar,
    wanted_keys: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    let rt = g.runtime_cache.runtime(g);
    rt.synthesize_lr_conflict_skeletons(wanted_keys)
}

/// Enumerates all formable multi-character token merge hazards in `g`.
#[must_use]
pub fn grammar_formable_merge_hazards(g: &CoreGrammar) -> Vec<String> {
    let rt = g.runtime_cache.runtime(g);
    rt.formable_merge_hazards()
}

/// Enumerates all applicable [`FmtTriviaShape`] obligations for `g`, excluding comment-dependent
/// shapes when `g` declares no comment `#[skip]` tokens (e.g. `CoreDump` / JSON).
#[must_use]
fn shape_supported_by_lexer(
    sh: FmtTriviaShape,
    has_line_comments: bool,
    has_block_comments: bool,
) -> bool {
    match sh {
        FmtTriviaShape::OwnLineComment
        | FmtTriviaShape::TrailingLineComment
        | FmtTriviaShape::FmtOffOwnLine
        | FmtTriviaShape::FmtOffTrailing => has_line_comments,
        FmtTriviaShape::InlineBlockComment | FmtTriviaShape::NewlineBlockComment => {
            has_block_comments
        }
        FmtTriviaShape::EofComment => has_line_comments || has_block_comments,
        FmtTriviaShape::BlankLine
        | FmtTriviaShape::Empty
        | FmtTriviaShape::SingleElem
        | FmtTriviaShape::MultiLine => true,
    }
}

/// Enumerates all applicable 1D [`FmtTriviaShape`] obligations for `g`, excluding line/block
/// comment shapes when `g`'s lexer cannot lex them and container shapes when `g` declares no
/// container directives.
#[must_use]
pub fn grammar_applicable_trivia_shapes(g: &CoreGrammar) -> Vec<FmtTriviaShape> {
    let rt = g.runtime_cache.runtime(g);
    let has_line_comments = rt.comment_skips.iter().any(|c| !c.is_block);
    let has_block_comments = rt.comment_skips.iter().any(|c| c.is_block);
    let policy = cached_format_policy(g);
    let has_container = policy
        .prod_info
        .iter()
        .any(|pf| (pf.flags & (PF_BLOCK | PF_INLINE | PF_STEERABLE | PF_EBNF_SEP)) != 0);
    FmtTriviaShape::ALL
        .iter()
        .copied()
        .filter(|&sh| {
            if !shape_supported_by_lexer(sh, has_line_comments, has_block_comments) {
                return false;
            }
            if matches!(
                sh,
                FmtTriviaShape::Empty | FmtTriviaShape::SingleElem | FmtTriviaShape::MultiLine
            ) && !has_container
            {
                return false;
            }
            true
        })
        .collect()
}

/// Enumerates all applicable `(FmtDirectiveKind, FmtTriviaShape)` 2D obligations for `g`,
/// excluding line/block comment cells that `g`'s lexer cannot lex.
#[must_use]
pub fn grammar_directive_trivia_pairs(g: &CoreGrammar) -> Vec<(FmtDirectiveKind, FmtTriviaShape)> {
    let rt = g.runtime_cache.runtime(g);
    let has_line_comments = rt.comment_skips.iter().any(|c| !c.is_block);
    let has_block_comments = rt.comment_skips.iter().any(|c| c.is_block);
    let policy = cached_format_policy(g);
    applicable_directive_trivia_pairs(&policy.declared_keys)
        .into_iter()
        .filter(|&(_, sh)| shape_supported_by_lexer(sh, has_line_comments, has_block_comments))
        .collect()
}

/// Enumerates `LR(1)`-reachable 2D spacing boundaries for every spacing-directive literal in `g`.
#[must_use]
pub fn grammar_lr_spacing_boundaries(g: &CoreGrammar) -> Vec<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    reachable_lr_spacing_boundaries(&rt, &policy.declared_keys)
}

#[doc(hidden)]
#[must_use]
pub fn cached_format_policy_for(g: &CoreGrammar) -> Arc<CompiledFormatPolicy> {
    cached_format_policy(g)
}

/// Maps raw `(prev_tid, next_tid)` terminal-ID pairs observed while formatting `g` into exact
/// terminal-class pairs `(prev_class, next_class)`.
#[must_use]
pub fn grammar_observed_terminal_pairs(
    g: &CoreGrammar,
    term_pairs: &BTreeSet<(u16, u16)>,
) -> BTreeSet<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    observed_terminal_pairs(&rt, term_pairs)
}

/// Maps raw `(prev_tid, next_tid)` terminal-ID pairs observed while formatting `g` into 2D spacing
/// boundary pairs.
#[must_use]
pub fn grammar_observed_spacing_boundaries(
    g: &CoreGrammar,
    term_pairs: &BTreeSet<(u16, u16)>,
) -> BTreeSet<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    observed_spacing_boundaries(&rt, term_pairs, &policy.declared_keys)
}

/// Formats `src` under `g` while recording both detailed formatter coverage and any resolved
/// `LR(1)` precedence/associativity conflict cells exercised during parsing.
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_detailed_with_lr_hits(
    g: &CoreGrammar,
    src: &str,
    lr_hits: &mut BTreeSet<String>,
) -> Result<GenericFormatDetailed, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed =
        crate::lang::cst::parse_grammar_cst_with_runtime_and_lr_hits(&rt, src, false, Some(lr_hits));
    format_parsed_with_runtime(&rt, &policy, src, &parsed, None, true)
}

/// Topiary-inspired generic self-checking CST formatter for any user-defined [`CoreGrammar`]
/// (`FMT-1`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or if the self-check oracle disagrees.
pub fn format_grammar_source(g: &CoreGrammar, src: &str) -> Result<String, String> {
    format_grammar_internal(g, src, None, false).map(|d| d.formatted)
}

/// Fast production entry point returning formatted text + lints WITHOUT collecting coverage sets
/// (eliminates 2 `String` allocations per token boundary in `kayo fmt --spec`).
///
/// # Errors
/// Returns an error message if `src` fails to parse or fails any preservation/idempotence check.
pub fn format_grammar_source_with_lints(
    g: &CoreGrammar,
    src: &str,
) -> Result<GenericFormatDetailed, String> {
    format_grammar_internal(g, src, None, false)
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

/// Formats an already-parsed [`GrammarCstResult`] using precompiled runtime/policy tables
/// (used by both [`format_grammar_internal`] and the static `syntax.kayo` engine in `FMT-21`).
///
/// # Errors
/// Returns an error message if `before` failed to parse or any self-check invariant drifts.
pub(crate) fn format_parsed_with_runtime(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    before: &GrammarCstResult,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<GenericFormatDetailed, String> {
    if !before.is_ok() {
        let first = before
            .diagnostics
            .first()
            .map_or_else(|| "parse failed".to_owned(), |d| d.message.clone());
        return Err(first);
    }
    let (formatted, coverage, lints) =
        format_grammar_cst_once(before, policy, src, mutant, collect_coverage);
    if formatted == src && mutant.is_none() {
        return Ok(GenericFormatDetailed {
            formatted,
            unchanged: true,
            coverage,
            lints,
        });
    }
    let after = crate::lang::cst::parse_grammar_cst_with_runtime(rt, &formatted, false);
    if !after.is_ok() {
        let diag = after
            .diagnostics
            .first()
            .map_or_else(|| "unknown".to_owned(), |d| d.message.clone());
        return Err(format!(
            "generic formatter self-check failed: output did not re-parse ({diag}):\n{formatted}"
        ));
    }
    let tokens_identical =
        check_token_spelling_fidelity_arena(&before.arena, &after.arena, &policy.separators)
            .map_err(|detail| {
                format!("generic formatter self-check failed: token spelling drifted ({detail})")
            })?;
    if !tokens_identical {
        let before_ast = crate::lang::cst::parse_grammar_cst_with_runtime(rt, src, true);
        let after_ast = crate::lang::cst::parse_grammar_cst_with_runtime(rt, &formatted, true);
        if before_ast.ast != after_ast.ast
            && !asts_equivalent_modulo_trailing_sep(before_ast.ast.as_ref(), after_ast.ast.as_ref())
        {
            return Err("generic formatter self-check failed: AST drifted".to_owned());
        }
    }
    if let Err(detail) = check_comment_attachment_fidelity_arena(&before.arena, &after.arena) {
        return Err(format!(
            "generic formatter self-check failed: comments changed ({detail})"
        ));
    }
    let (second, _, after_lints) =
        format_grammar_cst_once(&after, policy, &formatted, mutant, false);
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

/// Resilient generic CST formatter for LSP / mid-edit buffers: formats valid subtrees cleanly
/// while preserving CPCT+ `Error` subtrees verbatim, falling back to `src` if comments or pass-2
/// idempotence drift.
#[must_use]
pub fn format_grammar_resilient(g: &CoreGrammar, src: &str) -> super::ResilientFormatResult {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    format_resilient_with_runtime(&rt, &policy, src)
}

pub(crate) fn format_resilient_with_runtime(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
) -> super::ResilientFormatResult {
    let parsed = crate::lang::cst::parse_grammar_cst_with_runtime(rt, src, false);
    format_resilient_from_parsed(rt, policy, src, &parsed)
}

pub(crate) fn format_resilient_from_parsed(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
) -> super::ResilientFormatResult {
    let had_errors = !parsed.is_ok();
    if !had_errors
        && let Ok(det) = format_parsed_with_runtime(rt, policy, src, parsed, None, false)
    {
        return super::ResilientFormatResult {
            formatted: det.formatted,
            had_errors: false,
            preserved_error_nodes: 0,
        };
    }
    let (candidate, _, _) = format_grammar_cst_once(parsed, policy, src, None, false);
    if candidate == src {
        return super::ResilientFormatResult {
            formatted: candidate,
            had_errors,
            preserved_error_nodes: parsed.diagnostics.len(),
        };
    }
    let reparsed = crate::lang::cst::parse_grammar_cst_with_runtime(rt, &candidate, false);
    if check_comment_attachment_fidelity_arena(&parsed.arena, &reparsed.arena).is_ok() {
        let (second, _, _) = format_grammar_cst_once(&reparsed, policy, &candidate, None, false);
        if second == candidate {
            return super::ResilientFormatResult {
                formatted: candidate,
                had_errors,
                preserved_error_nodes: parsed.diagnostics.len(),
            };
        }
    }
    super::ResilientFormatResult {
        formatted: src.to_owned(),
        had_errors,
        preserved_error_nodes: parsed.diagnostics.len(),
    }
}

/// Range-based generic CST formatter for LSP `textDocument/rangeFormatting`.
///
/// Uses strict half-open byte range overlap (`off < clamped_end && end > start_byte`), honors
/// enclosing `// kayo-fmt: off` regions, skips error subtrees, and verifies comment preservation +
/// re-parse before returning an edit.
///
/// # Errors
/// Returns an error message if range formatting fails verification.
pub fn format_grammar_range(
    g: &CoreGrammar,
    src: &str,
    start_byte: usize,
    end_byte: usize,
) -> Result<Option<(usize, usize, String)>, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let parsed = crate::lang::cst::parse_grammar_cst_with_runtime(&rt, src, false);
    Ok(format_range_from_parsed(
        &rt,
        &policy,
        src,
        &parsed,
        start_byte,
        end_byte,
    ))
}

pub(crate) fn format_range_from_parsed(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
    src: &str,
    parsed: &GrammarCstResult,
    start_byte: usize,
    end_byte: usize,
) -> Option<(usize, usize, String)> {
    if src.is_empty() || start_byte >= end_byte || start_byte >= src.len() {
        return None;
    }
    let clamped_end = end_byte.min(src.len());
    let off_ranges = collect_fmt_off_byte_ranges_arena(&parsed.arena);
    if off_ranges
        .iter()
        .any(|&(os, oe)| start_byte >= os && clamped_end <= oe)
    {
        return None;
    }

    let mut items: Vec<NodeId> = Vec::new();
    collect_top_level_items(parsed, parsed.arena.root, &mut items);
    let mut selected: Vec<(usize, usize, NodeId)> = Vec::new();
    for item in items {
        let (off, end) = parsed.arena.node_full_range(item);
        if off < clamped_end && end > start_byte {
            let (ts, te) = parsed.arena.node_trimmed_range(item);
            if off_ranges.iter().any(|&(os, oe)| ts < oe && te > os) {
                return None;
            }
            if parsed.arena.node(item).has_error() {
                return None;
            }
            selected.push((off, end, item));
        }
    }
    if selected.is_empty() {
        return None;
    }
    let snap_start = selected[0].0;
    let snap_end = selected[selected.len() - 1].1;
    let orig_slice = src.get(snap_start..snap_end).unwrap_or("");
    let mut out = String::new();
    for (idx, &(_, _, item)) in selected.iter().enumerate() {
        let mut f = GenericCstFormatter::new(parsed, policy, src, None, false, &off_ranges);
        if idx > 0 {
            let author_blank = parsed
                .arena
                .first_token(item)
                .is_some_and(|t| parsed.arena.token(t).has_leading_blank_line());
            let grouped = f.items_in_same_group_family(selected[idx - 1].2, item);
            if grouped && !author_blank {
                out.push('\n');
            } else {
                out.push_str("\n\n");
            }
        }
        f.fmt_node(item, DelimListMode::Steerable);
        let chunk = f.buf.out.trim_end_matches('\n');
        out.push_str(chunk);
    }
    if orig_slice.ends_with('\n') && !out.ends_with('\n') {
        out.push('\n');
    }
    if out == orig_slice {
        return None;
    }
    let mut candidate = String::with_capacity(src.len() + out.len());
    candidate.push_str(&src[..snap_start]);
    candidate.push_str(&out);
    candidate.push_str(&src[snap_end..]);
    let after = crate::lang::cst::parse_grammar_cst_with_runtime(rt, &candidate, false);
    if parsed.is_ok() && !after.is_ok() {
        return None;
    }
    if check_comment_attachment_fidelity_arena(&parsed.arena, &after.arena).is_err() {
        return None;
    }
    Some((snap_start, snap_end, out))
}

fn collect_top_level_items(cst: &GrammarCstResult, node: NodeId, out: &mut Vec<NodeId>) {
    for &el in cst.arena.node_children(node) {
        if let Some(child) = el.as_node() {
            let cn = cst.arena.node(child);
            let is_wrapper = cst.prod_info(cn.kind).is_some_and(|m| {
                m.is_recursive_list || (cn.child_len <= 2 && m.nonterm.contains("Program"))
            });
            if is_wrapper {
                collect_top_level_items(cst, child, out);
            } else if cn.full_len > 0 {
                out.push(child);
            }
        }
    }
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
/// generic [`SmashedLineLint`] single-line steerable list to fixed point (handling nested and
/// undelimited steerable lists!) and verifies AST equality + re-parse + idempotence.
///
/// # Errors
/// Returns an error message on parse failure or AST drift.
pub fn expand_grammar_smashed_lines(g: &CoreGrammar, src: &str) -> Result<(String, usize), String> {
    let initial = format_grammar_source_with_lints(g, src)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut current = initial.formatted.clone();
    let mut total_expanded = 0usize;
    for _pass in 0..8 {
        let det = format_grammar_source_with_lints(g, &current)?;
        if det.lints.is_empty() {
            break;
        }
        let mut edited = det.formatted.clone();
        let mut edits: Vec<(usize, usize, String)> = det
            .lints
            .iter()
            .filter_map(|l| l.fix.as_ref().map(|f| (f.start, f.end, f.replacement.clone())))
            .collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        let mut pass_count = 0usize;
        for (s, e, repl) in edits {
            if s <= e
                && e <= edited.len()
                && edited.is_char_boundary(s)
                && edited.is_char_boundary(e)
            {
                edited.replace_range(s..e, &repl);
                pass_count += 1;
            }
        }
        if pass_count == 0 {
            break;
        }
        let next = format_grammar_source_with_lints(g, &edited)?.formatted;
        if next == current {
            break;
        }
        total_expanded += pass_count;
        current = next;
    }
    let before_cst = parse_grammar_cst_resilient(g, &initial.formatted);
    let after_cst = parse_grammar_cst_resilient(g, &current);
    if before_cst.ast != after_cst.ast
        && !asts_equivalent_modulo_trailing_sep(before_cst.ast.as_ref(), after_cst.ast.as_ref())
    {
        return Err("generic expand-smashed drifted AST".to_owned());
    }
    Ok((current, total_expanded))
}

fn format_grammar_internal(
    g: &CoreGrammar,
    src: &str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> Result<GenericFormatDetailed, String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    let before = parse_grammar_cst_with_options(g, src, false);
    format_parsed_with_runtime(&rt, &policy, src, &before, mutant, collect_coverage)
}

// ---------------------------------------------------------------------------
// Precompiled integer-indexed formatting policy (`FMT-20`)
// ---------------------------------------------------------------------------

const TF_SPACE_BEFORE: u8 = 1 << 0;
const TF_SPACE_AFTER: u8 = 1 << 1;
const TF_TIGHT_BEFORE: u8 = 1 << 2;
const TF_TIGHT_AFTER: u8 = 1 << 3;
const TF_TIGHT_INSIDE_OPEN: u8 = 1 << 4;
const TF_SPACE_INSIDE_OPEN: u8 = 1 << 5;
const TF_DEFAULT_NO_SPACE_BEFORE: u8 = 1 << 6;
const TF_DEFAULT_NO_SPACE_AFTER: u8 = 1 << 7;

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
const PF_VERBATIM: u16 = 1 << 5;
#[doc(hidden)]
pub const PF_CHAIN: u16 = 1 << 6;
const PF_RECURSIVE_LIST: u16 = 1 << 7;
#[doc(hidden)]
pub const PF_STEERABLE: u16 = 1 << 8;
const PF_STEERABLE_NO_TRAIL: u16 = 1 << 9;
#[doc(hidden)]
pub const PF_EBNF_SEP: u16 = 1 << 10;

const NO_SCOPE: u16 = u16::MAX;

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

/// Dense integer-indexed scope compiled once per grammar (`term_flags[term_id]`: 1-byte `O(1)` lookup!).
#[derive(Debug, Default, Clone)]
struct CompiledSpaceScope {
    key: Option<String>,
    term_flags: Vec<u8>,
    tight_inside_brace: bool,
    space_inside_brace: bool,
    raw: SpaceScope,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ChildBindingAction {
    None,
    BlankLine,
    Line,
    Indent,
}

#[doc(hidden)]
#[derive(Debug, Clone, Default)]
pub struct ProdFormatInfo {
    pub flags: u16,
    scope_ids: [u16; 2],
    /// Bitmask of `group` equivalence families (bit `k` set iff member of family `k`; up to 64
    /// families, falling back to `group_families` if > 64).
    pub group_mask: u64,
    group_key: Option<String>,
    /// Index into `prod_steerable_seps` (or `u16::MAX` for default `","`).
    sep_str: Option<String>,
    /// Coverage directive keys cached when `collect_coverage == true`.
    tight_cov_key: Option<String>,
    block_cov_key: Option<String>,
    inline_cov_key: Option<String>,
    soft_line_cov_key: Option<String>,
    verbatim_cov_key: Option<String>,
}

#[doc(hidden)]
#[derive(Debug, Default, Clone)]
pub struct CompiledFormatPolicy {
    /// Compiled scopes: index `0` is ALWAYS the root scope; `1..` are named `in <target> { ... }` scopes.
    scopes: Vec<CompiledSpaceScope>,
    /// Precomputed per-production integer flags indexed by `prod_idx = kind.0 - GRAMMAR_NT_BASE`.
    prod_info: Vec<ProdFormatInfo>,
    /// Precomputed per-production child binding actions indexed by `[prod_idx][child_idx]`.
    prod_child_actions: Vec<Vec<(ChildBindingAction, Option<String>)>>,
    /// Per-scope steerable lookup (`scope_idx -> prod_idx -> Option<bool>` only for scopes that
    /// actually declare scoped `steerable`).
    scoped_steerable: Vec<Option<Vec<Option<bool>>>>,
    /// Per-terminal default no-space flags (`TF_DEFAULT_NO_SPACE_{BEFORE,AFTER}`).
    default_term_flags: Vec<u8>,
    /// Group targets & families (fallback when > 64 group families exist).
    group_targets: BTreeSet<String>,
    group_families: Vec<BTreeSet<String>>,
    /// Declared directive keys (for `FMT-2` hillclimb completeness).
    declared_keys: Vec<String>,
    /// Multi-character lexer merge hazards (`||`, `==`, `->`, ...).
    merge_hazards: BTreeSet<String>,
    /// All separator literals used by grammar list rules (for token-spelling fidelity oracle).
    separators: BTreeSet<String>,
}

fn cached_format_policy(g: &CoreGrammar) -> Arc<CompiledFormatPolicy> {
    g.runtime_cache
        .format_policy(g, CompiledFormatPolicy::from_grammar)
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
                let mut fam = BTreeSet::new();
                for t in ts {
                    let k = format_target_key(t);
                    self.declared_keys.push(format!("{prefix}group:{k}"));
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
        spec: Option<&crate::lang::core_ir::CoreFormatSpec>,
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

        for m in rt.prod_meta.iter() {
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
                .map(str::to_owned);
            if tight_cov_key.is_some()
                || raw.tight_targets.contains(&m.nonterm)
                || m.prec_arity == PrecArity::Unary
            {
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
            if matches!(m.ebnf_list, EbnfListKind::Sep(_)) {
                flags |= PF_EBNF_SEP;
            }

            let mut group_mask = 0u64;
            let group_key = m
                .ctor
                .as_deref()
                .filter(|c| raw.group_targets.contains(*c))
                .map(str::to_owned);
            if let Some(gk) = &group_key {
                for (fidx, fam) in raw.group_families.iter().enumerate() {
                    if fidx < 64 && fam.contains(gk) {
                        group_mask |= 1u64 << fidx;
                    }
                }
            }

            prod_info.push(ProdFormatInfo {
                flags,
                scope_ids,
                group_mask,
                group_key,
                sep_str: m.default_sep.clone(),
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

        // Precompute per-scope steerable flags indexed by `prod_idx`.
        let scoped_steerable: Vec<Option<Vec<Option<bool>>>> = scopes
            .iter()
            .map(|sc| {
                if sc.raw.steerable_targets.is_empty() {
                    return None;
                }
                let table = rt
                    .prod_meta
                    .iter()
                    .map(|m| {
                        sc.raw
                            .steerable_targets
                            .get(&m.nonterm)
                            .copied()
                            .or_else(|| {
                                m.ctor
                                    .as_deref()
                                    .and_then(|c| sc.raw.steerable_targets.get(c).copied())
                            })
                    })
                    .collect();
                Some(table)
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
    fn same_group_family(&self, a: &ProdFormatInfo, b: &ProdFormatInfo) -> bool {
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

pub(crate) fn format_grammar_cst_once<'a>(
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (String, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let off_ranges = collect_fmt_off_byte_ranges_arena(&cst.arena);
    let mut f = GenericCstFormatter::new(cst, policy, src, mutant, collect_coverage, &off_ranges);
    f.fmt_node(cst.arena.root, DelimListMode::Steerable);
    if !f.buf.out.is_empty() && !f.buf.out.ends_with('\n') {
        f.buf.out.push('\n');
    }
    if collect_coverage {
        collect_arena_2d_coverage(&cst.arena, policy, &mut f.coverage);
    }
    (f.buf.out, f.coverage, f.lints)
}

fn collect_arena_2d_coverage(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    cov: &mut GenericFmtCoverage,
) {
    let mut prev_tid = u16::MAX;
    for tok in &arena.tokens {
        if tok.kind == GRAMMAR_EOF_KIND || tok.text_len == 0 {
            continue;
        }
        if prev_tid != u16::MAX && tok.term_id != u16::MAX {
            cov.token_term_pairs_hit.insert((prev_tid, tok.term_id));
        }
        prev_tid = tok.term_id;
    }
    walk_arena_2d_coverage(arena, policy, arena.root, DirectiveMask::EMPTY, cov);
}

/// Single source of truth for classifying a token's leading and trailing [`FmtTriviaShape`]s
/// over a [`SyntaxArena`] (shared by both 2D coverage accounting and `[[fmt_pattern]]` matching!).
#[must_use]
pub fn token_trivia_shapes(
    arena: &SyntaxArena,
    tok: TokenId,
) -> (Vec<FmtTriviaShape>, Vec<FmtTriviaShape>) {
    let t = *arena.token(tok);
    let mut lead = Vec::new();
    let mut trail = Vec::new();

    if t.kind == GRAMMAR_EOF_KIND {
        if arena.token_leading(tok).iter().any(|tr| tr.is_comment()) {
            lead.push(FmtTriviaShape::EofComment);
        }
        if arena_token_leading_fmt_toggle(arena, tok) == Some(true) {
            lead.push(FmtTriviaShape::FmtOffOwnLine);
        }
        return (lead, trail);
    }

    if t.has_leading_blank_line() {
        lead.push(FmtTriviaShape::BlankLine);
    }
    if t.has_leading_comment() {
        if arena_token_leading_fmt_toggle(arena, tok) == Some(true) {
            lead.push(FmtTriviaShape::FmtOffOwnLine);
        }
        let leading_slice = arena.token_leading(tok);
        let has_leading_nl = leading_slice
            .iter()
            .any(|tr| tr.kind == TriviaKind::Newline);
        let mut saw_line = false;
        let mut saw_nl_block = false;
        let mut saw_inline_block = false;
        for tr in leading_slice {
            match tr.kind {
                TriviaKind::LineComment => saw_line = true,
                TriviaKind::BlockComment => {
                    // Under Roslyn ownership, leading trivia on any token after token 0 starts
                    // after the previous token's terminating newline. On token 0 (BOF), only
                    // classify as `NewlineBlockComment` if a newline exists in leading trivia or
                    // inside the block comment text; otherwise it is `InlineBlockComment`!
                    if tok.0 > 0 || has_leading_nl || arena.trivia_text(*tr).contains('\n') {
                        saw_nl_block = true;
                    } else {
                        saw_inline_block = true;
                    }
                }
                TriviaKind::Whitespace | TriviaKind::Newline => {}
            }
        }
        if saw_line {
            lead.push(FmtTriviaShape::OwnLineComment);
        }
        if saw_nl_block {
            lead.push(FmtTriviaShape::NewlineBlockComment);
        }
        if saw_inline_block {
            lead.push(FmtTriviaShape::InlineBlockComment);
        }
    }

    if t.has_trailing_comment() {
        if arena_token_trailing_fmt_toggle(arena, tok) == Some(true) {
            trail.push(FmtTriviaShape::FmtOffTrailing);
        }
        let mut saw_line = false;
        let mut saw_block = false;
        for tr in arena.token_trailing(tok) {
            match tr.kind {
                TriviaKind::LineComment => saw_line = true,
                TriviaKind::BlockComment => saw_block = true,
                TriviaKind::Whitespace | TriviaKind::Newline => {}
            }
        }
        if saw_line {
            trail.push(FmtTriviaShape::TrailingLineComment);
        }
        if saw_block {
            trail.push(FmtTriviaShape::InlineBlockComment);
        }
    }

    (lead, trail)
}

/// Single source of truth for computing the active [`DirectiveMask`] upon entering `node_kind`,
/// scoping outer non-block directives (`Chain`, `Tight`, `Steerable`, `Group`) at inner
/// `Block`/`Inline` boundaries so nested block trivia never bleeds into outer inline directives.
#[must_use]
pub fn scoped_node_directives(
    policy: &CompiledFormatPolicy,
    node_kind: SyntaxKind,
    parent: DirectiveMask,
) -> DirectiveMask {
    let Some((_, pf)) = policy.prod_info_for(node_kind) else {
        return parent;
    };
    let flags = pf.flags;
    let mut active = if (flags & (PF_BLOCK | PF_INLINE)) != 0 {
        parent.scope_at_block_boundary()
    } else {
        parent
    };
    if (flags & PF_BLOCK) != 0 {
        active = active.with(FmtDirectiveKind::Block);
    }
    if (flags & PF_INLINE) != 0 {
        active = active.with(FmtDirectiveKind::Inline);
    }
    if (flags & PF_LINE_NT) != 0 {
        active = active.with(FmtDirectiveKind::Line);
    }
    if (flags & PF_SOFT_LINE) != 0 {
        active = active.with(FmtDirectiveKind::SoftLine);
    }
    if (flags & PF_CHAIN) != 0 {
        active = active.with(FmtDirectiveKind::Chain);
    }
    if pf.group_mask != 0 {
        active = active.with(FmtDirectiveKind::Group);
    }
    if (flags & PF_TIGHT) != 0 {
        active = active.with(FmtDirectiveKind::Tight);
    }
    if (flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0 {
        active = active.with(FmtDirectiveKind::Steerable);
    }
    active
}

/// Single source of truth for child-level `line` / `blank_line` / `indent` binding directives
/// on `(node_kind, child_idx)` (shared by 2D coverage AND `[[fmt_pattern]]` matching!).
#[must_use]
pub fn child_binding_directive(
    policy: &CompiledFormatPolicy,
    node_kind: SyntaxKind,
    child_idx: usize,
) -> Option<FmtDirectiveKind> {
    let prod_idx = usize::from(node_kind.0.saturating_sub(GRAMMAR_NT_BASE));
    let child_acts = policy.prod_child_actions.get(prod_idx)?;
    child_acts.get(child_idx).and_then(|(act, _)| match act {
        ChildBindingAction::Line => Some(FmtDirectiveKind::Line),
        ChildBindingAction::BlankLine => Some(FmtDirectiveKind::BlankLine),
        ChildBindingAction::Indent => Some(FmtDirectiveKind::Block),
        ChildBindingAction::None => None,
    })
}

/// Inspects the immediate `{ ... }` brace body of `node` and returns:
/// - `Some(FmtTriviaShape::Empty)` if there are zero non-empty children (or an empty steerable list) between `{` and `}`,
/// - `Some(FmtTriviaShape::SingleElem)` if there is exactly one element between `{` and `}` (handling nested steerable/EBNF lists accurately so `{ x: 1, y: 2 }` is NOT misclassified as single-element),
/// - `None` otherwise.
fn brace_container_cardinality(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
) -> Option<FmtTriviaShape> {
    let children = arena.node_children(node);
    let mut saw_open = false;
    let mut inner_count = 0usize;
    let mut only_node: Option<NodeId> = None;
    for &ch in children {
        if let Some(tid) = ch.as_token() {
            let txt = arena.token_text(tid);
            if txt == "{" {
                saw_open = true;
            } else if txt == "}" && saw_open {
                return match inner_count {
                    0 => Some(FmtTriviaShape::Empty),
                    1 => {
                        if let Some(cid) = only_node
                            && let Some((_, cpf)) = policy.prod_info_for(arena.node(cid).kind)
                            && (cpf.flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0
                        {
                            let sep = cpf.sep_str.as_deref().unwrap_or(",");
                            let mut items = Vec::new();
                            let mut seps = Vec::new();
                            collect_separated_items_fast(
                                arena,
                                policy,
                                cid,
                                sep,
                                &mut items,
                                &mut seps,
                            );
                            match items.len() {
                                0 => Some(FmtTriviaShape::Empty),
                                1 => Some(FmtTriviaShape::SingleElem),
                                _ => None,
                            }
                        } else {
                            Some(FmtTriviaShape::SingleElem)
                        }
                    }
                    _ => None,
                };
            } else if saw_open {
                inner_count += 1;
                only_node = None;
            }
        } else if saw_open
            && let Some(cid) = ch.as_node()
            && arena.first_token(cid).is_some()
        {
            inner_count += 1;
            only_node = if inner_count == 1 { Some(cid) } else { None };
        }
    }
    None
}

fn walk_arena_2d_coverage(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    parent_dirs: DirectiveMask,
    cov: &mut GenericFmtCoverage,
) {
    let n = *arena.node(node);
    let active_dirs = scoped_node_directives(policy, n.kind, parent_dirs);

    if let Some((_, pf)) = policy.prod_info_for(n.kind) {
        let flags = pf.flags;
        if (flags & PF_BLOCK) != 0 {
            if n.has_any_newline() {
                cov.trivia_shapes_hit.insert(FmtTriviaShape::MultiLine);
                cov.directive_trivia_hits
                    .insert((FmtDirectiveKind::Block, FmtTriviaShape::MultiLine));
            }
            if brace_container_cardinality(arena, policy, node) == Some(FmtTriviaShape::Empty) {
                cov.trivia_shapes_hit.insert(FmtTriviaShape::Empty);
                cov.directive_trivia_hits
                    .insert((FmtDirectiveKind::Block, FmtTriviaShape::Empty));
            }
        }
        if (flags & PF_INLINE) != 0
            && let Some(sh) = brace_container_cardinality(arena, policy, node)
        {
            cov.trivia_shapes_hit.insert(sh);
            cov.directive_trivia_hits
                .insert((FmtDirectiveKind::Inline, sh));
        }
        if (flags & PF_CHAIN) != 0 && n.has_any_newline() {
            cov.trivia_shapes_hit.insert(FmtTriviaShape::MultiLine);
            cov.directive_trivia_hits
                .insert((FmtDirectiveKind::Chain, FmtTriviaShape::MultiLine));
        }
        if (flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0 {
            let sep = pf.sep_str.as_deref().unwrap_or(",");
            let mut items = Vec::new();
            let mut seps = Vec::new();
            collect_separated_items_fast(arena, policy, node, sep, &mut items, &mut seps);
            let shape = match items.len() {
                0 => Some(FmtTriviaShape::Empty),
                1 => Some(FmtTriviaShape::SingleElem),
                _ => None,
            };
            // Credit ONLY the owning `Steerable` directive (NEVER ancestor `Block`/`Line`!).
            if let Some(sh) = shape {
                cov.trivia_shapes_hit.insert(sh);
                cov.directive_trivia_hits
                    .insert((FmtDirectiveKind::Steerable, sh));
            }
            if n.has_any_newline() && !items.is_empty() {
                cov.trivia_shapes_hit.insert(FmtTriviaShape::MultiLine);
                cov.directive_trivia_hits
                    .insert((FmtDirectiveKind::Steerable, FmtTriviaShape::MultiLine));
            }
        }
    }

    let children = arena.node_children(node);
    for (ci, &ch) in children.iter().enumerate() {
        let child_dirs = child_binding_directive(policy, n.kind, ci)
            .map_or(active_dirs, |ed| active_dirs.with(ed));
        if let Some(cid) = ch.as_node() {
            walk_arena_2d_coverage(arena, policy, cid, child_dirs, cov);
        } else if let Some(tid) = ch.as_token() {
            record_token_2d_coverage(arena, policy, tid, child_dirs, cov);
        }
    }
}

fn record_token_2d_coverage(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    tok: TokenId,
    active_dirs: DirectiveMask,
    cov: &mut GenericFmtCoverage,
) {
    let t = *arena.token(tok);
    let text = arena.token_text(tok);
    if !text.is_empty()
        && policy.merge_hazards.contains(text)
        && !text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        cov.merge_hazards_hit.insert(text.to_owned());
    }

    // Fast path: skip tokens with no comments, no newlines, and not Eof.
    if !t.has_comments() && !t.has_any_newline() && t.kind != GRAMMAR_EOF_KIND {
        return;
    }

    let (lead_shapes, trail_shapes) = token_trivia_shapes(arena, tok);
    for shape in lead_shapes.into_iter().chain(trail_shapes) {
        cov.trivia_shapes_hit.insert(shape);
        for d in active_dirs.iter() {
            cov.directive_trivia_hits.insert((d, shape));
        }
    }

    for tr in arena
        .token_leading(tok)
        .iter()
        .chain(arena.token_trailing(tok))
    {
        if tr.is_comment() {
            let tr_text = arena.trivia_text(*tr);
            if tr_text.starts_with("//") && policy.merge_hazards.contains("//") {
                cov.merge_hazards_hit.insert("//".to_owned());
            } else if tr_text.starts_with("/*") && policy.merge_hazards.contains("/*") {
                cov.merge_hazards_hit.insert("/*".to_owned());
            }
        }
    }
}

struct GenericCstFormatter<'a> {
    cst: &'a GrammarCstResult,
    arena: &'a SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    off_ranges: &'a [(usize, usize)],
    buf: FmtBuffer,
    prev_text: Option<&'a str>,
    prev_tid: u16,
    prev_had_trailing_trivia: bool,
    prev_space_after: Option<SpaceOverride>,
    fmt_toggle: GenericFmtToggle,
    current_node_scopes: [u16; 2],
    current_node_tight: TightMode,
    in_inline_single_line: bool,
    active_tight_inside: Vec<&'a str>,
    active_space_inside: Vec<&'a str>,
    just_opened_inside: Option<OpenedInside>,
    coverage: GenericFmtCoverage,
    lints: Vec<SmashedLineLint>,
}

impl<'a> GenericCstFormatter<'a> {
    fn new(
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        src: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        off_ranges: &'a [(usize, usize)],
    ) -> Self {
        Self {
            cst,
            arena: &cst.arena,
            policy,
            src,
            mutant,
            collect_coverage,
            off_ranges,
            buf: FmtBuffer::new(src.len() + 64, 4),
            prev_text: None,
            prev_tid: u16::MAX,
            prev_had_trailing_trivia: false,
            prev_space_after: None,
            fmt_toggle: GenericFmtToggle::Active,
            current_node_scopes: [NO_SCOPE, NO_SCOPE],
            current_node_tight: TightMode::Normal,
            in_inline_single_line: false,
            active_tight_inside: Vec::new(),
            active_space_inside: Vec::new(),
            just_opened_inside: None,
            coverage: GenericFmtCoverage::default(),
            lints: Vec::new(),
        }
    }

    fn items_in_same_group_family(&self, a: NodeId, b: NodeId) -> bool {
        let Some(pa) = self.item_group_info(a) else {
            return false;
        };
        let Some(pb) = self.item_group_info(b) else {
            return false;
        };
        self.policy.same_group_family(pa, pb)
    }

    #[inline]
    fn effective_indent(&self) -> usize {
        if self.mutant == Some(GenericFmtMutantKind::DropBlockIndent) {
            0
        } else {
            self.buf.indent
        }
    }

    #[inline]
    fn ensure_newline(&mut self) {
        self.buf.ensure_newline();
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.prev_space_after = None;
    }

    #[inline]
    fn ensure_blank_line(&mut self) {
        self.buf.ensure_blank_line();
        self.prev_text = None;
        self.prev_tid = u16::MAX;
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

    fn record_list_wrapper_prods(&mut self, el: ArenaChild) {
        let Some(nid) = el.as_node() else {
            return;
        };
        let kind = self.arena.node(nid).kind;
        if let Some((prod_idx, pf)) = self.policy.prod_info_for(kind)
            && (pf.flags & (PF_RECURSIVE_LIST | PF_EBNF_SEP)) != 0
        {
            if let Some(m) = self.cst.prod_meta.get(prod_idx) {
                self.coverage.prods_hit.insert(m.label.clone());
            }
            let n = *self.arena.node(nid);
            let s = n.child_start as usize;
            let e = s + n.child_len as usize;
            for i in s..e {
                let ch = self.arena.children[i];
                self.record_list_wrapper_prods(ch);
            }
        }
    }

    #[inline]
    fn scope_has_tight_inside_brace(&self) -> bool {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE && self.policy.scopes[usize::from(sid)].tight_inside_brace {
                return true;
            }
        }
        self.policy
            .scopes
            .first()
            .is_some_and(|s| s.tight_inside_brace)
    }

    #[inline]
    fn scope_has_space_inside_brace(&self) -> bool {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE && self.policy.scopes[usize::from(sid)].space_inside_brace {
                return true;
            }
        }
        self.policy
            .scopes
            .first()
            .is_some_and(|s| s.space_inside_brace)
    }

    fn match_tight_inside_opener(&self, tid: u16, text: &str) -> Option<(Option<&'a str>, &'a str)> {
        let tid_idx = usize::from(tid);
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE {
                let sc = &self.policy.scopes[usize::from(sid)];
                let may_match = sc
                    .term_flags
                    .get(tid_idx)
                    .is_none_or(|&f| (f & TF_TIGHT_INSIDE_OPEN) != 0);
                if may_match {
                    for (open, close) in &sc.raw.tight_inside {
                        if open == text {
                            return Some((sc.key.as_deref(), close.as_str()));
                        }
                    }
                }
            }
        }
        let root = &self.policy.scopes[0];
        let may_match = root
            .term_flags
            .get(tid_idx)
            .is_none_or(|&f| (f & TF_TIGHT_INSIDE_OPEN) != 0);
        if may_match {
            for (open, close) in &root.raw.tight_inside {
                if open == text {
                    return Some((None, close.as_str()));
                }
            }
        }
        None
    }

    fn match_space_inside_opener(&self, tid: u16, text: &str) -> Option<(Option<&'a str>, &'a str)> {
        let tid_idx = usize::from(tid);
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE {
                let sc = &self.policy.scopes[usize::from(sid)];
                let may_match = sc
                    .term_flags
                    .get(tid_idx)
                    .is_none_or(|&f| (f & TF_SPACE_INSIDE_OPEN) != 0);
                if may_match {
                    for (open, close) in &sc.raw.space_inside {
                        if open == text {
                            return Some((sc.key.as_deref(), close.as_str()));
                        }
                    }
                }
            }
        }
        let root = &self.policy.scopes[0];
        let may_match = root
            .term_flags
            .get(tid_idx)
            .is_none_or(|&f| (f & TF_SPACE_INSIDE_OPEN) != 0);
        if may_match {
            for (open, close) in &root.raw.space_inside {
                if open == text {
                    return Some((None, close.as_str()));
                }
            }
        }
        None
    }

    #[inline]
    fn check_compiled_scope_space(
        &mut self,
        sid: usize,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
    ) -> Option<bool> {
        let sc = &self.policy.scopes[sid];
        if let (Some(&pf), Some(&nf)) = (
            sc.term_flags.get(usize::from(prev_tid)),
            sc.term_flags.get(usize::from(next_tid)),
        ) {
            if (nf & TF_SPACE_BEFORE) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "space_before", next);
                }
                return Some(true);
            }
            if (pf & TF_SPACE_AFTER) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "space_after", prev);
                }
                return Some(true);
            }
            if (nf & TF_TIGHT_BEFORE) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_before", next);
                    self.record_directive(sk, "tight_around", next);
                }
                return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
            }
            if (pf & TF_TIGHT_AFTER) != 0 {
                if self.collect_coverage {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_after", prev);
                    self.record_directive(sk, "tight_around", prev);
                }
                return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
            }
            return None;
        }
        // Fallback for synthetic tokens without a `term_id`.
        let sk = sc.key.as_deref();
        if sc.raw.space_before.contains(next) {
            self.record_directive(sk, "space_before", next);
            return Some(true);
        }
        if sc.raw.space_after.contains(prev) {
            self.record_directive(sk, "space_after", prev);
            return Some(true);
        }
        if sc.raw.tight_before.contains(next) {
            self.record_directive(sk, "tight_before", next);
            self.record_directive(sk, "tight_around", next);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        if sc.raw.tight_after.contains(prev) {
            self.record_directive(sk, "tight_after", prev);
            self.record_directive(sk, "tight_around", prev);
            return Some(self.mutant == Some(GenericFmtMutantKind::BreakTightPair));
        }
        None
    }

    #[inline]
    fn decide_space(
        &mut self,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
        adjacent_raw: bool,
        at_first_child: bool,
    ) -> bool {
        let raw_decision =
            self.decide_space_raw(prev_tid, next_tid, prev, next, adjacent_raw, at_first_child);
        if raw_decision {
            return true;
        }
        if self.mutant == Some(GenericFmtMutantKind::DropMaximalMunchGuard) {
            return false;
        }
        tokens_would_merge(prev, next, adjacent_raw, &self.policy.merge_hazards)
    }

    #[inline]
    fn decide_space_raw(
        &mut self,
        prev_tid: u16,
        next_tid: u16,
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
        let scopes = self.current_node_scopes;
        for sid in scopes {
            if sid != NO_SCOPE
                && let Some(decision) = self.check_compiled_scope_space(
                    usize::from(sid),
                    prev_tid,
                    next_tid,
                    prev,
                    next,
                )
            {
                return decision;
            }
        }
        if let Some(decision) =
            self.check_compiled_scope_space(0, prev_tid, next_tid, prev, next)
        {
            return decision;
        }
        if let (Some(&pf), Some(&nf)) = (
            self.policy.default_term_flags.get(usize::from(prev_tid)),
            self.policy.default_term_flags.get(usize::from(next_tid)),
        ) {
            if (nf & TF_DEFAULT_NO_SPACE_BEFORE) != 0 || (pf & TF_DEFAULT_NO_SPACE_AFTER) != 0 {
                return false;
            }
            return true;
        }
        !(matches!(next, "," | ";" | ")" | "]") || matches!(prev, "(" | "["))
    }

    #[inline]
    fn compute_space_after_override(
        &mut self,
        tid: u16,
        text: &str,
        has_more_siblings: bool,
    ) -> Option<SpaceOverride> {
        let scopes = self.current_node_scopes;
        for sid in scopes {
            if sid == NO_SCOPE {
                continue;
            }
            let sc = &self.policy.scopes[usize::from(sid)];
            if let Some(&tf) = sc.term_flags.get(usize::from(tid)) {
                if (tf & TF_SPACE_AFTER) != 0 {
                    if self.collect_coverage {
                        self.record_directive(sc.key.as_deref(), "space_after", text);
                    }
                    return Some(SpaceOverride::Space);
                }
                if (tf & TF_TIGHT_AFTER) != 0 {
                    if self.collect_coverage {
                        let sk = sc.key.as_deref();
                        self.record_directive(sk, "tight_after", text);
                        self.record_directive(sk, "tight_around", text);
                    }
                    return Some(SpaceOverride::Tight);
                }
            } else {
                if sc.raw.space_after.contains(text) {
                    self.record_directive(sc.key.as_deref(), "space_after", text);
                    return Some(SpaceOverride::Space);
                }
                if sc.raw.tight_after.contains(text) {
                    let sk = sc.key.as_deref();
                    self.record_directive(sk, "tight_after", text);
                    self.record_directive(sk, "tight_around", text);
                    return Some(SpaceOverride::Tight);
                }
            }
        }
        if has_more_siblings && self.current_node_tight == TightMode::ShallowTight {
            return Some(SpaceOverride::Tight);
        }
        None
    }

    #[inline]
    fn lookup_steerable_prod(
        &self,
        prod_idx: usize,
        pf: &ProdFormatInfo,
    ) -> Option<(Option<&'a str>, bool)> {
        for sid in self.current_node_scopes {
            if sid != NO_SCOPE
                && let Some(Some(table)) = self.policy.scoped_steerable.get(usize::from(sid))
                && let Some(Some(no_trail)) = table.get(prod_idx)
            {
                let sk = self.policy.scopes[usize::from(sid)].key.as_deref();
                return Some((sk, *no_trail));
            }
        }
        if (pf.flags & PF_STEERABLE) != 0 {
            Some((None, (pf.flags & PF_STEERABLE_NO_TRAIL) != 0))
        } else {
            None
        }
    }

    fn try_emit_fmt_off_child(&mut self, el: ArenaChild) -> bool {
        let has_comments = if let Some(tid) = el.as_token() {
            self.arena.token(tid).has_comments()
        } else if let Some(nid) = el.as_node() {
            self.arena.node(nid).has_comments()
        } else {
            false
        };
        if self.fmt_toggle == GenericFmtToggle::Active && !has_comments {
            return false;
        }
        let first_tok = if let Some(tid) = el.as_token() {
            Some(tid)
        } else if let Some(nid) = el.as_node() {
            self.arena.first_token(nid)
        } else {
            None
        };
        let leading_toggle =
            first_tok.and_then(|t| arena_token_leading_fmt_toggle(self.arena, t));
        if leading_toggle == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        if self.fmt_toggle == GenericFmtToggle::Active && leading_toggle != Some(true) {
            return false;
        }
        let raw = if let Some(tid) = el.as_token() {
            self.arena.token_full_text(tid)
        } else if let Some(nid) = el.as_node() {
            self.arena.node_full_text(nid)
        } else {
            ""
        };
        let slice = if self.buf.out.ends_with('\n') {
            raw.strip_prefix("\r\n")
                .or_else(|| raw.strip_prefix('\n'))
                .unwrap_or(raw)
        } else {
            raw
        };
        self.buf.push_verbatim(slice);
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.fmt_toggle = if update_fmt_off_from_arena_child(self.arena, el, true) {
            GenericFmtToggle::VerbatimOff
        } else {
            GenericFmtToggle::Active
        };
        true
    }

    fn fmt_node(&mut self, node: NodeId, list_mode: DelimListMode) {
        let n = *self.arena.node(node);
        // E13: Preserve resilient CPCT+ error subtrees verbatim.
        if n.kind == GRAMMAR_ERROR_KIND {
            self.buf.push_verbatim(self.arena.node_full_text(node));
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            return;
        }

        let pinfo = self.policy.prod_info_for(n.kind);
        if let Some((prod_idx, pf)) = pinfo {
            if self.collect_coverage
                && let Some(m) = self.cst.prod_meta.get(prod_idx)
            {
                self.coverage.prods_hit.insert(m.label.clone());
            }
            if self.try_fmt_verbatim_or_steerable(node, prod_idx, pf, list_mode) {
                return;
            }
            if (pf.flags & PF_CHAIN) != 0 && self.try_fmt_chain(node, prod_idx) {
                return;
            }
        }

        let saved_scopes = self.current_node_scopes;
        let saved_tight = self.current_node_tight;
        let saved_inline_single = self.in_inline_single_line;
        let (is_block_node, is_inline_node, is_line_nt) = self.enter_node_policy(pinfo);

        let brace_info = analyze_brace_layout(self.arena, node, is_block_node, is_inline_node, self);
        if is_inline_node && !brace_info.format_as_block {
            self.in_inline_single_line = true;
        } else if brace_info.format_as_block {
            self.in_inline_single_line = false;
        }

        if !brace_info.format_as_block && self.try_fmt_delimited_steerable_container(node) {
            self.current_node_scopes = saved_scopes;
            self.current_node_tight = saved_tight;
            self.in_inline_single_line = saved_inline_single;
            return;
        }

        self.fmt_node_children(node, n.kind, pinfo, &brace_info, is_line_nt);

        if let Some((_, pf)) = pinfo
            && (pf.flags & PF_SOFT_LINE) != 0
        {
            if self.collect_coverage
                && let Some(key) = pf.soft_line_cov_key.as_deref()
            {
                self.record_directive(None, "soft_line", key);
            }
            if self
                .arena
                .last_token(node)
                .is_some_and(|t| self.arena.token(t).has_trailing_newline())
            {
                self.ensure_newline();
            }
        }

        self.current_node_scopes = saved_scopes;
        self.current_node_tight = saved_tight;
        self.in_inline_single_line = saved_inline_single;
    }

    /// Formats `chain <Ctor, ...>` author-steered flat-indented infix chains (`|>`, `&&`, `||`, `==>`).
    fn try_fmt_chain(&mut self, node: NodeId, prod_idx: usize) -> bool {
        let children = self.arena.node_children(node);
        if children.len() != 3 {
            return false;
        }
        // Fast reject: if the whole subtree has zero newlines, there can be no chain line break!
        if !self.arena.node(node).has_any_newline() {
            return false;
        }
        let mut head: Option<ArenaChild> = None;
        let mut links: Vec<(TokenId, ArenaChild)> = Vec::new();
        self.flatten_chain(node, &mut head, &mut links);
        let Some(head_el) = head else {
            return false;
        };
        if links.is_empty() {
            return false;
        }

        let mut any_break = false;
        let mut step_breaks: Vec<(bool, bool)> = Vec::with_capacity(links.len());
        let mut prev_el = head_el;
        for &(op_tok, rhs_el) in &links {
            let op_t = self.arena.token(op_tok);
            let op_lead_nl = op_t.has_any_newline()
                && self
                    .arena
                    .token_leading(op_tok)
                    .iter()
                    .any(|tr| tr.is_newline());
            let prev_trail_nl = arena_child_last_token(self.arena, prev_el)
                .is_some_and(|t| self.arena.token(t).has_trailing_newline());
            let break_before = op_lead_nl || prev_trail_nl;

            let rhs_lead_nl = arena_child_first_token(self.arena, rhs_el).is_some_and(|t| {
                self.arena.token(t).has_any_newline()
                    && self.arena.token_leading(t).iter().any(|tr| tr.is_newline())
            });
            let break_after = op_t.has_trailing_newline() || rhs_lead_nl;
            if break_before || break_after {
                any_break = true;
            }
            step_breaks.push((break_before, break_after));
            prev_el = rhs_el;
        }
        if !any_break {
            return false;
        }

        if self.collect_coverage
            && let Some(ctor) = self
                .cst
                .prod_meta
                .get(prod_idx)
                .and_then(|m| m.ctor.as_deref())
        {
            self.record_directive(None, "chain", ctor);
        }
        if let Some(nid) = head_el.as_node() {
            self.fmt_node(nid, DelimListMode::Steerable);
        } else if let Some(tid) = head_el.as_token() {
            self.emit_token(tid);
        }
        for ((op_tok, rhs_el), (break_before, break_after)) in links.into_iter().zip(step_breaks) {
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
            if let Some(nid) = rhs_el.as_node() {
                self.fmt_node(nid, DelimListMode::Steerable);
            } else if let Some(tid) = rhs_el.as_token() {
                self.emit_token(tid);
            }
        }
        true
    }

    fn flatten_chain(
        &self,
        node: NodeId,
        head: &mut Option<ArenaChild>,
        links: &mut Vec<(TokenId, ArenaChild)>,
    ) {
        let children = self.arena.node_children(node);
        if children.len() == 3
            && let Some(op_tok) = children[1].as_token()
            && self
                .policy
                .prod_info_for(self.arena.node(node).kind)
                .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
        {
            let lhs = children[0];
            let rhs = children[2];
            if let Some(lhs_node) = lhs.as_node()
                && self.arena.node(lhs_node).child_len == 3
                && self
                    .policy
                    .prod_info_for(self.arena.node(lhs_node).kind)
                    .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
            {
                self.flatten_chain(lhs_node, head, links);
            } else {
                *head = Some(lhs);
            }
            if let Some(rhs_node) = rhs.as_node()
                && self.arena.node(rhs_node).child_len == 3
                && self
                    .policy
                    .prod_info_for(self.arena.node(rhs_node).kind)
                    .is_some_and(|(_, pf)| (pf.flags & PF_CHAIN) != 0)
            {
                let mut rhs_head = None;
                let mut rhs_links = Vec::new();
                self.flatten_chain(rhs_node, &mut rhs_head, &mut rhs_links);
                if let Some(rh_el) = rhs_head {
                    links.push((op_tok, rh_el));
                    links.extend(rhs_links);
                    return;
                }
            }
            links.push((op_tok, rhs));
        }
    }

    #[inline]
    fn try_fmt_verbatim_or_steerable(
        &mut self,
        node: NodeId,
        prod_idx: usize,
        pf: &'a ProdFormatInfo,
        list_mode: DelimListMode,
    ) -> bool {
        if (pf.flags & PF_VERBATIM) != 0 {
            if self.collect_coverage
                && let Some(key) = pf.verbatim_cov_key.as_deref()
            {
                self.record_directive(None, "verbatim", key);
            }
            self.emit_verbatim_node(node);
            return true;
        }
        if let Some((sk, no_trailing_sep)) = self.lookup_steerable_prod(prod_idx, pf) {
            if self.collect_coverage
                && let Some(m) = self.cst.prod_meta.get(prod_idx)
            {
                self.record_directive(sk, "steerable", &m.nonterm);
            }
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            if self.try_fmt_steerable_list(node, sep, no_trailing_sep, list_mode) {
                return true;
            }
        } else if (pf.flags & PF_EBNF_SEP) != 0 {
            let sep: &'a str = pf.sep_str.as_deref().unwrap_or(",");
            if self.try_fmt_steerable_list(node, sep, true, list_mode) {
                return true;
            }
        }
        false
    }

    #[inline]
    fn enter_node_policy(&mut self, pinfo: Option<(usize, &'a ProdFormatInfo)>) -> (bool, bool, bool) {
        let Some((prod_idx, pf)) = pinfo else {
            self.current_node_scopes = [NO_SCOPE, NO_SCOPE];
            self.current_node_tight = TightMode::Normal;
            return (false, false, false);
        };
        let flags = pf.flags;
        let is_tight = (flags & PF_TIGHT) != 0;
        let is_block = (flags & PF_BLOCK) != 0;
        let is_inline = (flags & PF_INLINE) != 0;
        let is_line_nt = (flags & PF_LINE_NT) != 0;

        if self.collect_coverage {
            if let Some(k) = pf.tight_cov_key.as_deref() {
                self.record_directive(None, "tight", k);
            }
            if let Some(k) = pf.block_cov_key.as_deref() {
                self.record_directive(None, "block", k);
            }
            if let Some(k) = pf.inline_cov_key.as_deref() {
                self.record_directive(None, "inline", k);
            }
            if is_line_nt && let Some(m) = self.cst.prod_meta.get(prod_idx) {
                self.record_directive(None, "line", &m.nonterm);
            }
        }

        self.current_node_scopes = pf.scope_ids;
        self.current_node_tight = if is_tight {
            TightMode::ShallowTight
        } else {
            TightMode::Normal
        };
        (is_block, is_inline, is_line_nt)
    }

    #[inline]
    fn is_list_child(&self, el: ArenaChild) -> bool {
        el.as_node().is_some_and(|cid| {
            self.policy
                .prod_info_for(self.arena.node(cid).kind)
                .is_some_and(|(pi, pf)| {
                    (pf.flags & (PF_STEERABLE | PF_EBNF_SEP | PF_LINE_NT | PF_RECURSIVE_LIST)) != 0
                        || self.lookup_steerable_prod(pi, pf).is_some()
                })
        })
    }

    fn fmt_node_children(
        &mut self,
        node: NodeId,
        node_kind: SyntaxKind,
        pinfo: Option<(usize, &'a ProdFormatInfo)>,
        brace_info: &BraceLayout,
        is_line_nt: bool,
    ) {
        let n = *self.arena.node(node);
        let child_start = n.child_start as usize;
        let child_len = n.child_len as usize;
        let mut prev_was_nonempty_blank_list = false;
        let mut inside_block_braces = false;
        let mut idx = 0usize;

        while idx < child_len {
            let el = self.arena.children[child_start + idx];
            if (inside_block_braces || is_line_nt)
                && brace_info.block_close(idx).is_none()
                && !self.is_list_child(el)
                && self.try_emit_fmt_off_child(el)
            {
                idx += 1;
                continue;
            }

            // E5b: Handle `(...)` / `[...]` steerable parameter/arg lists inside productions that
            // ALSO own a `{ ... }` block (e.g. `KFnDecl::Fn`, `KTopItem::Query`).
            if let Some(tid) = el.as_token()
                && matches!(self.arena.token_text(tid), "(" | "[")
                && let Some(close_idx) = self.try_fmt_inline_delim_span(node, idx)
            {
                idx = close_idx + 1;
                continue;
            }

            if self.try_fmt_child_binding(node_kind, idx, el, &mut prev_was_nonempty_blank_list) {
                idx += 1;
                continue;
            }

            let child_list_mode = if inside_block_braces {
                DelimListMode::ForceMultilineBlock
            } else {
                DelimListMode::Steerable
            };

            if let Some(child) = el.as_node() {
                // E8: Preserve single author blank line inside `block` / `line` bodies.
                if (inside_block_braces || is_line_nt)
                    && self
                        .arena
                        .first_token(child)
                        .is_some_and(|t| self.arena.token(t).has_leading_blank_line())
                    && !self.buf.out.ends_with("{\n")
                    && self.buf.at_line_start()
                {
                    self.ensure_blank_line();
                }
                self.fmt_node(child, child_list_mode);
                // E2: Suppress newline before a terminator token (`;`, `,`).
                let next_is_terminator = idx + 1 < child_len
                    && self.arena.children[child_start + idx + 1]
                        .as_token()
                        .is_some_and(|t| matches!(self.arena.token_text(t), ";" | ","));
                if is_line_nt
                    && !self.in_inline_single_line
                    && child_len == 2
                    && !next_is_terminator
                    && idx + 1 < child_len
                    && self
                        .cst
                        .prod_info(self.arena.node(child).kind)
                        .map(|cm| cm.nonterm.as_str())
                        != pinfo
                            .and_then(|(pi, _)| self.cst.prod_meta.get(pi))
                            .map(|m| m.nonterm.as_str())
                {
                    self.ensure_newline();
                }
            } else if let Some(tok) = el.as_token() {
                if let Some((_, _, is_empty)) = brace_info.block_open(idx) {
                    let collapse_empty =
                        is_empty && self.mutant != Some(GenericFmtMutantKind::DropEmptyBraceCollapse);
                    self.emit_token(tok);
                    if !collapse_empty {
                        self.ensure_newline();
                        self.buf.indent += 1;
                        inside_block_braces = true;
                    }
                } else if let Some((_, _, is_empty)) = brace_info.block_close(idx) {
                    let collapse_empty =
                        is_empty && self.mutant != Some(GenericFmtMutantKind::DropEmptyBraceCollapse);
                    inside_block_braces = false;
                    if collapse_empty {
                        self.prev_text = None;
                        self.prev_tid = u16::MAX;
                        self.emit_token(tok);
                    } else {
                        self.emit_block_close_token(tok);
                    }
                } else {
                    let has_more = idx + 1 < child_len;
                    self.emit_token_in_node(tok, idx == 0, has_more);
                    if (inside_block_braces || (is_line_nt && !self.in_inline_single_line))
                        && self.arena.token_text(tok) == ";"
                    {
                        self.ensure_newline();
                    }
                }
            }
            idx += 1;
        }
    }

    /// Formats a `(...)` or `[...]` slice inside `node` starting at `open_idx` when it encloses
    /// a multi-line steerable list, bumping indentation cleanly even inside block-owning
    /// productions like `KFnDecl::Fn`.
    fn try_fmt_inline_delim_span(&mut self, node: NodeId, open_idx: usize) -> Option<usize> {
        let children = self.arena.node_children(node);
        let open_tok = children[open_idx].as_token()?;
        let expected_close = match self.arena.token_text(open_tok) {
            "(" => ")",
            "[" => "]",
            _ => return None,
        };
        let mut close_idx = None;
        for (i, &el) in children.iter().enumerate().skip(open_idx + 1) {
            if let Some(t) = el.as_token()
                && self.arena.token_text(t) == expected_close
            {
                close_idx = Some(i);
                break;
            }
        }
        let close_idx = close_idx?;
        if close_idx <= open_idx + 1 {
            return None;
        }
        let close_tok = children[close_idx].as_token()?;
        let inner = &children[open_idx + 1..close_idx];

        let (sep_str, no_trailing_sep) = self.find_inner_steerable_policy(inner)?;
        // O(1) fast-reject for single-line delimited lists with no trailing sep / newline / comment!
        let nd = self.arena.node(node);
        if !nd.has_any_newline() && !nd.has_line_comment() {
            let prev_before_close = close_tok
                .0
                .checked_sub(1)
                .map(|i| self.arena.token_text(TokenId(i)));
            if prev_before_close != Some(sep_str) {
                return None;
            }
        }

        let mut items: Vec<ArenaChild> = Vec::new();
        let mut seps: Vec<TokenId> = Vec::new();
        for &el in inner {
            if self.collect_coverage {
                self.record_list_wrapper_prods(el);
            }
            collect_inner_steerable_elements(self.arena, self.policy, el, sep_str, &mut items, &mut seps);
        }
        if items.is_empty() {
            return None;
        }
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(self.arena, Some(open_tok), Some(close_tok), &items, &seps);
        let has_trailing_sep = seps.len() >= items.len();
        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        if collapse || !(has_trailing_sep || has_newline || has_line_comment) {
            return None;
        }

        self.emit_token_plain(open_tok);
        self.ensure_newline();
        self.buf.indent += 1;
        self.emit_steerable_multiline_items(&items, &seps, sep_str, no_trailing_sep);

        if self.fmt_toggle == GenericFmtToggle::VerbatimOff
            && arena_token_leading_fmt_toggle(self.arena, close_tok) != Some(false)
        {
            self.buf.indent = self.buf.indent.saturating_sub(1);
            let _ = self.try_emit_token_verbatim(close_tok);
            return Some(close_idx);
        }
        if arena_token_leading_fmt_toggle(self.arena, close_tok) == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        self.buf
            .emit_dangling_leading_comments_arena(self.arena, close_tok, self.effective_indent());
        self.buf.indent = self.buf.indent.saturating_sub(1);
        self.ensure_newline();
        self.emit_token_skip_leading_comments(close_tok);

        Some(close_idx)
    }

    fn find_inner_steerable_policy(&mut self, inner: &[ArenaChild]) -> Option<(&'a str, bool)> {
        for &el in inner {
            if let Some(nid) = el.as_node()
                && let Some((prod_idx, pf)) = self.policy.prod_info_for(self.arena.node(nid).kind)
            {
                if let Some((sk, nt_flag)) = self.lookup_steerable_prod(prod_idx, pf) {
                    if self.collect_coverage
                        && let Some(m) = self.cst.prod_meta.get(prod_idx)
                    {
                        self.record_directive(sk, "steerable", &m.nonterm);
                    }
                    let sep = pf.sep_str.as_deref().unwrap_or(",");
                    return Some((sep, nt_flag));
                }
                if (pf.flags & PF_EBNF_SEP) != 0 {
                    let sep = pf.sep_str.as_deref().unwrap_or(",");
                    return Some((sep, true));
                }
            }
        }
        None
    }

    #[inline]
    fn try_fmt_child_binding(
        &mut self,
        parent_kind: SyntaxKind,
        idx: usize,
        el: ArenaChild,
        prev_was_nonempty_blank_list: &mut bool,
    ) -> bool {
        if parent_kind.0 < GRAMMAR_NT_BASE {
            return false;
        }
        let prod_idx = usize::from(parent_kind.0 - GRAMMAR_NT_BASE);
        let Some((action, key_opt)) = self
            .policy
            .prod_child_actions
            .get(prod_idx)
            .and_then(|row| row.get(idx))
        else {
            return false;
        };
        if *action == ChildBindingAction::None {
            return false;
        }
        let Some(child_node) = el.as_node() else {
            return false;
        };
        let bk = key_opt.as_deref().unwrap_or("");
        match action {
            ChildBindingAction::BlankLine => {
                self.record_directive(None, "blank_line", bk);
                if *prev_was_nonempty_blank_list && self.arena.node(child_node).full_len > 0 {
                    self.ensure_blank_line();
                }
                let emitted = self.fmt_vertical_list(child_node, true);
                if emitted > 0 {
                    *prev_was_nonempty_blank_list = true;
                }
                true
            }
            ChildBindingAction::Line => {
                self.record_directive(None, "line", bk);
                self.fmt_vertical_list(child_node, false);
                true
            }
            ChildBindingAction::Indent => {
                self.record_directive(None, "indent", bk);
                self.ensure_newline();
                self.buf.indent += 1;
                self.fmt_node(child_node, DelimListMode::Steerable);
                self.buf.indent = self.buf.indent.saturating_sub(1);
                self.ensure_newline();
                true
            }
            ChildBindingAction::None => false,
        }
    }

    /// E5: Handles delimited containers `open ... close` (`(...)`, `[...]`, inline `{...}`) that
    /// directly own a steerable list child (or head+tail tuple `open a "," rest close`).
    fn try_fmt_delimited_steerable_container(&mut self, node: NodeId) -> bool {
        let Some((open_idx, close_idx, open_tok, close_tok)) = find_delim_pair(self.arena, node)
        else {
            return false;
        };
        if close_idx <= open_idx + 1 {
            return false;
        }
        let children = self.arena.node_children(node);
        let inner = &children[open_idx + 1..close_idx];
        let Some((sep_str, no_trailing_sep)) = self.find_inner_steerable_policy(inner) else {
            return false;
        };
        // O(1) fast-reject for single-line delimited containers with no trailing sep / newline!
        let nd = self.arena.node(node);
        if !nd.has_any_newline() && !nd.has_line_comment() {
            let prev_before_close = close_tok
                .0
                .checked_sub(1)
                .map(|i| self.arena.token_text(TokenId(i)));
            if prev_before_close != Some(sep_str) {
                return false;
            }
        }

        let mut items: Vec<ArenaChild> = Vec::new();
        let mut seps: Vec<TokenId> = Vec::new();
        for &el in inner {
            if self.collect_coverage {
                self.record_list_wrapper_prods(el);
            }
            collect_inner_steerable_elements(self.arena, self.policy, el, sep_str, &mut items, &mut seps);
        }
        if items.is_empty() {
            return false;
        }

        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(self.arena, Some(open_tok), Some(close_tok), &items, &seps);
        let has_trailing_sep = seps.len() >= items.len();
        let collapse = self.mutant == Some(GenericFmtMutantKind::CollapseMultilineSteerable);
        let is_multiline = !collapse && (has_trailing_sep || has_newline || has_line_comment);
        if !is_multiline {
            return false;
        }

        let child_start = self.arena.node(node).child_start as usize;
        let child_len = self.arena.node(node).child_len as usize;
        for i in 0..open_idx {
            let el = self.arena.children[child_start + i];
            if let Some(n) = el.as_node() {
                self.fmt_node(n, DelimListMode::Steerable);
            } else if let Some(t) = el.as_token() {
                self.emit_token(t);
            }
        }
        self.emit_token_plain(open_tok);
        self.ensure_newline();
        self.buf.indent += 1;

        self.emit_steerable_multiline_items(&items, &seps, sep_str, no_trailing_sep);

        if self.fmt_toggle == GenericFmtToggle::VerbatimOff
            && arena_token_leading_fmt_toggle(self.arena, close_tok) != Some(false)
        {
            self.buf.indent = self.buf.indent.saturating_sub(1);
            let _ = self.try_emit_token_verbatim(close_tok);
        } else {
            if arena_token_leading_fmt_toggle(self.arena, close_tok) == Some(false) {
                self.fmt_toggle = GenericFmtToggle::Active;
            }
            self.buf.emit_dangling_leading_comments_arena(
                self.arena,
                close_tok,
                self.effective_indent(),
            );
            self.buf.indent = self.buf.indent.saturating_sub(1);
            self.ensure_newline();
            self.emit_token_skip_leading_comments(close_tok);
        }

        for i in (close_idx + 1)..child_len {
            let el = self.arena.children[child_start + i];
            if let Some(n) = el.as_node() {
                self.fmt_node(n, DelimListMode::Steerable);
            } else if let Some(t) = el.as_token() {
                self.emit_token(t);
            }
        }
        true
    }

    fn emit_block_close_token(&mut self, close_tok: TokenId) {
        if self.fmt_toggle == GenericFmtToggle::VerbatimOff
            && arena_token_leading_fmt_toggle(self.arena, close_tok) != Some(false)
        {
            self.buf.indent = self.buf.indent.saturating_sub(1);
            let _ = self.try_emit_token_verbatim(close_tok);
            return;
        }
        if arena_token_leading_fmt_toggle(self.arena, close_tok) == Some(false) {
            self.fmt_toggle = GenericFmtToggle::Active;
        }
        self.buf
            .emit_dangling_leading_comments_arena(self.arena, close_tok, self.effective_indent());
        self.buf.indent = self.buf.indent.saturating_sub(1);
        self.ensure_newline();
        self.emit_token_skip_leading_comments(close_tok);
    }

    fn emit_steerable_multiline_items(
        &mut self,
        items: &[ArenaChild],
        seps: &[TokenId],
        sep: &str,
        no_trailing_sep: bool,
    ) {
        let synthesize_trailing = !no_trailing_sep
            && self.mutant != Some(GenericFmtMutantKind::DropSteerableTrailingSep);
        let len = items.len();
        for (idx, &item) in items.iter().enumerate() {
            if self.try_emit_fmt_off_child(item) {
                if self.mutant != Some(GenericFmtMutantKind::DropFmtOffInSteerable)
                    && let Some(&sep_tok) = seps.get(idx)
                {
                    self.buf.push_verbatim(self.arena.token_full_text(sep_tok));
                    if let Some(t) = arena_token_trailing_fmt_toggle(self.arena, sep_tok) {
                        self.fmt_toggle = if t {
                            GenericFmtToggle::VerbatimOff
                        } else {
                            GenericFmtToggle::Active
                        };
                    }
                    self.prev_text = None;
                    self.prev_tid = u16::MAX;
                }
                continue;
            }
            if arena_child_first_token(self.arena, item)
                .is_some_and(|t| self.arena.token(t).has_leading_blank_line())
                && self.buf.at_line_start()
                && !self.buf.out.ends_with("{\n")
            {
                self.ensure_blank_line();
            }
            if let Some(n) = item.as_node() {
                self.fmt_node(n, DelimListMode::Steerable);
            } else if let Some(t) = item.as_token() {
                self.emit_token(t);
            }
            let is_last = idx + 1 == len;
            if !is_last || synthesize_trailing {
                if let Some(&sep_tok) = seps.get(idx) {
                    self.emit_token(sep_tok);
                } else if self.mutant == Some(GenericFmtMutantKind::DropTrailingSepBeforeComment) {
                    self.buf.out.push_str(sep);
                } else {
                    self.buf.insert_sep_at_last_token(sep);
                }
            } else if let Some(&sep_tok) = seps.get(idx) {
                self.emit_token(sep_tok);
            }
            self.ensure_newline();
        }
    }

    fn emit_verbatim_node(&mut self, node: NodeId) {
        let Some(first) = self.arena.first_token(node) else {
            return;
        };
        let last = self.arena.last_token(node).unwrap_or(first);

        let res = self.buf.emit_leading_comments_arena(
            self.arena,
            first,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
        }
        let first_text = self.arena.token_text(first);
        let first_tid = self.arena.token(first).term_id;
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text
            && self.decide_space(self.prev_tid, first_tid, prev, first_text, false, true)
        {
            self.buf.out.push(' ');
        }

        let (ts, te) = self.arena.node_trimmed_range(node);
        self.buf.push_token_text(&self.src[ts..te]);

        let last_text = self.arena.token_text(last);
        let last_tid = self.arena.token(last).term_id;
        self.finish_trailing_comments(last, last_tid, last_text, None);
    }

    fn fmt_vertical_list(&mut self, node: NodeId, blank_lines: bool) -> usize {
        let mut items: Vec<NodeId> = Vec::new();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_repeated_items(self.arena, self.policy, node, &mut items);
        let count = items.len();
        if count > 0 && !self.buf.at_line_start() {
            self.ensure_newline();
        }
        let mut prev_group_info: Option<&'a ProdFormatInfo> = None;
        for (idx, item) in items.into_iter().enumerate() {
            let item_has_comments = self.arena.node(item).has_comments();
            let leading_toggle = if item_has_comments || self.fmt_toggle == GenericFmtToggle::VerbatimOff {
                self.arena
                    .first_token(item)
                    .and_then(|t| arena_token_leading_fmt_toggle(self.arena, t))
            } else {
                None
            };
            if leading_toggle == Some(false) {
                self.fmt_toggle = GenericFmtToggle::Active;
            }
            if self.fmt_toggle == GenericFmtToggle::VerbatimOff || leading_toggle == Some(true) {
                if idx > 0 && self.fmt_toggle == GenericFmtToggle::Active && blank_lines {
                    self.ensure_blank_line();
                }
                let raw = self.arena.node_full_text(item);
                let emitted = if self.buf.out.ends_with("\n\n") {
                    raw.trim_start_matches(['\n', '\r'])
                } else {
                    raw
                };
                self.buf.push_verbatim(emitted);
                self.ensure_newline();
                self.fmt_toggle =
                    if update_fmt_off_from_arena_child(self.arena, ArenaChild::node(item), true) {
                        GenericFmtToggle::VerbatimOff
                    } else {
                        GenericFmtToggle::Active
                    };
                prev_group_info = None;
                continue;
            }

            let cur_info = self.item_group_info(item);
            if idx > 0 {
                let grouped = cur_info.is_some_and(|ci| {
                    prev_group_info.is_some_and(|pi| self.policy.same_group_family(pi, ci))
                });
                let author_blank = self
                    .arena
                    .first_token(item)
                    .is_some_and(|t| self.arena.token(t).has_leading_blank_line());
                let split_blank = author_blank
                    && self.mutant != Some(GenericFmtMutantKind::DropGroupBlankLineSplit);
                if grouped && !split_blank {
                    if self.collect_coverage
                        && let Some(gk) = cur_info.and_then(|ci| ci.group_key.as_deref())
                    {
                        self.record_directive(None, "group", gk);
                    }
                    self.ensure_newline();
                } else if blank_lines || author_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
            }
            self.fmt_node(item, DelimListMode::Steerable);
            self.ensure_newline();
            prev_group_info = cur_info;
        }
        count
    }

    /// E11: Resolves the group family info for `group` matching, unwrapping left-factored wrapper
    /// productions (e.g. `KGrammarItemDecl::IdentRule` -> `KGrammarIdentTail::*`).
    #[inline]
    fn item_group_info(&self, item: NodeId) -> Option<&'a ProdFormatInfo> {
        let outer = self
            .policy
            .prod_info_for(self.arena.node(item).kind)
            .map(|(_, pf)| pf);
        if let Some(pf) = outer
            && pf.group_key.is_some()
        {
            return Some(pf);
        }
        for &el in self.arena.node_children(item) {
            if let Some(nid) = el.as_node()
                && let Some((_, pf)) = self.policy.prod_info_for(self.arena.node(nid).kind)
                && pf.group_key.is_some()
            {
                return Some(pf);
            }
        }
        outer
    }

    fn try_fmt_steerable_list(
        &mut self,
        node: NodeId,
        sep: &'a str,
        no_trailing_sep: bool,
        list_mode: DelimListMode,
    ) -> bool {
        // O(1) fast-path for short single-line steerable lists: format children directly in-place
        // without allocating `items`/`seps` `Vec`s (cannot be multi-line or trigger `smashed-line`).
        let nd = self.arena.node(node);
        if list_mode != DelimListMode::ForceMultilineBlock
            && !nd.has_any_newline()
            && !nd.has_line_comment()
            && (nd.full_len as usize) <= SMASHED_LINE_MAX_CHARS
            && self
                .arena
                .last_token(node)
                .is_none_or(|t| self.arena.token_text(t) != sep)
        {
            return false;
        }
        let mut items: Vec<ArenaChild> = Vec::new();
        let mut seps: Vec<TokenId> = Vec::new();
        if self.collect_coverage {
            self.record_list_wrapper_prods(ArenaChild::node(node));
        }
        collect_separated_items(self.arena, self.cst, self.policy, node, sep, &mut items, &mut seps);
        if items.is_empty() {
            return false;
        }
        let has_trailing_sep = seps.len() >= items.len();
        let (has_newline, has_line_comment) =
            shallow_steerable_trivia(self.arena, None, None, &items, &seps);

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
            let second_item_off = items
                .get(1)
                .and_then(|&el| arena_child_first_token(self.arena, el))
                .map(|t| self.arena.token_full_range(t).0);
            for (idx, item) in items.into_iter().enumerate() {
                if let Some(n) = item.as_node() {
                    self.fmt_node(n, DelimListMode::Steerable);
                } else if let Some(t) = item.as_token() {
                    self.emit_token(t);
                }
                if idx + 1 < len {
                    if let Some(&sep_tok) = seps.get(idx) {
                        self.emit_token(sep_tok);
                    } else {
                        self.buf.push_token_text(sep);
                        self.prev_text = Some(sep);
                        self.prev_tid = u16::MAX;
                    }
                }
            }
            if len >= SMASHED_LIST_MIN_ITEMS {
                let rendered_slice = &self.buf.out[start_out..];
                let rendered_width = rendered_slice.chars().count();
                if rendered_width > SMASHED_LINE_MAX_CHARS {
                    let (ts, te) = self.arena.node_trimmed_range(node);
                    let inside_fmt_off = self
                        .off_ranges
                        .iter()
                        .any(|&(os, oe)| ts >= os && te <= oe);
                    if !inside_fmt_off && !has_giant_token(self.arena, node) {
                        let (line, col) = offset_to_line_col(self.src, ts);
                        let fix = second_item_off.map(|pos| LintTextEdit {
                            start: pos,
                            end: pos,
                            replacement: "\n".to_owned(),
                        });
                        let kind_name = self.cst.kind_name(self.arena.node(node).kind);
                        self.lints.push(SmashedLineLint {
                            start: ts,
                            end: te,
                            line,
                            col,
                            kind: kind_name.clone(),
                            item_count: len,
                            width: rendered_width,
                            message: format!(
                                "{len}-item {kind_name} crammed onto one {rendered_width}-char line; add a newline or trailing `{sep}` to expand",
                            ),
                            fix,
                        });
                    }
                }
            }
        }
        true
    }

    #[inline]
    fn finish_trailing_comments(
        &mut self,
        tok: TokenId,
        tid: u16,
        text: &'a str,
        space_after_ov: Option<SpaceOverride>,
    ) {
        let t = self.arena.token(tok);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let tres = self.buf.emit_trailing_comments_arena(self.arena, tok, drop);
        if t.has_trailing_comment()
            && let Some(toggle) = arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        if tres.emitted_line_comment {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
        } else {
            self.prev_text = Some(text);
            self.prev_tid = tid;
            self.prev_had_trailing_trivia = t.trail_len > 0;
            self.prev_space_after = space_after_ov;
        }
    }

    fn emit_token_skip_leading_comments(&mut self, tok: TokenId) {
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        }
        let text = self.arena.token_text(tok);
        let tid = self.arena.token(tok).term_id;
        self.buf.push_token_text(text);
        self.finish_trailing_comments(tok, tid, text, None);
    }

    fn try_emit_token_verbatim(&mut self, tok: TokenId) -> bool {
        let t = self.arena.token(tok);
        if t.kind == GRAMMAR_EOF_KIND {
            return false;
        }
        if t.has_leading_comment()
            && let Some(toggle) = arena_token_leading_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        if self.fmt_toggle != GenericFmtToggle::VerbatimOff {
            return false;
        }
        let raw = self.arena.token_full_text(tok);
        let slice = if self.buf.out.ends_with('\n') {
            raw.strip_prefix("\r\n")
                .or_else(|| raw.strip_prefix('\n'))
                .unwrap_or(raw)
        } else {
            raw
        };
        self.buf.push_verbatim(slice);
        self.prev_text = None;
        self.prev_tid = u16::MAX;
        self.prev_space_after = None;
        if t.has_trailing_comment()
            && let Some(toggle) = arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.fmt_toggle = if toggle {
                GenericFmtToggle::VerbatimOff
            } else {
                GenericFmtToggle::Active
            };
        }
        true
    }

    fn emit_token_plain(&mut self, tok: TokenId) {
        if self.try_emit_token_verbatim(tok) {
            return;
        }
        let t = *self.arena.token(tok);
        let res = self.buf.emit_leading_comments_arena(
            self.arena,
            tok,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
        }
        let text = self.arena.token_text(tok);
        let adjacent_raw = !self.prev_had_trailing_trivia && t.lead_len == 0;
        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text {
            if self.collect_coverage {
                self.coverage
                    .token_pairs_hit
                    .insert((prev.to_owned(), text.to_owned()));
                if self.prev_tid != u16::MAX && t.term_id != u16::MAX {
                    self.coverage
                        .token_term_pairs_hit
                        .insert((self.prev_tid, t.term_id));
                }
            }
            if self.decide_space(self.prev_tid, t.term_id, prev, text, adjacent_raw, false) {
                self.buf.out.push(' ');
            }
        }
        self.buf.push_token_text(text);
        self.finish_trailing_comments(tok, t.term_id, text, None);
    }

    #[inline]
    fn emit_token(&mut self, tok: TokenId) {
        self.emit_token_in_node(tok, false, false);
    }

    fn emit_token_in_node(&mut self, tok: TokenId, at_first_child: bool, has_more_siblings: bool) {
        if self.try_emit_token_verbatim(tok) {
            return;
        }
        let t = *self.arena.token(tok);
        if t.kind == GRAMMAR_EOF_KIND {
            self.buf
                .emit_eof_comments_arena(self.arena, tok, self.effective_indent());
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
            return;
        }

        let res = self.buf.emit_leading_comments_arena(
            self.arena,
            tok,
            !self.buf.at_line_start(),
            self.effective_indent(),
        );
        if res.emitted_own_line {
            self.prev_text = None;
            self.prev_tid = u16::MAX;
            self.prev_space_after = None;
        }

        let text = self.arena.token_text(tok);
        let adjacent_raw = !self.prev_had_trailing_trivia && t.lead_len == 0;

        let closing_tight = self.active_tight_inside.last().is_some_and(|c| *c == text);
        let closing_space = self.active_space_inside.last().is_some_and(|c| *c == text);

        if self.buf.at_line_start() {
            self.buf.push_indent_levels(self.effective_indent());
        } else if let Some(prev) = self.prev_text {
            if self.collect_coverage {
                self.coverage
                    .token_pairs_hit
                    .insert((prev.to_owned(), text.to_owned()));
                if self.prev_tid != u16::MAX && t.term_id != u16::MAX {
                    self.coverage
                        .token_term_pairs_hit
                        .insert((self.prev_tid, t.term_id));
                }
            }
            if self.decide_space(
                self.prev_tid,
                t.term_id,
                prev,
                text,
                adjacent_raw,
                at_first_child,
            ) {
                self.buf.out.push(' ');
            }
        }

        self.just_opened_inside = None;
        if closing_tight {
            self.active_tight_inside.pop();
        } else if closing_space {
            self.active_space_inside.pop();
        } else if let Some((sk, close)) = self.match_tight_inside_opener(t.term_id, text) {
            self.record_pair_directive(sk, "tight_inside", text, close);
            self.active_tight_inside.push(close);
            self.just_opened_inside = Some(OpenedInside::Tight);
        } else if let Some((sk, close)) = self.match_space_inside_opener(t.term_id, text) {
            self.record_pair_directive(sk, "space_inside", text, close);
            self.active_space_inside.push(close);
            self.just_opened_inside = Some(OpenedInside::Space);
        }

        let space_after_ov = self.compute_space_after_override(t.term_id, text, has_more_siblings);
        self.buf.push_token_text(text);
        self.finish_trailing_comments(tok, t.term_id, text, space_after_ov);
    }
}

struct BraceLayout {
    format_as_block: bool,
    /// Inline fixed-size array of up to 4 `(open_idx, close_idx, is_empty)` pairs (zero heap
    /// allocation on every node!).
    count: usize,
    pairs: [(usize, usize, bool); 4],
}

impl BraceLayout {
    const EMPTY: Self = Self {
        format_as_block: false,
        count: 0,
        pairs: [(0, 0, false); 4],
    };

    #[inline]
    fn push(&mut self, pair: (usize, usize, bool)) {
        if self.count < self.pairs.len() {
            self.pairs[self.count] = pair;
            self.count += 1;
            self.format_as_block = true;
        }
    }

    #[inline]
    fn block_open(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.pairs
            .iter()
            .take(self.count)
            .copied()
            .find(|&(o, _, _)| o == idx)
    }

    #[inline]
    fn block_close(&self, idx: usize) -> Option<(usize, usize, bool)> {
        self.pairs
            .iter()
            .take(self.count)
            .copied()
            .find(|&(_, c, _)| c == idx)
    }
}

fn analyze_brace_layout(
    arena: &SyntaxArena,
    node: NodeId,
    is_block_node: bool,
    is_inline_node: bool,
    f: &GenericCstFormatter<'_>,
) -> BraceLayout {
    let children = arena.node_children(node);
    let mut raw_pairs = [(0usize, 0usize); 4];
    let mut raw_count = 0usize;
    let mut cur_open: Option<usize> = None;
    for (idx, &el) in children.iter().enumerate() {
        if let Some(tid) = el.as_token() {
            let txt = arena.token_text(tid);
            if txt == "{" && cur_open.is_none() {
                cur_open = Some(idx);
            } else if txt == "}"
                && let Some(oi) = cur_open.take()
                && raw_count < raw_pairs.len()
            {
                raw_pairs[raw_count] = (oi, idx);
                raw_count += 1;
            }
        }
    }
    if raw_count == 0 {
        return BraceLayout::EMPTY;
    }

    let last_pair_idx = raw_count - 1;
    let mut layout = BraceLayout::EMPTY;
    for (p_idx, &(oi, ci)) in raw_pairs[..raw_count].iter().enumerate() {
        let is_last = p_idx == last_pair_idx;
        let followed_by_brace_child = raw_count == 1
            && children[ci + 1..].iter().any(|&el| {
                arena_child_first_token(arena, el).is_some_and(|t| arena.token_text(t) == "{")
            });
        let brace_styled_inline = is_inline_node
            || followed_by_brace_child
            || f.scope_has_tight_inside_brace()
            || f.scope_has_space_inside_brace();

        let open_nl = children[oi]
            .as_token()
            .is_some_and(|t| arena.token(t).has_trailing_newline());
        let close_nl = children[ci].as_token().is_some_and(|t| {
            arena.token(t).has_any_newline()
                && arena.token_leading(t).iter().any(|tr| tr.is_newline())
        });
        let steered_multiline = open_nl || close_nl;

        let as_block = if is_block_node {
            true
        } else if is_last {
            !brace_styled_inline
                || (is_inline_node && steered_multiline && !f.scope_has_space_inside_brace())
        } else {
            steered_multiline
        };
        if !as_block {
            continue;
        }
        let inner_empty = children[oi + 1..ci].iter().all(|&el| {
            if let Some(t) = el.as_token() {
                let tk = arena.token(t);
                tk.full_len == 0 && !tk.has_comments()
            } else if let Some(n) = el.as_node() {
                let nd = arena.node(n);
                nd.full_len == 0 && !nd.has_comments()
            } else {
                true
            }
        });
        let close_has_comments = children[ci]
            .as_token()
            .is_some_and(|t| arena.token(t).has_leading_comment());
        layout.push((oi, ci, inner_empty && !close_has_comments));
    }
    layout
}

#[inline]
fn arena_child_first_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
    if let Some(tid) = el.as_token() {
        Some(tid)
    } else if let Some(nid) = el.as_node() {
        arena.first_token(nid)
    } else {
        None
    }
}

#[inline]
fn arena_child_last_token(arena: &SyntaxArena, el: ArenaChild) -> Option<TokenId> {
    if let Some(tid) = el.as_token() {
        Some(tid)
    } else if let Some(nid) = el.as_node() {
        arena.last_token(nid)
    } else {
        None
    }
}

fn shallow_steerable_trivia(
    arena: &SyntaxArena,
    open_tok: Option<TokenId>,
    close_tok: Option<TokenId>,
    items: &[ArenaChild],
    seps: &[TokenId],
) -> (bool, bool) {
    let mut has_newline = open_tok.is_some_and(|t| arena.token(t).has_trailing_newline())
        || close_tok.is_some_and(|t| {
            arena.token(t).has_any_newline()
                && arena.token_leading(t).iter().any(|tr| tr.is_newline())
        });
    let mut has_line_comment = open_tok.is_some_and(|t| {
        arena.token(t).has_trailing_comment()
            && arena
                .token_trailing(t)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
    }) || close_tok.is_some_and(|t| {
        arena.token(t).has_leading_comment()
            && arena
                .token_leading(t)
                .iter()
                .any(|tr| tr.kind == TriviaKind::LineComment)
    });
    for &sep_tok in seps {
        let st = arena.token(sep_tok);
        if st.has_any_newline() {
            has_newline = true;
        }
        if st.has_line_comment() {
            has_line_comment = true;
        }
    }
    for &item in items {
        if let Some(ft) = arena_child_first_token(arena, item) {
            let t = arena.token(ft);
            if t.has_any_newline()
                && arena.token_leading(ft).iter().any(|tr| tr.is_newline())
            {
                has_newline = true;
            }
            if t.has_leading_comment()
                && arena
                    .token_leading(ft)
                    .iter()
                    .any(|tr| tr.kind == TriviaKind::LineComment)
            {
                has_line_comment = true;
            }
        }
        if let Some(lt) = arena_child_last_token(arena, item) {
            let t = arena.token(lt);
            if t.has_trailing_newline() {
                has_newline = true;
            }
            if t.has_trailing_comment()
                && arena
                    .token_trailing(lt)
                    .iter()
                    .any(|tr| tr.kind == TriviaKind::LineComment)
            {
                has_line_comment = true;
            }
        }
    }
    (has_newline, has_line_comment)
}

fn find_delim_pair(
    arena: &SyntaxArena,
    node: NodeId,
) -> Option<(usize, usize, TokenId, TokenId)> {
    let mut open: Option<(usize, TokenId, &str)> = None;
    for (idx, &el) in arena.node_children(node).iter().enumerate() {
        if let Some(t) = el.as_token() {
            match arena.token_text(t) {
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

fn has_giant_token(arena: &SyntaxArena, node: NodeId) -> bool {
    let n = arena.node(node);
    if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
        return false;
    }
    let first = n.first_tok as usize;
    let last = n.last_tok as usize;
    arena.tokens[first..=last]
        .iter()
        .any(|t| (t.text_len as usize) >= GIANT_ATOM_MIN_LEN)
}

#[inline]
fn tokens_would_merge(
    prev: &str,
    next: &str,
    adjacent_raw: bool,
    merge_hazards: &BTreeSet<String>,
) -> bool {
    let (Some(p_last), Some(n_first)) = (
        prev.as_bytes().last().copied(),
        next.as_bytes().first().copied(),
    ) else {
        return false;
    };
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    if is_word(p_last) && is_word(n_first) {
        return true;
    }
    if prev == ">" && next == ">" && adjacent_raw {
        return false;
    }
    if prev.len() + next.len() <= 8 {
        let mut buf = [0u8; 8];
        let p_len = prev.len();
        let total = p_len + next.len();
        buf[..p_len].copy_from_slice(prev.as_bytes());
        buf[p_len..total].copy_from_slice(next.as_bytes());
        if let Ok(joined) = std::str::from_utf8(&buf[..total])
            && merge_hazards.contains(joined)
        {
            return true;
        }
    }
    let pair = [p_last, n_first];
    if let Ok(s) = std::str::from_utf8(&pair)
        && merge_hazards.contains(s)
    {
        return true;
    }
    false
}

fn collect_repeated_items(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    out: &mut Vec<NodeId>,
) {
    let n = arena.node(node);
    let is_list_wrapper = policy
        .prod_info_for(n.kind)
        .is_some_and(|(_, pf)| (pf.flags & PF_RECURSIVE_LIST) != 0);
    if is_list_wrapper {
        for &el in arena.node_children(node) {
            if let Some(child) = el.as_node() {
                collect_repeated_items(arena, policy, child, out);
            }
        }
    } else if n.child_len > 0 {
        out.push(node);
    }
}

fn collect_inner_steerable_elements(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    el: ArenaChild,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    if let Some(t) = el.as_token() {
        if arena.token_text(t) == sep {
            seps.push(t);
        } else if arena.token(t).full_len > 0 {
            items.push(el);
        }
    } else if let Some(n) = el.as_node() {
        let nd = arena.node(n);
        if policy
            .prod_info_for(nd.kind)
            .is_some_and(|(_, pf)| (pf.flags & PF_RECURSIVE_LIST) != 0)
        {
            collect_separated_items_fast(arena, policy, n, sep, items, seps);
        } else if nd.full_len > 0 {
            items.push(el);
        }
    }
}

fn collect_separated_items_fast(
    arena: &SyntaxArena,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    for &el in arena.node_children(node) {
        if let Some(t) = el.as_token() {
            if arena.token_text(t) == sep {
                seps.push(t);
            } else if arena.token(t).full_len > 0 {
                items.push(el);
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            if policy
                .prod_info_for(nd.kind)
                .is_some_and(|(_, pf)| (pf.flags & (PF_RECURSIVE_LIST | PF_EBNF_SEP)) != 0)
            {
                collect_separated_items_fast(arena, policy, n, sep, items, seps);
            } else if nd.full_len > 0 {
                items.push(el);
            }
        }
    }
}

fn collect_separated_items(
    arena: &SyntaxArena,
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    sep: &str,
    items: &mut Vec<ArenaChild>,
    seps: &mut Vec<TokenId>,
) {
    let my_nt = cst.prod_info(arena.node(node).kind).map(|m| m.nonterm.as_str());
    for &el in arena.node_children(node) {
        if let Some(t) = el.as_token() {
            if arena.token_text(t) == sep {
                seps.push(t);
            } else if arena.token(t).full_len > 0 {
                items.push(el);
            }
        } else if let Some(n) = el.as_node() {
            let nd = arena.node(n);
            let same_nt = cst.prod_info(nd.kind).map(|m| m.nonterm.as_str()) == my_nt;
            let is_ebnf_sep = policy
                .prod_info_for(nd.kind)
                .is_some_and(|(_, pf)| (pf.flags & PF_EBNF_SEP) != 0);
            if same_nt || is_ebnf_sep {
                collect_separated_items(arena, cst, policy, n, sep, items, seps);
            } else if nd.full_len > 0 {
                items.push(el);
            }
        }
    }
}

/// Compares two reduced grammar ASTs allowing canonical trailing-separator normalization
/// (`ListTy::Cons(x, ListTy::Nil) == ListTy::Single(x)`), which occurs whenever a hand-written
/// LR(1) list nonterminal distinguishes `Single(x)` from `Cons(x, Nil)` on trailing commas.
fn asts_equivalent_modulo_trailing_sep(
    a: Option<&crate::lang::val::Val>,
    b: Option<&crate::lang::val::Val>,
) -> bool {
    use crate::lang::val::Val;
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

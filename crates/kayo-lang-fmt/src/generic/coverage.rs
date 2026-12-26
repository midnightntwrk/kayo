#![forbid(unsafe_code)]
//! 2D formatter/grammar completeness accounting, `LR(1)` spacing boundaries, and mutant catalog.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::lower::collect_separated_items_fast;
use super::policy::{
    ChildBindingAction, CompiledFormatPolicy, PF_BLOCK, PF_CHAIN, PF_EBNF_SEP,
    PF_EBNF_SEP_TRAILING, PF_INLINE, PF_LINE_NT, PF_SOFT_LINE, PF_STEERABLE,
    PF_STEERABLE_NO_TRAIL, PF_TIGHT, RootSpace, cached_format_policy,
};
use kayo_lang_core::lang::core_ir::CoreGrammar;
use kayo_lang_core::lang::cst::{GRAMMAR_EOF_KIND, GRAMMAR_NT_BASE};
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lint::{arena_token_trailing_fmt_toggle, comment_toggles_fmt};
use kayo_lang_core::lang::grammar_lr::{CfgAction, CfgSym, CfgTerm};
use kayo_lang_core::lang::syntax_tree::{NodeId, SyntaxArena, SyntaxKind, TokenId};
use kayo_lang_core::lang::trivia::TriviaKind;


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
    /// Own-line `// kayo-fmt: on` directive in leading trivia.
    FmtOnOwnLine,
    /// Own-line `// kayo-fmt: on` followed by another comment in the same leading trivia slice.
    FmtOnBeforeComment,
    /// Own-line `// kayo-fmt: on` immediately before a closing `}` delimiter.
    FmtOnBeforeCloseBrace,
    /// Own-line `// kayo-fmt: on` attached to the synthetic `Eof` token.
    FmtOnBeforeEof,
    /// Multi-line `/* ... \n ... */` block comment spanning at least two lines.
    MultiLineBlockComment,
    /// Preserved blank line in leading trivia.
    BlankLine,
    /// Comment attached to the synthetic `Eof` token.
    EofComment,
    /// Blank line attached to the synthetic `Eof` token.
    EofBlankLine,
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
        Self::FmtOnOwnLine,
        Self::FmtOnBeforeComment,
        Self::FmtOnBeforeCloseBrace,
        Self::FmtOnBeforeEof,
        Self::MultiLineBlockComment,
        Self::BlankLine,
        Self::EofComment,
        Self::EofBlankLine,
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
            Self::FmtOnOwnLine => "fmt_on_own_line",
            Self::FmtOnBeforeComment => "fmt_on_before_comment",
            Self::FmtOnBeforeCloseBrace => "fmt_on_before_close_brace",
            Self::FmtOnBeforeEof => "fmt_on_before_eof",
            Self::MultiLineBlockComment => "multi_line_block_comment",
            Self::BlankLine => "blank_line",
            Self::EofComment => "eof_comment",
            Self::EofBlankLine => "eof_blank_line",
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
                | Self::FmtOnOwnLine
                | Self::FmtOnBeforeComment
                | Self::FmtOnBeforeCloseBrace
                | Self::FmtOnBeforeEof
                | Self::MultiLineBlockComment
                | Self::EofComment
        )
    }
}

fn strip_scope_prefix(k: &str) -> &str {
    let Some(rest) = k.strip_prefix("in:") else {
        return k;
    };
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b':' {
            if i + 1 < bytes.len() && bytes[i + 1] == b':' {
                i += 2;
                continue;
            }
            return &rest[i + 1..];
        }
        i += 1;
    }
    rest
}

/// Enumerates genuinely achievable `(FmtDirectiveKind, FmtTriviaShape)` 2D coverage cells for a
/// grammar based strictly on the directive kinds declared in its `format { ... }` block.
#[must_use]
pub fn applicable_directive_trivia_pairs(
    declared_keys: &[String],
) -> Vec<(FmtDirectiveKind, FmtTriviaShape)> {
    let mut kinds = BTreeSet::new();
    for k in declared_keys {
        let inner = strip_scope_prefix(k);
        let verb = inner.split_once(':').map_or(inner, |(v, _)| v);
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
                FmtTriviaShape::MultiLineBlockComment,
                FmtTriviaShape::FmtOffOwnLine,
                FmtTriviaShape::FmtOnOwnLine,
                FmtTriviaShape::FmtOnBeforeCloseBrace,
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
                FmtTriviaShape::FmtOnOwnLine,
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
                FmtTriviaShape::FmtOnOwnLine,
                FmtTriviaShape::FmtOnBeforeComment,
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
            let inner = strip_scope_prefix(k);
            if let Some(lit) = inner
                .strip_prefix("tight_before:")
                .or_else(|| inner.strip_prefix("space_before:"))
                && !lit.is_empty()
            {
                check_before.insert(lit);
            } else if let Some(lit) = inner
                .strip_prefix("tight_after:")
                .or_else(|| inner.strip_prefix("space_after:"))
                && !lit.is_empty()
            {
                check_after.insert(lit);
            } else if let Some(lit) = inner.strip_prefix("tight_around:")
                && !lit.is_empty()
            {
                check_before.insert(lit);
                check_after.insert(lit);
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
            let kayo_lang_core::lang::grammar_lr::LrAction::Shift(s1) = act else {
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
                    kayo_lang_core::lang::grammar_lr::LrAction::NonAssocError
                        | kayo_lang_core::lang::grammar_lr::LrAction::Accept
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
    let has_steerable_trail = policy.prod_info.iter().any(|pf| {
        ((pf.flags & PF_STEERABLE) != 0
            && (pf.flags & PF_STEERABLE_NO_TRAIL) == 0
            && pf.can_trailing_sep)
            || (pf.flags & PF_EBNF_SEP_TRAILING) != 0
    });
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

/// Per-production coverage key: the production's own `CfgProd::label` (`Nt: items => Variant`).
///
/// Keying by production rather than by AST constructor keeps productions of different
/// nonterminals that build the same constructor apart (e.g. `KNoBraceExpr` and `KExpr` both
/// building `KExpr::Bin`).
///
/// AOT static tables do not store `CfgProd::label`. There, constructor productions are keyed by
/// a label rebuilt in the same `Nt: symbols => Variant` shape from the compiled CFG, and every
/// other production keeps its stored `GrammarProdMeta::label`, which already equals its
/// `CfgProd::label`.
#[must_use]
pub(crate) fn production_coverage_key(rt: &CompiledGrammarRuntime, prod_idx: usize) -> String {
    let cfg = &rt.table.cfg;
    let Some(prod) = cfg.prods.get(prod_idx) else {
        return String::new();
    };
    if !prod.label.is_empty() {
        return prod.label.clone();
    }
    let Some(meta) = rt.prod_meta.get(prod_idx) else {
        return String::new();
    };
    let Some(ctor) = meta.ctor.as_deref() else {
        return meta.label.clone();
    };
    let mut out = String::with_capacity(meta.nonterm.len() + 16 * (prod.rhs.len() + 1));
    out.push_str(&meta.nonterm);
    out.push(':');
    for sym in &prod.rhs {
        out.push(' ');
        match *sym {
            CfgSym::Term(t) => match cfg.terms.get(t) {
                Some(CfgTerm::Lit(s)) => {
                    out.push('"');
                    out.push_str(s);
                    out.push('"');
                }
                Some(CfgTerm::Tok(name)) => out.push_str(name),
                Some(CfgTerm::Eof) | None => out.push('$'),
            },
            CfgSym::NonTerm(nt) => {
                out.push_str(cfg.nonterms.get(nt).map_or("?", |n| n.name.as_str()));
            }
        }
    }
    out.push_str(" => ");
    out.push_str(ctor.rsplit("::").next().unwrap_or(ctor));
    out
}

/// [`production_coverage_key`] for every production of `rt`, indexed by `prod_idx`.
#[must_use]
pub(crate) fn production_coverage_keys(rt: &CompiledGrammarRuntime) -> Vec<String> {
    (0..rt.table.cfg.prods.len())
        .map(|idx| production_coverage_key(rt, idx))
        .collect()
}

/// Coverage keys of the user-declared productions of a runtime decoded from AOT static tables,
/// selected by membership of their stored `GrammarProdMeta::label` in the tables' legacy
/// constructor-keyed catalog (`legacy_user_labels`).
#[must_use]
pub(crate) fn static_user_production_coverage_keys(
    rt: &CompiledGrammarRuntime,
    legacy_user_labels: &[String],
) -> Vec<String> {
    let legacy: BTreeSet<&str> = legacy_user_labels.iter().map(String::as_str).collect();
    let mut keys = BTreeSet::new();
    for (idx, meta) in rt.prod_meta.iter().enumerate() {
        if legacy.contains(meta.label.as_str()) {
            keys.insert(production_coverage_key(rt, idx));
        }
    }
    keys.into_iter().collect()
}

/// Enumerates the coverage keys of all user-declared productions in `g` (used by `FMT-2` generic
/// completeness; see [`production_coverage_key`]).
#[must_use]
pub fn grammar_production_labels(g: &CoreGrammar) -> Vec<String> {
    let rt = g.runtime_cache.runtime(g);
    let mut labels = BTreeSet::new();
    for (idx, prod) in rt.table.cfg.prods.iter().enumerate() {
        if matches!(prod.action, CfgAction::UserRule { .. }) {
            labels.insert(production_coverage_key(&rt, idx));
        }
    }
    labels.into_iter().collect()
}

/// Purdom '72 production coverage measured by set inclusion over production indices.
#[cfg(test)]
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct PurdomProductionCoverage {
    /// Non-augmented productions whose LHS is reachable from the start symbol through
    /// productive productions and whose RHS symbols are all productive.
    pub(crate) targets: BTreeSet<usize>,
    /// `targets ∩ fired`.
    pub(crate) covered: BTreeSet<usize>,
    /// `targets \ fired`.
    pub(crate) missing: BTreeSet<usize>,
}

#[cfg(test)]
impl PurdomProductionCoverage {
    /// Returns `true` iff at least `pct` percent of `targets` are in `covered`.
    #[must_use]
    pub(crate) fn meets_percent(&self, pct: usize) -> bool {
        self.covered.len().saturating_mul(100) >= self.targets.len().saturating_mul(pct)
    }
}

/// Computes Purdom production coverage of `fired` (production indices observed in parsed
/// sentences) against the reachable, productive productions of `rt` by set inclusion.
///
/// Fired productions outside the target set (augmented start, unproductive or unreachable
/// productions) never inflate coverage, unlike a raw `fired.len() / reachable` ratio.
#[cfg(test)]
#[must_use]
pub(crate) fn purdom_production_coverage(
    rt: &CompiledGrammarRuntime,
    fired: &BTreeSet<usize>,
) -> PurdomProductionCoverage {
    let cfg = &rt.table.cfg;
    let n_nt = cfg.nonterms.len();
    let mut productive = vec![false; n_nt];
    let sym_productive = |productive: &[bool], sym: CfgSym| match sym {
        CfgSym::Term(_) => true,
        CfgSym::NonTerm(nt) => productive.get(nt).copied().unwrap_or(false),
    };
    let mut changed = true;
    while changed {
        changed = false;
        for prod in &cfg.prods {
            if prod.lhs < n_nt
                && !productive[prod.lhs]
                && prod.rhs.iter().all(|&s| sym_productive(&productive, s))
            {
                productive[prod.lhs] = true;
                changed = true;
            }
        }
    }
    let prod_ok = |prod: &kayo_lang_core::lang::grammar_lr::CfgProd| {
        prod.rhs.iter().all(|&s| sym_productive(&productive, s))
    };

    let mut reachable = vec![false; n_nt];
    let mut work: Vec<usize> = Vec::new();
    if let Some(start) = cfg.prods.first()
        && start.lhs < n_nt
    {
        reachable[start.lhs] = true;
        work.push(start.lhs);
    }
    while let Some(nt) = work.pop() {
        for prod in cfg.prods.iter().filter(|p| p.lhs == nt && prod_ok(p)) {
            for &sym in &prod.rhs {
                if let CfgSym::NonTerm(child) = sym
                    && child < n_nt
                    && !reachable[child]
                {
                    reachable[child] = true;
                    work.push(child);
                }
            }
        }
    }

    let mut cov = PurdomProductionCoverage::default();
    for (idx, prod) in cfg.prods.iter().enumerate() {
        if idx == 0
            || matches!(prod.action, CfgAction::Accept)
            || prod.lhs >= n_nt
            || !reachable[prod.lhs]
            || !prod_ok(prod)
        {
            continue;
        }
        cov.targets.insert(idx);
        if fired.contains(&idx) {
            cov.covered.insert(idx);
        } else {
            cov.missing.insert(idx);
        }
    }
    cov
}

/// Constructor-keyed (`GrammarProdMeta::label`) user production catalog, kept only so the AOT
/// `kayo_lang_tables.bin` completeness-catalog section stays byte-identical.
#[cfg(test)]
#[must_use]
pub(crate) fn legacy_ctor_production_labels(g: &CoreGrammar) -> Vec<String> {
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

/// Maps each production coverage key (`CfgProd::label`) to its AST constructor label
/// (`Enum::Variant`) when the production builds one.
#[must_use]
pub(crate) fn production_ctor_map(rt: &CompiledGrammarRuntime) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (idx, meta) in rt.prod_meta.iter().enumerate() {
        if let Some(ctor) = &meta.ctor {
            let key = production_coverage_key(rt, idx);
            if !key.is_empty() {
                out.insert(key, ctor.clone());
            }
        }
    }
    out
}

/// Maps each production coverage key of `g` to its AST constructor label (`Enum::Variant`).
#[must_use]
pub fn grammar_production_ctor_map(g: &CoreGrammar) -> BTreeMap<String, String> {
    let rt = g.runtime_cache.runtime(g);
    production_ctor_map(&rt)
}

/// Enumerates multi-character token merge hazards in `rt` that can genuinely be formed during
/// formatting under `policy`: comment openers (`//`, `/*`, ...) and multi-character literals
/// whose prefix/suffix split corresponds to two terminals that can appear adjacent in the
/// LALR(1) automaton AND can be emitted without an intervening space under `policy` (excluding
/// nested-generic `>` `>` closers).
#[must_use]
pub(crate) fn formable_merge_hazards_for_policy(
    rt: &CompiledGrammarRuntime,
    policy: &CompiledFormatPolicy,
) -> Vec<String> {
    let mut lit_tids: Vec<(usize, &str)> = Vec::new();
    let mut all_lits: BTreeSet<&str> = BTreeSet::new();
    for (tid, term) in rt.table.cfg.terms.iter().enumerate() {
        if let CfgTerm::Lit(lit) = term {
            lit_tids.push((tid, lit.as_str()));
            all_lits.insert(lit.as_str());
        }
    }
    let num_states = rt.table.actions.len();
    let can_follow = |tid_a: usize, tid_b: usize| -> bool {
        for state in 0..num_states {
            if let kayo_lang_core::lang::cst_runtime::PackedAction::Shift(next_state) =
                rt.action(state, tid_a)
                && rt.action(next_state as usize, tid_b)
                    != kayo_lang_core::lang::cst_runtime::PackedAction::Error
            {
                return true;
            }
        }
        false
    };
    let mut tight_prod_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    for (prod_idx, pf) in policy.prod_info.iter().enumerate() {
        if (pf.flags & PF_TIGHT) != 0
            && let Some(prod) = rt.table.cfg.prods.get(prod_idx)
        {
            for pair in prod.rhs.windows(2) {
                if let [CfgSym::Term(a), CfgSym::Term(b)] = *pair {
                    tight_prod_pairs.insert((a, b));
                }
            }
        }
    }
    let can_be_tight = |tid_a: usize, a: &str, tid_b: usize, b: &str| -> bool {
        if let (Ok(pa), Ok(pb)) = (u16::try_from(tid_a), u16::try_from(tid_b))
            && matches!(
                policy.root_space_mode(pa, pb),
                Some(RootSpace::NoSpaceSafe | RootSpace::NoSpaceCheckMerge)
            )
        {
            return true;
        }
        if tight_prod_pairs.contains(&(tid_a, tid_b)) {
            return true;
        }
        policy.scopes.iter().any(|sc| {
            sc.raw.tight_after.contains(a)
                || sc.raw.tight_before.contains(b)
                || sc
                    .raw
                    .tight_inside
                    .iter()
                    .any(|(open, close)| open == a && close == b)
        })
    };
    let is_comment_hazard = |lit: &str| -> bool {
        !all_lits.contains(lit)
            && rt.comment_skips.iter().any(|c| {
                c.dfa.longest_prefix(lit.as_bytes()).is_some()
                    || c.dfa.longest_prefix(format!("{lit}\n").as_bytes()).is_some()
                    || c.dfa.longest_prefix(format!("{lit}*/").as_bytes()).is_some()
            })
    };
    rt.merge_hazards
        .iter()
        .filter(|lit| {
            if lit.len() < 2
                || lit
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return false;
            }
            if is_comment_hazard(lit) {
                return true;
            }
            for &(tid_a, a) in &lit_tids {
                if let Some(rest) = lit.strip_prefix(a)
                    && !rest.is_empty()
                {
                    for &(tid_b, b) in &lit_tids {
                        if (b.starts_with(rest) || rest.starts_with(b))
                            && !(a == ">" && b == ">")
                            && can_be_tight(tid_a, a, tid_b, b)
                            && can_follow(tid_a, tid_b)
                        {
                            return true;
                        }
                    }
                }
            }
            false
        })
        .cloned()
        .collect()
}

/// Enumerates all formable multi-character token merge hazards in `g`.
#[must_use]
pub fn grammar_formable_merge_hazards(g: &CoreGrammar) -> Vec<String> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    formable_merge_hazards_for_policy(&rt, &policy)
}

/// Enumerates all applicable [`FmtTriviaShape`] obligations for `g`, excluding comment-dependent
/// shapes when `g` declares no comment `#[skip]` tokens (e.g. `CoreDump` / JSON).
#[must_use]
fn shape_supported_by_lexer(
    sh: FmtTriviaShape,
    has_line_comments: bool,
    has_block_comments: bool,
    has_close_brace: bool,
) -> bool {
    match sh {
        FmtTriviaShape::OwnLineComment | FmtTriviaShape::TrailingLineComment => has_line_comments,
        FmtTriviaShape::InlineBlockComment
        | FmtTriviaShape::NewlineBlockComment
        | FmtTriviaShape::MultiLineBlockComment => has_block_comments,
        FmtTriviaShape::FmtOffOwnLine
        | FmtTriviaShape::FmtOffTrailing
        | FmtTriviaShape::FmtOnOwnLine
        | FmtTriviaShape::FmtOnBeforeComment
        | FmtTriviaShape::FmtOnBeforeEof
        | FmtTriviaShape::EofComment => has_line_comments || has_block_comments,
        FmtTriviaShape::FmtOnBeforeCloseBrace => {
            has_close_brace && (has_line_comments || has_block_comments)
        }
        FmtTriviaShape::BlankLine
        | FmtTriviaShape::EofBlankLine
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
    let has_close_brace = rt.table.cfg.lit_to_term.contains_key("}");
    let policy = cached_format_policy(g);
    let has_container = policy
        .prod_info
        .iter()
        .any(|pf| (pf.flags & (PF_BLOCK | PF_INLINE | PF_STEERABLE | PF_EBNF_SEP)) != 0);
    FmtTriviaShape::ALL
        .iter()
        .copied()
        .filter(|&sh| {
            if !shape_supported_by_lexer(sh, has_line_comments, has_block_comments, has_close_brace)
            {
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
    let has_close_brace = rt.table.cfg.lit_to_term.contains_key("}");
    let policy = cached_format_policy(g);
    applicable_directive_trivia_pairs(&policy.declared_keys)
        .into_iter()
        .filter(|&(_, sh)| {
            shape_supported_by_lexer(sh, has_line_comments, has_block_comments, has_close_brace)
        })
        .collect()
}

/// Enumerates `LR(1)`-reachable 2D spacing boundaries for every spacing-directive literal in `g`.
#[must_use]
pub fn grammar_lr_spacing_boundaries(g: &CoreGrammar) -> Vec<(String, String)> {
    let rt = g.runtime_cache.runtime(g);
    let policy = cached_format_policy(g);
    reachable_lr_spacing_boundaries(&rt, &policy.declared_keys)
}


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

/// Records structural 2D trivia/container coverage and token-order terminal pairs of `arena`.
///
/// The formatter never reorders tokens, so input token order is output token order. Spacing
/// *decision* coverage (root-scope `directives_hit`, `merge_hazards_hit`, and pairs involving
/// synthesized separators) is recorded by the printer at its decision sites, never from input
/// token texts.
pub(super) fn collect_arena_2d_coverage(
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
#[expect(clippy::too_many_lines, reason = "single source of truth classifying all leading and trailing FmtTriviaShape variants")]
pub fn token_trivia_shapes(
    arena: &SyntaxArena,
    tok: TokenId,
) -> (Vec<FmtTriviaShape>, Vec<FmtTriviaShape>) {
    let t = *arena.token(tok);
    let mut lead = Vec::new();
    let mut trail = Vec::new();

    let leading_slice = arena.token_leading(tok);
    let mut saw_fmt_off = false;
    let mut saw_fmt_on = false;
    let mut after_on_active = false;
    let mut saw_comment_after_on = false;
    let mut saw_any_comment = false;
    let mut saw_multiline_block = false;
    if t.has_leading_comment() || t.kind == GRAMMAR_EOF_KIND {
        for tr in leading_slice {
            if tr.is_comment() {
                saw_any_comment = true;
                let txt = arena.trivia_text(*tr);
                if tr.kind == TriviaKind::BlockComment && txt.contains('\n') {
                    saw_multiline_block = true;
                }
                let toggle = comment_toggles_fmt(txt);
                if after_on_active && toggle.is_none() {
                    saw_comment_after_on = true;
                }
                match toggle {
                    Some(true) => {
                        saw_fmt_off = true;
                        after_on_active = false;
                    }
                    Some(false) => {
                        saw_fmt_on = true;
                        after_on_active = true;
                    }
                    None => {}
                }
            }
        }
    }

    if t.kind == GRAMMAR_EOF_KIND {
        if t.has_leading_blank_line() {
            lead.push(FmtTriviaShape::EofBlankLine);
        }
        if saw_any_comment {
            lead.push(FmtTriviaShape::EofComment);
        }
        if saw_fmt_off {
            lead.push(FmtTriviaShape::FmtOffOwnLine);
        }
        if saw_fmt_on {
            lead.push(FmtTriviaShape::FmtOnOwnLine);
            lead.push(FmtTriviaShape::FmtOnBeforeEof);
            if saw_comment_after_on {
                lead.push(FmtTriviaShape::FmtOnBeforeComment);
            }
        }
        if saw_multiline_block {
            lead.push(FmtTriviaShape::MultiLineBlockComment);
        }
        return (lead, trail);
    }

    if t.has_leading_blank_line() {
        lead.push(FmtTriviaShape::BlankLine);
    }
    if t.has_leading_comment() {
        if saw_fmt_off {
            lead.push(FmtTriviaShape::FmtOffOwnLine);
        }
        if saw_fmt_on {
            lead.push(FmtTriviaShape::FmtOnOwnLine);
            if saw_comment_after_on {
                lead.push(FmtTriviaShape::FmtOnBeforeComment);
            }
            if arena.token_text(tok) == "}" {
                lead.push(FmtTriviaShape::FmtOnBeforeCloseBrace);
            }
        }
        if saw_multiline_block {
            lead.push(FmtTriviaShape::MultiLineBlockComment);
        }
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
        let mut saw_trail_multiline = false;
        for tr in arena.token_trailing(tok) {
            match tr.kind {
                TriviaKind::LineComment => saw_line = true,
                TriviaKind::BlockComment => {
                    saw_block = true;
                    if arena.trivia_text(*tr).contains('\n') {
                        saw_trail_multiline = true;
                    }
                }
                TriviaKind::Whitespace | TriviaKind::Newline => {}
            }
        }
        if saw_line {
            trail.push(FmtTriviaShape::TrailingLineComment);
        }
        if saw_block {
            trail.push(FmtTriviaShape::InlineBlockComment);
        }
        if saw_trail_multiline {
            trail.push(FmtTriviaShape::MultiLineBlockComment);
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
            for haz in &policy.merge_hazards {
                if tr_text.starts_with(haz.as_str()) {
                    cov.merge_hazards_hit.insert(haz.clone());
                }
            }
        }
    }
}


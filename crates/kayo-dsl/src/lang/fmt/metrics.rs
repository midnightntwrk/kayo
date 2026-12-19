#![forbid(unsafe_code)]
//! Exhaustive coverage, token-pair, lint-rule, and fault-injection catalogs for `kayo fmt`.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::lang::parser::cst::KayoSyntaxKind;

/// Exhaustive catalog of semantic formatting slots & trivia axes verified by `kayo hillclimb`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FmtSlot {
    /// Hex integer literal (`0x...`) preserved verbatim.
    HexLiteral,
    /// Pipeline operator (`|>`) preserved verbatim.
    PipeOp,
    /// Big integer literal preserved verbatim.
    BigIntLiteral,
    /// Multi-line delimited list steered by an explicit trailing comma.
    TrailingCommaMultiline,
    /// Multi-line delimited list steered by an explicit author newline.
    NewlineSteeredMultiline,
    /// Multi-line delimited list steered by an internal `//` line comment.
    LineCommentSteeredMultiline,
    /// Compact single-line brace literal (`new S { a: 1 }`).
    InlineBraceLit,
    /// Leading own-line comment preserved.
    LeadingComment,
    /// Same-line trailing comment preserved on its owning token.
    TrailingComment,
    /// Inline `/* ... */` block comment preserved.
    BlockCommentInline,
    /// Author blank line inside a block/list preserved (collapsed to 1).
    BlankLinePreserved,
    /// Trailing EOF comment preserved.
    EofComment,
    /// Multi-line `|>` / `&&` / `||` / `==>` chain preserved.
    ChainMultiline,
    /// Grammar rule production formatted.
    GrammarRule,
    /// Grammar separated list (`{Ty ","}+`) formatted.
    GrammarSepList,
    /// `bits![...]` macro formatted.
    BitsMacro,
    /// Generic angle group (`<T, U>`) formatted.
    GenericAngle,
    /// Nested generics (`Option<List<U8>>`) without spurious space in `>>`.
    NestedGenerics,
    /// Right-shift (`>>`) preserved without spurious space.
    ShrOp,
    /// Trailing comma normalized on a multi-line comma-separated `Block` (`struct`/`enum`/`match`/...).
    BlockTrailingComma,
    /// Verbatim passthrough region wrapped in `// kayo-fmt: off` .. `// kayo-fmt: on`.
    FmtOffRegion,
    /// Structural `smashed-line` lint triggered.
    SmashedLineLint,
}

impl FmtSlot {
    /// Exhaustive list of all [`FmtSlot`] variants.
    pub const ALL: &'static [Self] = &[
        Self::HexLiteral,
        Self::PipeOp,
        Self::BigIntLiteral,
        Self::TrailingCommaMultiline,
        Self::NewlineSteeredMultiline,
        Self::LineCommentSteeredMultiline,
        Self::InlineBraceLit,
        Self::LeadingComment,
        Self::TrailingComment,
        Self::BlockCommentInline,
        Self::BlankLinePreserved,
        Self::EofComment,
        Self::ChainMultiline,
        Self::GrammarRule,
        Self::GrammarSepList,
        Self::BitsMacro,
        Self::GenericAngle,
        Self::NestedGenerics,
        Self::ShrOp,
        Self::BlockTrailingComma,
        Self::FmtOffRegion,
        Self::SmashedLineLint,
    ];

    /// Stable coverage key name (matches `hillclimb.toml` `fmt_slot::<name>`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::HexLiteral => "hex_literal",
            Self::PipeOp => "pipe_op",
            Self::BigIntLiteral => "bigint_literal",
            Self::TrailingCommaMultiline => "trailing_comma_multiline",
            Self::NewlineSteeredMultiline => "newline_steered_multiline",
            Self::LineCommentSteeredMultiline => "line_comment_steered_multiline",
            Self::InlineBraceLit => "inline_brace_lit",
            Self::LeadingComment => "leading_comment",
            Self::TrailingComment => "trailing_comment",
            Self::BlockCommentInline => "block_comment_inline",
            Self::BlankLinePreserved => "blank_line_preserved",
            Self::EofComment => "eof_comment",
            Self::ChainMultiline => "chain_multiline",
            Self::GrammarRule => "grammar_rule",
            Self::GrammarSepList => "grammar_sep_list",
            Self::BitsMacro => "bits_macro",
            Self::GenericAngle => "generic_angle",
            Self::NestedGenerics => "nested_generics",
            Self::ShrOp => "shr_op",
            Self::BlockTrailingComma => "block_trailing_comma",
            Self::FmtOffRegion => "fmt_off_region",
            Self::SmashedLineLint => "smashed_line_lint",
        }
    }
}

/// Exhaustive catalog of canonical adjacent token-boundary spacing classes verified by
/// `kayo hillclimb` (`fmt_pair::<name>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FmtTokenPair {
    /// Callee / constructor tight open paren (`f(x)`, `Some(v)`).
    IdentLParen,
    /// Spaced open paren after keyword or operator (`if (x)`, `a + (b)`).
    SpacedLParen,
    /// Binary operator spaced on both sides (`a + b`).
    BinaryOp,
    /// Unary prefix operator tight (`!x`, `-1`).
    UnaryOp,
    /// Member field/method access tight (`x.y`).
    MemberDot,
    /// Quantifier header dot spaced after (`forall x: Int. e`).
    QuantifierDot,
    /// Path separator tight (`M::V`).
    PathSep,
    /// Type / field colon tight before, spaced after (`x: U8`).
    TypeColon,
    /// Grammar binding colon tight around (`e:Expr`).
    GrammarBindColon,
    /// Bitfield colon tight around (`bits![x:8]`).
    BitsColon,
    /// Attribute tight `#` + `[` (`#[skip]`).
    AttrHashBracket,
    /// Generic open `<` tight (`Option<T>`).
    GenericOpen,
    /// Generic close `>` tight before (`Option<T>`).
    GenericClose,
    /// Nested generic close `>>` tight (`Option<List<U8>>`).
    NestedGenericClose,
    /// Right-shift `>>` tight (`a >> 1`).
    ShrAdjacentGt,
    /// Lambda delimiter `|x|` tight inside.
    LambdaPipe,
    /// Postfix try `?` tight before (`e?`).
    TryQuestion,
    /// Spread `..` tight before target (`..env`).
    SpreadDotDot,
    /// Grammar postfix repeat tight before (`Item*`, `Stmt+`, `Opt?`).
    PostfixRepeat,
    /// Comma tight before, spaced after (`a, b`).
    CommaSpacing,
    /// Semicolon tight before (`let x = 1;`).
    SemiTightBefore,
    /// Empty delimiter pair (`()`, `[]`, `{}`).
    EmptyDelims,
}

impl FmtTokenPair {
    /// Exhaustive list of all [`FmtTokenPair`] spacing boundary classes.
    pub const ALL: &'static [Self] = &[
        Self::IdentLParen,
        Self::SpacedLParen,
        Self::BinaryOp,
        Self::UnaryOp,
        Self::MemberDot,
        Self::QuantifierDot,
        Self::PathSep,
        Self::TypeColon,
        Self::GrammarBindColon,
        Self::BitsColon,
        Self::AttrHashBracket,
        Self::GenericOpen,
        Self::GenericClose,
        Self::NestedGenericClose,
        Self::ShrAdjacentGt,
        Self::LambdaPipe,
        Self::TryQuestion,
        Self::SpreadDotDot,
        Self::PostfixRepeat,
        Self::CommaSpacing,
        Self::SemiTightBefore,
        Self::EmptyDelims,
    ];

    /// Stable coverage key name (`fmt_pair::<name>`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::IdentLParen => "ident_lparen",
            Self::SpacedLParen => "spaced_lparen",
            Self::BinaryOp => "binary_op",
            Self::UnaryOp => "unary_op",
            Self::MemberDot => "member_dot",
            Self::QuantifierDot => "quantifier_dot",
            Self::PathSep => "path_sep",
            Self::TypeColon => "type_colon",
            Self::GrammarBindColon => "grammar_bind_colon",
            Self::BitsColon => "bits_colon",
            Self::AttrHashBracket => "attr_hash_bracket",
            Self::GenericOpen => "generic_open",
            Self::GenericClose => "generic_close",
            Self::NestedGenericClose => "nested_generic_close",
            Self::ShrAdjacentGt => "shr_adjacent_gt",
            Self::LambdaPipe => "lambda_pipe",
            Self::TryQuestion => "try_question",
            Self::SpreadDotDot => "spread_dot_dot",
            Self::PostfixRepeat => "postfix_repeat",
            Self::CommaSpacing => "comma_spacing",
            Self::SemiTightBefore => "semi_tight_before",
            Self::EmptyDelims => "empty_delims",
        }
    }
}

/// Exhaustive catalog of structural lint rules emitted alongside formatting.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LintRule {
    /// Single-line delimited list with `>= 4` items and `> 140` chars (ignoring giant atoms).
    SmashedLine,
}

impl LintRule {
    /// Exhaustive list of all active [`LintRule`] variants.
    pub const ALL: &'static [Self] = &[Self::SmashedLine];

    /// Stable lint code (`smashed-line`).
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::SmashedLine => "smashed-line",
        }
    }
}

/// Deliberate formatter fault injections used by `kayo hillclimb` (`require_fmt_completeness`)
/// to prove `corpus/fmt/` + the 5-part CST oracle kills 100% of formatting regressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FmtMutantKind {
    /// Omit canonical trailing comma on multi-line delimited lists.
    DropDelimTrailingComma,
    /// Omit canonical trailing comma on multi-line comma-separated `Block`s (`struct`/`enum`/`match`).
    DropBlockTrailingComma,
    /// Smash multi-line `BraceLit` back onto a single line (destroying author steering).
    CollapseMultilineBraceLit,
    /// Ignore `//` line comments when deciding whether a delimited list expands multi-line.
    IgnoreLineCommentSteering,
    /// Convert `0x...` hex literals to decimal (violating raw token-spelling fidelity).
    BreakHexLiteral,
    /// Insert a spurious space between adjacent `>` `>` tokens (`>>` / nested generics).
    BreakAdjacentGtGt,
    /// Drop blank lines between top-level declarations.
    DropTopLevelBlankLine,
    /// Omit the required space after a quantifier `.` (`forall x: Int. e`).
    BreakQuantifierDotSpace,
    /// Insert spurious spaces inside lambda `|x|` delimiters.
    BreakLambdaPipeSpacing,
    /// Ignore `// kayo-fmt: off` .. `// kayo-fmt: on` verbatim regions.
    IgnoreFmtOff,
    /// Drop same-line trailing comments (violating comment fidelity).
    DropTrailingComment,
    /// Omit spaces around binary operators.
    DropBinaryOpSpace,
}

impl FmtMutantKind {
    /// Exhaustive list of all formatter mutants.
    pub const ALL: &'static [Self] = &[
        Self::DropDelimTrailingComma,
        Self::DropBlockTrailingComma,
        Self::CollapseMultilineBraceLit,
        Self::IgnoreLineCommentSteering,
        Self::BreakHexLiteral,
        Self::BreakAdjacentGtGt,
        Self::DropTopLevelBlankLine,
        Self::BreakQuantifierDotSpace,
        Self::BreakLambdaPipeSpacing,
        Self::IgnoreFmtOff,
        Self::DropTrailingComment,
        Self::DropBinaryOpSpace,
    ];

    /// Stable mutant identifier for `hillclimb` reports.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::DropDelimTrailingComma => "fmt-mut::drop-delim-trailing-comma",
            Self::DropBlockTrailingComma => "fmt-mut::drop-block-trailing-comma",
            Self::CollapseMultilineBraceLit => "fmt-mut::collapse-multiline-brace-lit",
            Self::IgnoreLineCommentSteering => "fmt-mut::ignore-line-comment-steering",
            Self::BreakHexLiteral => "fmt-mut::break-hex-literal",
            Self::BreakAdjacentGtGt => "fmt-mut::break-adjacent-gt-gt",
            Self::DropTopLevelBlankLine => "fmt-mut::drop-top-level-blank-line",
            Self::BreakQuantifierDotSpace => "fmt-mut::break-quantifier-dot-space",
            Self::BreakLambdaPipeSpacing => "fmt-mut::break-lambda-pipe-spacing",
            Self::IgnoreFmtOff => "fmt-mut::ignore-fmt-off",
            Self::DropTrailingComment => "fmt-mut::drop-trailing-comment",
            Self::DropBinaryOpSpace => "fmt-mut::drop-binary-op-space",
        }
    }
}

/// Structural CST, trivia-slot, token-pair, and lint coverage hits (fed into `kayo hillclimb`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FmtCoverage {
    /// Hit counts per [`KayoSyntaxKind`] interior node formatted.
    pub node_kinds: BTreeMap<String, usize>,
    /// Hit counts per semantic formatting slot / axis ([`FmtSlot`]).
    pub slots: BTreeMap<String, usize>,
    /// Hit counts per adjacent token-boundary spacing class ([`FmtTokenPair`]).
    #[serde(default)]
    pub token_pairs: BTreeMap<String, usize>,
    /// Hit counts per structural lint rule ([`LintRule`]).
    #[serde(default)]
    pub lint_rules: BTreeMap<String, usize>,
}

impl FmtCoverage {
    /// Merges another [`FmtCoverage`] tally into `self`.
    pub fn merge(&mut self, other: &Self) {
        for (k, v) in &other.node_kinds {
            *self.node_kinds.entry(k.clone()).or_insert(0) += *v;
        }
        for (k, v) in &other.slots {
            *self.slots.entry(k.clone()).or_insert(0) += *v;
        }
        for (k, v) in &other.token_pairs {
            *self.token_pairs.entry(k.clone()).or_insert(0) += *v;
        }
        for (k, v) in &other.lint_rules {
            *self.lint_rules.entry(k.clone()).or_insert(0) += *v;
        }
    }

    pub(crate) fn hit_lint(&mut self, rule: LintRule) {
        *self.lint_rules.entry(rule.code().to_owned()).or_insert(0) += 1;
    }

    pub(crate) fn hit_slot(&mut self, slot: FmtSlot) {
        *self.slots.entry(slot.name().to_owned()).or_insert(0) += 1;
    }
}

/// Stack-allocated zero-allocation coverage accumulator converted to [`FmtCoverage`] only when
/// coverage collection is enabled (`Wave A` perf optimization).
pub(crate) struct FastCoverage {
    enabled: bool,
    nodes: [usize; 64],
    slots: [usize; 32],
    pairs: [usize; 32],
}

impl FastCoverage {
    pub(crate) const fn new(enabled: bool) -> Self {
        Self {
            enabled,
            nodes: [0; 64],
            slots: [0; 32],
            pairs: [0; 32],
        }
    }

    #[inline]
    pub(crate) fn hit_node(&mut self, kind: KayoSyntaxKind) {
        if !self.enabled {
            return;
        }
        let idx = kind as usize;
        if let Some(cell) = self.nodes.get_mut(idx) {
            *cell += 1;
        }
    }

    #[inline]
    pub(crate) fn hit_slot(&mut self, slot: FmtSlot) {
        if !self.enabled {
            return;
        }
        let idx = slot as usize;
        if let Some(cell) = self.slots.get_mut(idx) {
            *cell += 1;
        }
    }

    #[inline]
    pub(crate) fn hit_pair(&mut self, pair: FmtTokenPair) {
        if !self.enabled {
            return;
        }
        let idx = pair as usize;
        if let Some(cell) = self.pairs.get_mut(idx) {
            *cell += 1;
        }
    }

    pub(crate) fn into_coverage(self) -> FmtCoverage {
        let mut cov = FmtCoverage::default();
        if !self.enabled {
            return cov;
        }
        for &kind in KayoSyntaxKind::ALL_INTERIOR {
            let count = self.nodes.get(kind as usize).copied().unwrap_or(0);
            if count > 0 {
                cov.node_kinds.insert(kind.name().to_owned(), count);
            }
        }
        for &slot in FmtSlot::ALL {
            let count = self.slots.get(slot as usize).copied().unwrap_or(0);
            if count > 0 {
                cov.slots.insert(slot.name().to_owned(), count);
            }
        }
        for &pair in FmtTokenPair::ALL {
            let count = self.pairs.get(pair as usize).copied().unwrap_or(0);
            if count > 0 {
                cov.token_pairs.insert(pair.name().to_owned(), count);
            }
        }
        cov
    }
}

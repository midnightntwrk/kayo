#![forbid(unsafe_code)]
//! Deterministic, self-checking CST-native source formatter and anti-smashing lint for `kayo-lang`.
//!
//! Formats `.kayo` files directly over the unified lossless Green/Red CST ([`parse_cst`]) using
//! `zig fmt`-style non-destructive steerable layout (zero `max_width` reflow solver):
//! - Raw token slices (`0xA5`, `|>`, string escapes, bigint literals, parens) are emitted verbatim.
//! - Roslyn/Biome token-attached trivia keeps leading and same-line trailing comments anchored to
//!   their owning tokens without teleportation.
//! - Delimited lists (`BraceLit`, `ParenGroup`, `BracketGroup`, `ImportList`) expand to multi-line
//!   with canonical trailing commas whenever `has_trailing_comma || has_newline || has_line_comment`,
//!   and stay compact single-line otherwise.
//! - Verifies five native invariants before returning modified output (with an $O(1)$ fast path
//!   when already canonical):
//!   1. Formatted output re-parses cleanly with zero errors.
//!   2. Non-trivia token spelling is preserved verbatim (allowing only canonical trailing `,` on
//!      steered multi-line delimited lists).
//!   3. Exact comment text sequence AND `(Leading | Trailing)` attachment slots are preserved.
//!   4. [`canon_surface`] AST digest matches bit-for-bit.
//!   5. Formatting is idempotent (`format_cst(after) == formatted`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::lang::hash::canon_surface;
use crate::lang::parser::cst::{KayoSyntaxKind, parse_cst};
use crate::lang::span::{LangError, Span};
use crate::lang::syntax_tree::{
    GreenElement, GreenNode, GreenToken, RedNode, offset_to_line_col,
};
use crate::lang::trivia::TriviaKind;

/// Version tag hashed into [`fmt_policy_blake3`] so CAS `--check` entries automatically
/// invalidate whenever canonical formatting policy evolves.
pub const FMT_POLICY_VERSION: &str = "kayo-fmt:cst:v2";

/// Options controlling [`format_source_with_options`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FormatOptions {
    /// Spaces per indentation level (default `4`).
    pub indent_width: usize,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self { indent_width: 4 }
    }
}

/// Computes the deterministic BLAKE3 digest of the active `kayo fmt` policy & options
/// (used for `O(1)` CAS-accelerated `kayo fmt --check`).
#[must_use]
pub fn fmt_policy_blake3(options: FormatOptions) -> String {
    let mut h = blake3::Hasher::new();
    h.update(FMT_POLICY_VERSION.as_bytes());
    h.update(b"\0indent=");
    h.update(&options.indent_width.to_le_bytes());
    h.finalize().to_hex().to_string()
}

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

/// Errors returned by [`format_source`] and [`format_source_with_options`].
#[derive(Debug, Error)]
pub enum FormatError {
    /// Input failed to lex or parse.
    #[error("input parse error: {0}")]
    InputParse(#[from] LangError),
    /// Formatted output failed to re-parse (internal formatter bug; file is never overwritten).
    #[error("formatter self-check failed: formatted output did not re-parse: {0}")]
    ReparseFailed(String),
    /// Formatted output altered non-trivia token spelling (e.g. hex literal or `|>` erasure).
    #[error("formatter self-check failed: token spelling drifted ({detail})")]
    TokenSpellingMismatch {
        /// First differing token diagnostic.
        detail: String,
    },
    /// Formatted output changed the canonical surface AST digest.
    #[error("formatter self-check failed: canon_surface digest drifted ({before} != {after})")]
    AstDigestMismatch {
        /// Original surface digest.
        before: String,
        /// Formatted surface digest.
        after: String,
    },
    /// Formatted output dropped, duplicated, reordered, or teleported comments across slots.
    #[error("formatter self-check failed: comment attachment changed ({detail})")]
    CommentMismatch {
        /// Comment divergence diagnostic.
        detail: String,
    },
    /// A second pass over the formatted output did not produce identical bytes.
    #[error("formatter self-check failed: output is not idempotent on second pass ({detail})")]
    NotIdempotent {
        /// First differing line diagnostic.
        detail: String,
    },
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

    fn hit_node(&mut self, kind: KayoSyntaxKind) {
        *self.node_kinds.entry(kind.name().to_owned()).or_insert(0) += 1;
    }

    fn hit_slot(&mut self, slot: FmtSlot) {
        *self.slots.entry(slot.name().to_owned()).or_insert(0) += 1;
    }

    fn hit_pair(&mut self, pair: FmtTokenPair) {
        *self.token_pairs.entry(pair.name().to_owned()).or_insert(0) += 1;
    }

    fn hit_lint(&mut self, rule: LintRule) {
        *self.lint_rules.entry(rule.code().to_owned()).or_insert(0) += 1;
    }
}

/// Detailed formatting output including coverage counters and structural anti-smashing lints.
#[derive(Debug, Clone)]
pub struct FormatDetailed {
    /// Canonical formatted source text.
    pub formatted: String,
    /// `true` if `formatted == input` (already canonical fixed point).
    pub unchanged: bool,
    /// CST node & trivia-slot coverage recorded during formatting.
    pub coverage: FmtCoverage,
    /// Structural anti-smashing lint warnings over the formatted CST.
    pub lints: Vec<SmashedLineLint>,
}

/// Non-blocking structural anti-smashing lint warning (`smashed-line`).
///
/// Fires only on breakable constructs crammed onto a single long line (ignoring indivisible atoms
/// such as `U256`/bigint literals, string/regex literals, imports, and comments).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SmashedLineLint {
    /// Start byte offset of the crammed construct.
    pub start: usize,
    /// End byte offset of the crammed construct.
    pub end: usize,
    /// 1-based start line.
    pub line: u32,
    /// 1-based start column.
    pub col: u32,
    /// Construct kind (`BraceLit`, `ParenGroup`, `BracketGroup`).
    pub kind: String,
    /// Number of comma-separated elements.
    pub item_count: usize,
    /// Single-line character width of the construct.
    pub width: usize,
    /// Human-readable actionable hint.
    pub message: String,
}

impl SmashedLineLint {
    /// Returns the source [`Span`] of this lint.
    #[must_use]
    pub const fn span(&self) -> Span {
        Span::new(self.start, self.end, self.line, self.col)
    }
}

/// Formats a `.kayo` source string using default [`FormatOptions`] and verifies all five CST
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source(src: &str) -> Result<String, FormatError> {
    format_source_with_options(src, FormatOptions::default())
}

/// Formats a `.kayo` source string with explicit [`FormatOptions`] and verifies all five CST
/// preservation and idempotence invariants before returning.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_with_options(
    src: &str,
    options: FormatOptions,
) -> Result<String, FormatError> {
    format_source_detailed(src, options).map(|d| d.formatted)
}

/// Formats a `.kayo` source string, returning the formatted text together with [`FmtCoverage`]
/// and [`SmashedLineLint`] diagnostics after verifying all five self-check invariants.
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if any self-check invariant fails.
pub fn format_source_detailed(
    src: &str,
    options: FormatOptions,
) -> Result<FormatDetailed, FormatError> {
    let before = parse_cst(src);
    if !before.is_ok() {
        let err = before
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    }
    let Some(program_before) = before.program else {
        return Err(FormatError::InputParse(LangError::parse(
            Span::new(0, 0, 1, 1),
            "parse failed",
        )));
    };

    let (formatted, mut coverage) = format_cst_once(&before.root, options, None, false);

    // O(1) fast path: when formatting is already a byte-for-byte fixed point, all 5 invariants
    // (re-parse, token spelling, comment attachment, canon_surface, idempotence) hold trivially
    // without re-lexing or re-parsing!
    if formatted == src {
        let lints = lint_smashed_lines(&formatted, &before.root);
        if !lints.is_empty() {
            coverage.hit_slot(FmtSlot::SmashedLineLint);
            coverage.hit_lint(LintRule::SmashedLine);
        }
        return Ok(FormatDetailed {
            formatted,
            unchanged: true,
            coverage,
            lints,
        });
    }

    let after = parse_cst(&formatted);
    if !after.is_ok() {
        let msg = after
            .errors
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), ToString::to_string);
        return Err(FormatError::ReparseFailed(msg));
    }
    let Some(program_after) = after.program else {
        return Err(FormatError::ReparseFailed(
            "missing AST after re-parse".to_owned(),
        ));
    };

    // Invariant 2: non-trivia token spelling fidelity (allowing only canonical trailing `,` before
    // closing `}` / `)` / `]`).
    if let Err(detail) = check_token_spelling_fidelity(&before.root, &after.root) {
        return Err(FormatError::TokenSpellingMismatch { detail });
    }

    // Invariant 3: exact comment text AND (Leading | Trailing) attachment slot order.
    if let Err(detail) = check_comment_attachment_fidelity(&before.root, &after.root) {
        return Err(FormatError::CommentMismatch { detail });
    }

    // Invariant 4: canonical surface AST digest equality.
    let digest_before = canon_surface(&program_before);
    let digest_after = canon_surface(&program_after);
    if digest_before != digest_after {
        return Err(FormatError::AstDigestMismatch {
            before: digest_before.to_string(),
            after: digest_after.to_string(),
        });
    }

    // Invariant 5: strict idempotence on pass 2.
    let (second, _) = format_cst_once(&after.root, options, None, false);
    if second != formatted {
        let mut detail = format!("len {} vs {}", formatted.len(), second.len());
        for (idx, (a, b)) in formatted.lines().zip(second.lines()).enumerate() {
            if a != b {
                detail = format!("line {}: `{a}` vs `{b}`", idx + 1);
                break;
            }
        }
        return Err(FormatError::NotIdempotent { detail });
    }

    let lints = lint_smashed_lines(&formatted, &after.root);
    if !lints.is_empty() {
        coverage.hit_slot(FmtSlot::SmashedLineLint);
        coverage.hit_lint(LintRule::SmashedLine);
    }

    Ok(FormatDetailed {
        formatted,
        unchanged: false,
        coverage,
        lints,
    })
}

/// Result of resilient formatting over a potentially broken `.kayo` file (`FMT-4`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResilientFormatResult {
    /// Formatted source text with healthy declarations formatted and error subtrees preserved verbatim.
    pub formatted: String,
    /// `true` if the input contained parse errors.
    pub had_errors: bool,
    /// Number of `SyntaxKind::Error` subtrees passed through verbatim.
    pub preserved_error_nodes: usize,
}

/// Formats a `.kayo` source string even when syntax errors are present (Ruff/Biome style):
/// healthy sibling declarations are formatted normally while any `Error` subtree is emitted
/// verbatim so mid-edit LSP formatting never corrupts or rejects the whole file.
#[must_use]
pub fn format_source_resilient(src: &str, options: FormatOptions) -> ResilientFormatResult {
    let parsed = parse_cst(src);
    if parsed.is_ok() {
        return match format_source_with_options(src, options) {
            Ok(formatted) => ResilientFormatResult {
                formatted,
                had_errors: false,
                preserved_error_nodes: 0,
            },
            Err(_) => ResilientFormatResult {
                formatted: src.to_owned(),
                had_errors: false,
                preserved_error_nodes: 0,
            },
        };
    }
    let error_nodes = count_error_nodes(&parsed.root);
    let (formatted, _) = format_cst_once(&parsed.root, options, None, true);
    ResilientFormatResult {
        formatted,
        had_errors: true,
        preserved_error_nodes: error_nodes,
    }
}

/// Formats only the top-level declaration(s) intersecting `[start_byte, end_byte]` (`FMT-4`),
/// returning `Ok(Some((edit_start, edit_end, replacement)))` when changes are needed or
/// `Ok(None)` when the range is already formatted.
///
/// # Errors
/// Returns [`FormatError`] only if formatting fails on a valid range.
pub fn format_range(
    src: &str,
    start_byte: usize,
    end_byte: usize,
    options: FormatOptions,
) -> Result<Option<(usize, usize, String)>, FormatError> {
    let clamped_start = start_byte.min(src.len());
    let clamped_end = end_byte.max(clamped_start).min(src.len());
    let parsed = parse_cst(src);
    let red = RedNode::new_root(Arc::clone(&parsed.root));

    let mut overlapping: Vec<(usize, usize, Arc<GreenNode>)> = Vec::new();
    for child in red.child_nodes() {
        let (cs, ce) = child.full_range();
        if ce > clamped_start && cs <= clamped_end {
            overlapping.push((cs, ce, Arc::clone(&child.green)));
        }
    }
    if overlapping.is_empty() {
        return Ok(None);
    }

    let edit_start = overlapping.first().map_or(0, |(s, _, _)| *s);
    let edit_end = overlapping.last().map_or(src.len(), |(_, e, _)| *e);
    let original_slice = &src[edit_start..edit_end];

    let mut replacement = String::new();
    for (idx, (_, _, node)) in overlapping.iter().enumerate() {
        if idx > 0 {
            let prev_kind = KayoSyntaxKind::from_syntax_kind(overlapping[idx - 1].2.kind);
            let cur_kind = KayoSyntaxKind::from_syntax_kind(node.kind);
            if prev_kind == Some(KayoSyntaxKind::ImportDecl)
                && cur_kind == Some(KayoSyntaxKind::ImportDecl)
            {
                if !replacement.ends_with('\n') {
                    replacement.push('\n');
                }
            } else {
                if !replacement.ends_with('\n') {
                    replacement.push('\n');
                }
                if !replacement.ends_with("\n\n") {
                    replacement.push('\n');
                }
            }
        }
        if contains_error_node(node) {
            node.write_full_text(&mut replacement);
        } else {
            let mut single = CstFormatter::new(node.text_len + 32, options, None, false);
            single.fmt_node(node, SpaceCtx::Normal, false);
            if !single.out.ends_with('\n') {
                single.out.push('\n');
            }
            replacement.push_str(&single.out);
        }
    }
    // Preserve exact leading blank lines before the first selected declaration.
    let leading_ws_len = original_slice
        .bytes()
        .take_while(|b| matches!(b, b'\n' | b'\r'))
        .count();
    let final_replacement = if leading_ws_len > 0 && !replacement.starts_with(&original_slice[..leading_ws_len]) {
        format!("{}{}", &original_slice[..leading_ws_len], replacement.trim_start_matches(['\n', '\r']))
    } else {
        replacement
    };
    let final_trimmed = if original_slice.ends_with('\n') {
        final_replacement
    } else {
        final_replacement.trim_end_matches('\n').to_owned()
    };

    if final_trimmed == original_slice {
        Ok(None)
    } else {
        Ok(Some((edit_start, edit_end, final_trimmed)))
    }
}

/// Runs the formatter with a deliberate [`FmtMutantKind`] fault injected (used by `kayo hillclimb`
/// formatter mutation killing to verify `corpus/fmt/` + the 5-part CST oracle kills every regression).
///
/// # Errors
/// Returns [`FormatError`] if `src` fails to parse or if the mutated formatter triggers one of the
/// 5 self-check invariants (which counts as a killed mutant!).
pub fn format_source_with_mutant(
    src: &str,
    options: FormatOptions,
    mutant: FmtMutantKind,
) -> Result<String, FormatError> {
    let before = parse_cst(src);
    if !before.is_ok() {
        let err = before
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    }
    let Some(program_before) = before.program else {
        return Err(FormatError::InputParse(LangError::parse(
            Span::new(0, 0, 1, 1),
            "parse failed",
        )));
    };
    let (formatted, _) = format_cst_once(&before.root, options, Some(mutant), false);
    let after = parse_cst(&formatted);
    if !after.is_ok() {
        let msg = after
            .errors
            .first()
            .map_or_else(|| "unknown re-parse error".to_owned(), ToString::to_string);
        return Err(FormatError::ReparseFailed(msg));
    }
    let Some(program_after) = after.program else {
        return Err(FormatError::ReparseFailed(
            "missing AST after re-parse".to_owned(),
        ));
    };
    if let Err(detail) = check_token_spelling_fidelity(&before.root, &after.root) {
        return Err(FormatError::TokenSpellingMismatch { detail });
    }
    if let Err(detail) = check_comment_attachment_fidelity(&before.root, &after.root) {
        return Err(FormatError::CommentMismatch { detail });
    }
    let digest_before = canon_surface(&program_before);
    let digest_after = canon_surface(&program_after);
    if digest_before != digest_after {
        return Err(FormatError::AstDigestMismatch {
            before: digest_before.to_string(),
            after: digest_after.to_string(),
        });
    }
    let (second, _) = format_cst_once(&after.root, options, Some(mutant), false);
    if second != formatted {
        return Err(FormatError::NotIdempotent {
            detail: "mutated formatter was not idempotent".to_owned(),
        });
    }
    Ok(formatted)
}

/// Compiler-verified cleanup (`FMT-8`): expands every [`SmashedLineLint`] single-line delimited
/// list into multi-line canonical layout by inserting a steering trailing comma and verifying both
/// `canon_surface` and `world1_digest` (when single-file compilable) remain bit-identical.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic digest drift.
pub fn expand_smashed_lines(
    src: &str,
    options: FormatOptions,
) -> Result<(String, usize), FormatError> {
    let initial = format_source_detailed(src, options)?;
    if initial.lints.is_empty() {
        return Ok((initial.formatted, 0));
    }
    let mut edited = initial.formatted.clone();
    let mut spans: Vec<(usize, usize)> = initial.lints.iter().map(|l| (l.start, l.end)).collect();
    spans.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut expanded = 0usize;
    for (s, e) in spans {
        if e > s + 1 && e <= edited.len() {
            // Insert `,` directly before the closing delimiter (`}`, `)`, `]`).
            let close_idx = e - 1;
            if matches!(edited.as_bytes()[close_idx], b'}' | b')' | b']') {
                let before_close = edited[s..close_idx].trim_end();
                if !before_close.ends_with(',') {
                    let insert_pos = s + before_close.len();
                    edited.insert(insert_pos, ',');
                    expanded += 1;
                }
            }
        }
    }
    let formatted = format_source_with_options(&edited, options)?;
    verify_world1_invariance(&initial.formatted, &formatted)?;
    Ok((formatted, expanded))
}

/// Compiler-verified cleanup (`FMT-8`): sorts contiguous runs of top-level `import` declarations
/// alphabetically by module path (and sorts identifiers inside `import m::{b, a};` when free of
/// interior comments), then verifies `world1_digest` invariance when single-file compilable.
///
/// # Errors
/// Returns [`FormatError`] on parse failure or semantic digest drift.
pub fn sort_imports(src: &str, options: FormatOptions) -> Result<(String, bool), FormatError> {
    let parsed = parse_cst(src);
    if !parsed.is_ok() {
        let err = parsed
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| LangError::parse(Span::new(0, 0, 1, 1), "parse failed"));
        return Err(FormatError::InputParse(err));
    }
    let mut out = String::with_capacity(src.len() + 32);
    let children = &parsed.root.children;
    let mut i = 0usize;
    let mut changed = false;

    while i < children.len() {
        let is_import = matches!(
            &children[i],
            GreenElement::Node(n)
                if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::ImportDecl)
        );
        if !is_import {
            write_element_verbatim(&mut out, &children[i]);
            i += 1;
            continue;
        }
        let run_start = i;
        while i < children.len()
            && matches!(
                &children[i],
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::ImportDecl)
            )
        {
            i += 1;
        }
        let mut entries: Vec<(String, String)> = Vec::with_capacity(i - run_start);
        for el in &children[run_start..i] {
            if let GreenElement::Node(n) = el {
                let raw = n.full_text();
                let (key, sorted_text) = sort_single_import_node(n, &raw);
                if sorted_text != raw {
                    changed = true;
                }
                entries.push((key, sorted_text));
            }
        }
        let orig_keys: Vec<String> = entries.iter().map(|(k, _)| k.clone()).collect();
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let new_keys: Vec<String> = entries.iter().map(|(k, _)| k.clone()).collect();
        if orig_keys != new_keys {
            changed = true;
        }
        for (_, text) in entries {
            out.push_str(&text);
        }
    }

    let formatted = format_source_with_options(&out, options)?;
    if changed {
        verify_world1_invariance(src, &formatted)?;
    }
    let did_change = changed || formatted != src;
    Ok((formatted, did_change))
}

fn sort_single_import_node(node: &GreenNode, raw: &str) -> (String, String) {
    let toks = node.tokens();
    // Extract module path key (all tokens between `import` and `::` or `{`).
    let mut key = String::new();
    let mut saw_import = false;
    for t in &toks {
        if !saw_import {
            if &*t.text == "import" {
                saw_import = true;
            }
            continue;
        }
        if matches!(&*t.text, "{" | ";") {
            break;
        }
        key.push_str(&t.text);
    }

    // Sort identifiers inside `ImportList` (`{b, a}`) when comment-free.
    let mut rebuilt = String::with_capacity(raw.len());
    for el in &node.children {
        match el {
            GreenElement::Node(n)
                if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::ImportList)
                    && !node_has_comments(n) =>
            {
                let mut names: Vec<String> = n
                    .tokens()
                    .iter()
                    .filter(|t| {
                        KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokIdent)
                    })
                    .map(|t| t.text.to_string())
                    .collect();
                if names.len() > 1 {
                    names.sort();
                    rebuilt.push('{');
                    rebuilt.push_str(&names.join(", "));
                    rebuilt.push('}');
                } else {
                    n.write_full_text(&mut rebuilt);
                }
            }
            _ => write_element_verbatim(&mut rebuilt, el),
        }
    }
    (key, rebuilt)
}

fn verify_world1_invariance(before_src: &str, after_src: &str) -> Result<(), FormatError> {
    if let (Ok(c_before), Ok(c_after)) = (
        crate::lang::elaborate_spec(before_src),
        crate::lang::elaborate_spec(after_src),
    ) {
        let d_before = crate::lang::core_hash::compute_digest_table(&c_before).world1_digest;
        let d_after = crate::lang::core_hash::compute_digest_table(&c_after).world1_digest;
        if d_before != d_after {
            return Err(FormatError::AstDigestMismatch {
                before: d_before.to_string(),
                after: d_after.to_string(),
            });
        }
    }
    Ok(())
}

/// Checks that non-trivia raw token slices are identical between `before` and `after`, permitting
/// only canonical trailing-comma insertion/removal directly before a closing delimiter (`}`, `)`, `]`).
fn check_token_spelling_fidelity(before: &GreenNode, after: &GreenNode) -> Result<(), String> {
    let a = before.non_trivia_token_texts();
    let b = after.non_trivia_token_texts();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            i += 1;
            j += 1;
            continue;
        }
        // Allow canonical trailing comma inserted before `}` / `)` / `]`.
        if b[j] == "," && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            j += 1;
            continue;
        }
        // Allow canonical trailing comma removed in single-line normalization before `}` / `)` / `]`.
        if a[i] == "," && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            i += 1;
            continue;
        }
        return Err(format!(
            "token mismatch at ({i}, {j}): before=`{}` vs after=`{}`",
            a[i], b[j]
        ));
    }
    while i < a.len() {
        if a[i] == "," && a.get(i + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            i += 1;
        } else {
            return Err(format!("dropped trailing token `{}`", a[i]));
        }
    }
    while j < b.len() {
        if b[j] == "," && b.get(j + 1).is_some_and(|n| matches!(*n, "}" | ")" | "]")) {
            j += 1;
        } else {
            return Err(format!("inserted unexpected token `{}`", b[j]));
        }
    }
    Ok(())
}

/// Checks that every comment preserves its exact raw text and `(Leading | Trailing)` slot order
/// (ignoring exact token index shifts caused solely by canonical trailing-comma insertion).
fn check_comment_attachment_fidelity(before: &GreenNode, after: &GreenNode) -> Result<(), String> {
    let cb = before.comment_attachments();
    let ca = after.comment_attachments();
    if cb.len() != ca.len() {
        return Err(format!("comment count changed: {} -> {}", cb.len(), ca.len()));
    }
    for (idx, (b, a)) in cb.iter().zip(ca.iter()).enumerate() {
        if b.text != a.text {
            return Err(format!(
                "comment #{idx} text drifted: `{}` -> `{}`",
                b.text, a.text
            ));
        }
        if b.slot != a.slot {
            // Note: inline block comment between tokens on one line may sit in trailing vs leading
            // across formatting; line comments (`//`) must NEVER change slot (`Leading` <-> `Trailing`).
            if b.text.starts_with("//") {
                return Err(format!(
                    "line comment #{idx} `{}` changed slot: {:?} -> {:?}",
                    b.text, b.slot, a.slot
                ));
            }
        }
    }
    Ok(())
}

/// Thresholds for the structural anti-smashing lint.
const SMASHED_LIST_MIN_ITEMS: usize = 4;
const SMASHED_LINE_MAX_CHARS: usize = 140;

/// Runs the $O(N)$ structural anti-smashing lint over a parsed lossless CST.
///
/// Flags genuinely crammed breakable constructs (single-line delimited lists with `>= 4` elements
/// and width `> 140` chars, or nested single-line `if`/`match` blocks `> 140` chars), while ignoring
/// indivisible atoms (`U256`/bigint literals, strings, regexes, imports, comments).
#[must_use]
pub fn lint_smashed_lines(src: &str, root: &Arc<GreenNode>) -> Vec<SmashedLineLint> {
    let red = RedNode::new_root(Arc::clone(root));
    let off_ranges = collect_fmt_off_byte_ranges(src);
    let mut lints = Vec::new();
    collect_smashed_lints(src, &red, &off_ranges, &mut lints);
    lints
}

fn collect_fmt_off_byte_ranges(src: &str) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    let mut off_start: Option<usize> = None;
    let mut offset = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some(toggle) = comment_toggles_fmt(trimmed) {
            if toggle && off_start.is_none() {
                off_start = Some(offset);
            } else if !toggle
                && let Some(start) = off_start.take()
            {
                ranges.push((start, offset + line.len()));
            }
        }
        offset += line.len();
    }
    if let Some(start) = off_start {
        ranges.push((start, src.len()));
    }
    ranges
}

fn comment_toggles_fmt(comment: &str) -> Option<bool> {
    let body = comment.trim().strip_prefix("//")?.trim();
    let rest = body.strip_prefix("kayo-fmt:")?.trim();
    if rest.starts_with("off") {
        Some(true)
    } else if rest.starts_with("on") {
        Some(false)
    } else {
        None
    }
}

fn collect_smashed_lints(
    src: &str,
    node: &Arc<RedNode>,
    off_ranges: &[(usize, usize)],
    out: &mut Vec<SmashedLineLint>,
) {
    let Some(kind) = KayoSyntaxKind::from_syntax_kind(node.kind()) else {
        return;
    };
    // Never nag on imports or token regex declarations.
    if matches!(kind, KayoSyntaxKind::ImportDecl | KayoSyntaxKind::TokensDecl) {
        return;
    }

    if matches!(
        kind,
        KayoSyntaxKind::BraceLit | KayoSyntaxKind::ParenGroup | KayoSyntaxKind::BracketGroup
    ) {
        let (ts, te) = node.trimmed_range();
        if off_ranges.iter().any(|(os, oe)| ts >= *os && te <= *oe) {
            return;
        }
        let slice = src.get(ts..te).unwrap_or("");
        if !slice.contains('\n') && slice.len() > SMASHED_LINE_MAX_CHARS {
            let items = count_direct_commas(&node.green) + 1;
            let has_indivisible_giant = has_giant_indivisible_atom(&node.green);
            if items >= SMASHED_LIST_MIN_ITEMS && !has_indivisible_giant {
                let (line, col) = offset_to_line_col(src, ts);
                out.push(SmashedLineLint {
                    start: ts,
                    end: te,
                    line,
                    col,
                    kind: kind.name().to_owned(),
                    item_count: items,
                    width: slice.len(),
                    message: format!(
                        "{}-item {} crammed onto one {}-char line; add a trailing comma to expand",
                        items,
                        kind.name(),
                        slice.len()
                    ),
                });
                // Avoid duplicate nested warnings inside the same smashed container.
                return;
            }
        }
    }

    for child in node.child_nodes() {
        collect_smashed_lints(src, &child, off_ranges, out);
    }
}

fn count_direct_commas(node: &GreenNode) -> usize {
    node.children
        .iter()
        .filter(|el| match el {
            GreenElement::Token(t) => {
                KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
            }
            GreenElement::Node(_) => false,
        })
        .count()
}

fn has_giant_indivisible_atom(node: &GreenNode) -> bool {
    node.tokens().iter().any(|t| {
        matches!(
            KayoSyntaxKind::from_syntax_kind(t.kind),
            Some(KayoSyntaxKind::TokStr | KayoSyntaxKind::TokBigInt)
        ) && t.text.len() >= 48
    })
}

/// Cached manifest exclusion checker eliminating repeated `hillclimb.toml` reads & `O(N^2)`
/// `canonicalize` calls when formatting directories in `kayo fmt`.
#[derive(Debug, Default)]
pub struct SourceCorpusExclusionCache {
    /// Ancestor directory containing `hillclimb.toml` -> cached excluded canonical files & dirs.
    manifests: BTreeMap<PathBuf, Option<ManifestExclusions>>,
}

#[derive(Debug, Clone)]
struct ManifestExclusions {
    files: BTreeSet<PathBuf>,
    dirs: Vec<PathBuf>,
}

impl SourceCorpusExclusionCache {
    /// Creates an empty exclusion cache.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            manifests: BTreeMap::new(),
        }
    }

    /// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
    /// `hillclimb.toml` manifest, reusing parsed manifest results across calls.
    pub fn is_excluded(&mut self, path: &Path) -> bool {
        let abs_path = std::fs::canonicalize(path)
            .or_else(|_| std::path::absolute(path))
            .unwrap_or_else(|_| path.to_path_buf());
        let mut dir = abs_path.parent();
        while let Some(cur) = dir {
            let manifest_path = cur.join("hillclimb.toml");
            if manifest_path.is_file() {
                let entry = self
                    .manifests
                    .entry(cur.to_path_buf())
                    .or_insert_with(|| load_manifest_exclusions(&manifest_path, cur));
                return entry.as_ref().is_some_and(|ex| {
                    ex.files.contains(&abs_path)
                        || ex.dirs.iter().any(|d| abs_path.starts_with(d))
                });
            }
            dir = cur.parent();
        }
        false
    }
}

fn load_manifest_exclusions(
    manifest_path: &Path,
    manifest_dir: &Path,
) -> Option<ManifestExclusions> {
    if let Ok(files) = crate::lang::flow::source_corpus_files(manifest_path) {
        let mut set = BTreeSet::new();
        for f in files {
            if let Ok(c) = std::fs::canonicalize(&f) {
                set.insert(c);
            }
            set.insert(f);
        }
        return Some(ManifestExclusions {
            files: set,
            dirs: Vec::new(),
        });
    }
    let raw = std::fs::read_to_string(manifest_path).ok()?;
    let table = raw.parse::<toml::Table>().ok()?;
    let is_source_driver = table
        .get("spec")
        .and_then(toml::Value::as_table)
        .and_then(|s| s.get("driver"))
        .and_then(toml::Value::as_str)
        == Some("source");
    if !is_source_driver {
        return None;
    }
    let programs = table.get("program").and_then(toml::Value::as_array)?;
    let mut files = BTreeSet::new();
    let mut dirs = Vec::new();
    for prog in programs {
        let Some(ptbl) = prog.as_table() else {
            continue;
        };
        if let Some(rel) = ptbl.get("file").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            if let Some(parent) = norm.parent()
                && parent != manifest_dir
            {
                dirs.push(parent.to_path_buf());
            }
            files.insert(norm);
        }
        if let Some(rel_dir) = ptbl.get("dir").and_then(toml::Value::as_str) {
            let candidate = manifest_dir.join(rel_dir);
            let norm = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            dirs.push(norm);
        }
    }
    Some(ManifestExclusions { files, dirs })
}

/// Returns `true` when `path` belongs to a `driver = "source"` corpus declared by an ancestor
/// `hillclimb.toml` manifest, where raw source bytes are semantic test data and must be excluded
/// from `kayo fmt` writes by default.
#[must_use]
pub fn is_source_corpus_excluded(path: &Path) -> bool {
    let mut cache = SourceCorpusExclusionCache::new();
    cache.is_excluded(path)
}

// ============================================================================
// CST-Native `zig fmt`-Style Single-Pass Formatter
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpaceCtx {
    Normal,
    Bits,
    GrammarRule { after_token_kw: bool },
    Angle,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrevTok {
    None,
    Token {
        kind: KayoSyntaxKind,
        text_is_spread_or_kw: PrevWordClass,
        was_unary_op: bool,
        closed_lambda_pipe: bool,
        opened_lambda_pipe: bool,
        had_trailing_trivia: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrevWordClass {
    Normal,
    NoParenSpaceKw, // `assert`, `discard`
    BlockKw,        // `if`, `else`, `match`, `where`, `handle`, `with`, `requires`, `let`, `emit`, `in`, `forall`, `exists`, `return`
    Ident,
    UpperIdent,
}

fn format_cst_once(
    root: &GreenNode,
    options: FormatOptions,
    mutant: Option<FmtMutantKind>,
    resilient: bool,
) -> (String, FmtCoverage) {
    let mut f = CstFormatter::new(root.text_len + 64, options, mutant, resilient);
    f.fmt_root(root);
    if !f.out.is_empty() && !f.out.ends_with('\n') {
        f.out.push('\n');
    }
    (f.out, f.coverage)
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "single-pass CST formatting state flags"
)]
struct CstFormatter {
    out: String,
    indent: usize,
    options: FormatOptions,
    prev: PrevTok,
    in_lambda_params: bool,
    in_quantifier_header: bool,
    in_format_block: bool,
    fmt_off: bool,
    resilient: bool,
    mutant: Option<FmtMutantKind>,
    coverage: FmtCoverage,
}

impl CstFormatter {
    fn new(
        capacity: usize,
        options: FormatOptions,
        mutant: Option<FmtMutantKind>,
        resilient: bool,
    ) -> Self {
        Self {
            out: String::with_capacity(capacity),
            indent: 0,
            options,
            prev: PrevTok::None,
            in_lambda_params: false,
            in_quantifier_header: false,
            in_format_block: false,
            fmt_off: false,
            resilient,
            mutant,
            coverage: FmtCoverage::default(),
        }
    }

    fn at_line_start(&self) -> bool {
        self.out.is_empty() || self.out.ends_with('\n')
    }

    fn push_indent(&mut self) {
        let spaces = self.indent * self.options.indent_width;
        for _ in 0..spaces {
            self.out.push(' ');
        }
    }

    fn ensure_newline(&mut self) {
        if !self.at_line_start() {
            self.out.push('\n');
        }
        self.prev = PrevTok::None;
    }

    fn ensure_blank_line(&mut self) {
        if self.out.is_empty() {
            return;
        }
        self.ensure_newline();
        if !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        self.prev = PrevTok::None;
    }

    fn fmt_root(&mut self, root: &GreenNode) {
        self.coverage.hit_node(KayoSyntaxKind::Root);
        let mut prev_decl: Option<KayoSyntaxKind> = None;

        for el in &root.children {
            match el {
                GreenElement::Node(node) => {
                    let kind =
                        KayoSyntaxKind::from_syntax_kind(node.kind).unwrap_or(KayoSyntaxKind::Error);
                    let ignore_fmt_off = self.mutant == Some(FmtMutantKind::IgnoreFmtOff);
                    let leading_toggle = first_token(node).and_then(token_leading_fmt_toggle);
                    if !ignore_fmt_off && leading_toggle == Some(false) {
                        self.fmt_off = false;
                    }
                    let starts_off = !ignore_fmt_off && leading_toggle == Some(true);
                    if self.fmt_off || starts_off {
                        self.coverage.hit_slot(FmtSlot::FmtOffRegion);
                        if prev_decl.is_some() && !self.fmt_off {
                            self.ensure_blank_line();
                        }
                        let raw = node.full_text();
                        let emitted = if self.out.ends_with("\n\n") {
                            raw.trim_start_matches(['\n', '\r'])
                        } else {
                            raw.as_str()
                        };
                        self.out.push_str(emitted);
                        self.ensure_newline();
                        self.fmt_off = update_fmt_off_from_node(node, true);
                        prev_decl = Some(kind);
                        continue;
                    }
                    if self.resilient && contains_error_node(node) {
                        if prev_decl.is_some() {
                            self.ensure_blank_line();
                        }
                        let raw = node.full_text();
                        let emitted = if self.out.ends_with("\n\n") {
                            raw.trim_start_matches(['\n', '\r'])
                        } else {
                            raw.as_str()
                        };
                        self.out.push_str(emitted);
                        self.ensure_newline();
                        prev_decl = Some(kind);
                        continue;
                    }
                    let want_blank = self.mutant != Some(FmtMutantKind::DropTopLevelBlankLine)
                        && prev_decl.is_some_and(|pk| {
                            !(pk == KayoSyntaxKind::ImportDecl && kind == KayoSyntaxKind::ImportDecl)
                        });
                    if want_blank {
                        self.ensure_blank_line();
                    } else if prev_decl.is_some() {
                        self.ensure_newline();
                    }
                    self.fmt_node(node, SpaceCtx::Normal, false);
                    self.ensure_newline();
                    prev_decl = Some(kind);
                }
                GreenElement::Token(tok) => {
                    if KayoSyntaxKind::from_syntax_kind(tok.kind) == Some(KayoSyntaxKind::TokEof) {
                        self.emit_eof_comments(tok);
                    } else {
                        self.emit_token(tok, SpaceCtx::Normal, false, false);
                    }
                }
            }
        }
    }

    fn emit_eof_comments(&mut self, eof: &GreenToken) {
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &eof.leading {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                self.coverage.hit_slot(FmtSlot::EofComment);
                let want_blank = if prev_was_comment {
                    newlines_since_comment >= 2
                } else {
                    newlines_since_comment >= 1 && !self.out.is_empty()
                };
                if want_blank {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent();
                self.out.push_str(&item.text);
                self.out.push('\n');
                prev_was_comment = true;
                newlines_since_comment = 0;
            }
        }
    }

    fn fmt_node(&mut self, node: &GreenNode, ctx: SpaceCtx, inside_multiline_list: bool) {
        let kind = KayoSyntaxKind::from_syntax_kind(node.kind).unwrap_or(KayoSyntaxKind::Error);
        if self.resilient && kind == KayoSyntaxKind::Error {
            node.write_full_text(&mut self.out);
            self.prev = PrevTok::None;
            return;
        }
        self.coverage.hit_node(kind);

        match kind {
            KayoSyntaxKind::Block => self.fmt_block(node, false, block_is_comma_list(node)),
            KayoSyntaxKind::StructDecl
            | KayoSyntaxKind::EnumDecl
            | KayoSyntaxKind::TapesDecl
            | KayoSyntaxKind::TokensDecl
            | KayoSyntaxKind::MappingDecl
            | KayoSyntaxKind::MachineTapes
            | KayoSyntaxKind::MachineStates => {
                for el in &node.children {
                    match el {
                        GreenElement::Node(n)
                            if KayoSyntaxKind::from_syntax_kind(n.kind)
                                == Some(KayoSyntaxKind::Block) =>
                        {
                            self.fmt_block(n, false, true);
                        }
                        GreenElement::Node(n) => self.fmt_node(n, ctx, inside_multiline_list),
                        GreenElement::Token(t) => {
                            self.emit_token(t, ctx, inside_multiline_list, false);
                        }
                    }
                }
            }
            KayoSyntaxKind::MachineDecl => self.fmt_machine_decl(node),
            KayoSyntaxKind::GrammarDecl | KayoSyntaxKind::GrammarNonTerm => {
                self.fmt_grammar_container(node);
            }
            KayoSyntaxKind::GrammarFormat => {
                let prev = self.in_format_block;
                self.in_format_block = true;
                for el in &node.children {
                    match el {
                        GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal, false),
                        GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false, false),
                    }
                }
                self.in_format_block = prev;
            }
            KayoSyntaxKind::GrammarRule => self.fmt_grammar_rule(node),
            KayoSyntaxKind::GrammarSepList => self.fmt_grammar_sep_list(node),
            KayoSyntaxKind::BitsGroup => self.fmt_bits_group(node),
            KayoSyntaxKind::AngleGroup => self.fmt_angle_group(node),
            KayoSyntaxKind::Attr => self.fmt_attr(node),
            KayoSyntaxKind::BraceLit
            | KayoSyntaxKind::ImportList
            | KayoSyntaxKind::ParenGroup
            | KayoSyntaxKind::BracketGroup => {
                self.fmt_delim_group(node, kind, ctx, inside_multiline_list);
            }
            _ => {
                for el in &node.children {
                    match el {
                        GreenElement::Node(n) => self.fmt_node(n, ctx, inside_multiline_list),
                        GreenElement::Token(t) => {
                            self.emit_token(t, ctx, inside_multiline_list, false);
                        }
                    }
                }
            }
        }
    }

    fn fmt_attr(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal, false),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false, false),
            }
        }
        // Top-level `#[decreases(...)]` ends with a newline before `pub fn` / `fn`.
        // Inline `#[skip]` / `#[highlight(...)]` inside `tokens` stays on the same line if original did.
        if let Some(last) = last_token(node)
            && last.has_trailing_newline()
        {
            self.ensure_newline();
        }
    }

    fn fmt_machine_decl(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::Block) =>
                {
                    self.fmt_block(n, true, false);
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal, false),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false, false),
            }
        }
    }

    fn fmt_grammar_container(&mut self, node: &GreenNode) {
        for el in &node.children {
            match el {
                GreenElement::Node(n)
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::Block) =>
                {
                    self.fmt_grammar_block(n);
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal, false),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Normal, false, false),
            }
        }
    }

    fn fmt_grammar_block(&mut self, node: &GreenNode) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, SpaceCtx::Normal, false, false);
        }
        self.ensure_newline();
        self.indent += 1;

        let mut prev_kind: Option<KayoSyntaxKind> = None;
        for el in &node.children[1..len.saturating_sub(1)] {
            match el {
                GreenElement::Node(n) => {
                    let k = KayoSyntaxKind::from_syntax_kind(n.kind).unwrap_or(KayoSyntaxKind::Error);
                    let want_blank = prev_kind.is_some_and(|pk| {
                        pk != KayoSyntaxKind::GrammarRule
                            || k != KayoSyntaxKind::GrammarRule
                            || first_token(n).is_some_and(GreenToken::has_leading_blank_line)
                    });
                    if want_blank {
                        self.ensure_blank_line();
                    } else if prev_kind.is_some() {
                        self.ensure_newline();
                    }
                    self.fmt_node(n, SpaceCtx::Normal, false);
                    self.ensure_newline();
                    prev_kind = Some(k);
                }
                GreenElement::Token(t) => {
                    self.emit_token(t, SpaceCtx::Normal, false, false);
                }
            }
        }

        if let Some(GreenElement::Token(close)) = node.children.last() {
            self.emit_dangling_leading_comments(close);
            self.indent = self.indent.saturating_sub(1);
            self.ensure_newline();
            self.emit_token_skip_leading_comments(close, SpaceCtx::Normal);
        } else {
            self.indent = self.indent.saturating_sub(1);
        }
    }

    fn fmt_grammar_rule(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GrammarRule);
        let is_inline_token = node.tokens().iter().any(|t| &*t.text == "token");
        let ctx = SpaceCtx::GrammarRule {
            after_token_kw: is_inline_token,
        };
        for el in &node.children {
            match el {
                GreenElement::Node(n) => {
                    let k = KayoSyntaxKind::from_syntax_kind(n.kind);
                    let child_ctx = if k == Some(KayoSyntaxKind::BraceLit) {
                        SpaceCtx::Normal
                    } else {
                        ctx
                    };
                    self.fmt_node(n, child_ctx, false);
                }
                GreenElement::Token(t) => self.emit_token(t, ctx, false, false),
            }
        }
    }

    fn fmt_grammar_sep_list(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GrammarSepList);
        // `{Ty ","}` — zero spaces inside `{` and `}`, single space between `Ty` and `","`.
        for (idx, el) in node.children.iter().enumerate() {
            match el {
                GreenElement::Token(t) => {
                    let k = KayoSyntaxKind::from_syntax_kind(t.kind);
                    if idx == 0 {
                        // Opening `{` attaches right after `:` in `args:{Ty ","}+` with 0 space.
                        self.emit_leading_comments(t, false);
                        if self.at_line_start() {
                            self.push_indent();
                        }
                        self.out.push_str(&t.text);
                        self.emit_trailing_comments(t);
                        self.prev = PrevTok::None;
                    } else if k == Some(KayoSyntaxKind::TokRBrace) {
                        self.emit_leading_comments(t, false);
                        self.out.push_str(&t.text);
                        self.emit_trailing_comments(t);
                        self.prev = PrevTok::Token {
                            kind: KayoSyntaxKind::TokRBrace,
                            text_is_spread_or_kw: PrevWordClass::Normal,
                            was_unary_op: false,
                            closed_lambda_pipe: false,
                            opened_lambda_pipe: false,
                            had_trailing_trivia: !t.trailing.is_empty(),
                        };
                    } else {
                        self.emit_token(t, SpaceCtx::Normal, false, false);
                    }
                }
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Normal, false),
            }
        }
    }

    fn fmt_bits_group(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::BitsMacro);
        for el in &node.children {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, SpaceCtx::Bits, false),
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Bits, false, false),
            }
        }
    }

    fn fmt_angle_group(&mut self, node: &GreenNode) {
        self.coverage.hit_slot(FmtSlot::GenericAngle);
        for el in &node.children {
            match el {
                GreenElement::Node(n) => {
                    if KayoSyntaxKind::from_syntax_kind(n.kind) == Some(KayoSyntaxKind::AngleGroup) {
                        self.coverage.hit_slot(FmtSlot::NestedGenerics);
                    }
                    self.fmt_node(n, SpaceCtx::Angle, false);
                }
                GreenElement::Token(t) => self.emit_token(t, SpaceCtx::Angle, false, false),
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "formats block bodies with machine items, blank lines, trailing commas, chains, and fmt-off regions"
    )]
    fn fmt_block(&mut self, node: &GreenNode, is_machine_body: bool, allow_trailing_comma: bool) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, SpaceCtx::Normal, false, false);
        }
        self.ensure_newline();
        self.indent += 1;

        let inner = &node.children[1..len.saturating_sub(1)];
        let last_inner_idx = inner.len().checked_sub(1);
        let insert_block_trailing_comma = allow_trailing_comma
            && self.mutant != Some(FmtMutantKind::DropBlockTrailingComma)
            && last_inner_idx.is_some_and(|li| {
                !matches!(
                    last_token_of_element(&inner[li])
                        .and_then(|t| KayoSyntaxKind::from_syntax_kind(t.kind)),
                    Some(
                        KayoSyntaxKind::TokComma
                            | KayoSyntaxKind::TokSemi
                            | KayoSyntaxKind::TokDotDot
                    )
                )
            });

        let mut prev_machine_item = false;
        for (idx, el) in inner.iter().enumerate() {
            let is_last = Some(idx) == last_inner_idx;
            let next_el = inner.get(idx + 1);
            let ignore_fmt_off = self.mutant == Some(FmtMutantKind::IgnoreFmtOff);
            let leading_toggle = first_token_of_element(el).and_then(token_leading_fmt_toggle);
            if !ignore_fmt_off && leading_toggle == Some(false) {
                self.fmt_off = false;
            }
            if !ignore_fmt_off && (self.fmt_off || leading_toggle == Some(true)) {
                self.coverage.hit_slot(FmtSlot::FmtOffRegion);
                let mut raw = String::new();
                write_element_verbatim(&mut raw, el);
                let trimmed = if self.out.ends_with('\n') {
                    raw.trim_start_matches(['\n', '\r'])
                } else {
                    raw.as_str()
                };
                self.out.push_str(trimmed);
                self.fmt_off = update_fmt_off_from_element(el, true);
                continue;
            }
            match el {
                GreenElement::Node(n) => {
                    let nk = KayoSyntaxKind::from_syntax_kind(n.kind);
                    if is_machine_body
                        && matches!(
                            nk,
                            Some(
                                KayoSyntaxKind::MachineTapes
                                    | KayoSyntaxKind::MachineStates
                                    | KayoSyntaxKind::MachineRule
                                    | KayoSyntaxKind::MachineRemoveRule
                            )
                        )
                    {
                        if prev_machine_item {
                            self.ensure_blank_line();
                        }
                        self.fmt_node(n, SpaceCtx::Normal, false);
                        self.ensure_newline();
                        prev_machine_item = true;
                        continue;
                    }
                    if first_token(n).is_some_and(GreenToken::has_leading_blank_line)
                        && !self.out.ends_with("{\n")
                    {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    self.fmt_node(n, SpaceCtx::Normal, false);
                    if is_last && insert_block_trailing_comma {
                        self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
                        insert_comma_before_trailing_comment(&mut self.out);
                    }
                    // After a nested `Block` inside a `Block`, break line unless followed by
                    // continuation token (`else`, `,`, `;`, `where`, `handle`, `with`, `.`, `?`, binary op).
                    if nk == Some(KayoSyntaxKind::Block) && !next_continues_after_block(next_el) {
                        self.ensure_newline();
                    }
                }
                GreenElement::Token(t) => {
                    let tk = KayoSyntaxKind::from_syntax_kind(t.kind);
                    if t.has_leading_blank_line() && self.at_line_start() && !self.out.ends_with("{\n")
                    {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    // Preserve explicit author line break before binary/pipe chain operators inside blocks.
                    let break_before_chain = matches!(
                        tk,
                        Some(
                            KayoSyntaxKind::TokPipeGt
                                | KayoSyntaxKind::TokAndAnd
                                | KayoSyntaxKind::TokOrOr
                                | KayoSyntaxKind::TokImplies
                        )
                    ) && token_preceded_by_newline(inner, idx);
                    let append_comma = is_last && insert_block_trailing_comma;
                    if append_comma {
                        self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
                    }
                    if is_last
                        && allow_trailing_comma
                        && tk == Some(KayoSyntaxKind::TokComma)
                    {
                        if self.mutant == Some(FmtMutantKind::DropBlockTrailingComma) {
                            self.emit_leading_comments(t, false);
                            self.emit_trailing_comments(t);
                            self.ensure_newline();
                            continue;
                        }
                        self.coverage.hit_slot(FmtSlot::BlockTrailingComma);
                    }
                    if break_before_chain && !self.at_line_start() {
                        self.coverage.hit_slot(FmtSlot::ChainMultiline);
                        self.indent += 1;
                        self.ensure_newline();
                        self.emit_token(t, SpaceCtx::Normal, false, append_comma);
                        self.indent = self.indent.saturating_sub(1);
                    } else {
                        self.emit_token(t, SpaceCtx::Normal, false, append_comma);
                    }

                    // Direct `;` or `,` inside a `Block` ends the statement/field/variant/arm line!
                    if tk == Some(KayoSyntaxKind::TokSemi)
                        || (tk == Some(KayoSyntaxKind::TokComma) && !self.in_format_block)
                    {
                        self.ensure_newline();
                    } else if matches!(
                        tk,
                        Some(
                            KayoSyntaxKind::TokAndAnd
                                | KayoSyntaxKind::TokOrOr
                                | KayoSyntaxKind::TokImplies
                        )
                    ) && t.has_trailing_newline()
                    {
                        self.coverage.hit_slot(FmtSlot::ChainMultiline);
                        self.indent += 1;
                        self.ensure_newline();
                        // Emit next element at continuation indent cleanly via line start
                        self.indent = self.indent.saturating_sub(1);
                    }
                }
            }
        }

        if let Some(GreenElement::Token(close)) = node.children.last() {
            if token_leading_fmt_toggle(close) == Some(false) {
                self.fmt_off = false;
            }
            self.emit_dangling_leading_comments(close);
            self.indent = self.indent.saturating_sub(1);
            self.ensure_newline();
            self.emit_token_skip_leading_comments(close, SpaceCtx::Normal);
        } else {
            self.indent = self.indent.saturating_sub(1);
        }
    }

    fn fmt_delim_group(
        &mut self,
        node: &GreenNode,
        kind: KayoSyntaxKind,
        ctx: SpaceCtx,
        _parent_multiline: bool,
    ) {
        let len = node.children.len();
        if len <= 2 && !node_has_comments(node) {
            self.emit_compact_empty_pair(node);
            return;
        }
        let inner = &node.children[1..len.saturating_sub(1)];
        let (has_trailing_comma, has_any_comma, has_newline, has_line_comment) =
            analyze_delim_group(node);

        // Non-destructive `zig fmt`-style steering:
        // trailing comma OR internal newline OR internal `//` line comment => multi-line!
        let ignore_comment_steer =
            has_line_comment && self.mutant == Some(FmtMutantKind::IgnoreLineCommentSteering);
        let collapse_brace = kind == KayoSyntaxKind::BraceLit
            && self.mutant == Some(FmtMutantKind::CollapseMultilineBraceLit);
        let is_multiline = !collapse_brace
            && !ignore_comment_steer
            && (has_trailing_comma || has_newline || has_line_comment);
        if is_multiline {
            if has_trailing_comma {
                self.coverage.hit_slot(FmtSlot::TrailingCommaMultiline);
            }
            if has_newline {
                self.coverage.hit_slot(FmtSlot::NewlineSteeredMultiline);
            }
            if has_line_comment {
                self.coverage.hit_slot(FmtSlot::LineCommentSteeredMultiline);
            }
            self.fmt_delim_multiline(node, kind, ctx, has_any_comma || kind == KayoSyntaxKind::BraceLit);
            return;
        }

        if kind == KayoSyntaxKind::BraceLit {
            self.coverage.hit_slot(FmtSlot::InlineBraceLit);
        }
        // Single-line compact emission
        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, ctx, false, false);
            if kind == KayoSyntaxKind::BraceLit && !inner.is_empty() {
                self.out.push(' ');
            }
            self.prev = PrevTok::None;
        }
        for el in inner {
            match el {
                GreenElement::Node(n) => self.fmt_node(n, ctx, false),
                GreenElement::Token(t) => self.emit_token(t, ctx, false, false),
            }
        }
        if let Some(GreenElement::Token(close)) = node.children.last() {
            if kind == KayoSyntaxKind::BraceLit && !inner.is_empty() {
                self.out.push(' ');
            }
            self.prev = PrevTok::None;
            self.emit_token(close, ctx, false, false);
        }
    }

    fn fmt_delim_multiline(
        &mut self,
        node: &GreenNode,
        kind: KayoSyntaxKind,
        ctx: SpaceCtx,
        allow_trailing_comma: bool,
    ) {
        let len = node.children.len();
        let inner = &node.children[1..len.saturating_sub(1)];

        if let Some(GreenElement::Token(open)) = node.children.first() {
            self.emit_token(open, ctx, true, false);
        }
        self.ensure_newline();
        self.indent += 1;

        let last_non_eof_idx = inner.len().checked_sub(1);
        let needs_inserted_trailing_comma = allow_trailing_comma
            && self.mutant != Some(FmtMutantKind::DropDelimTrailingComma)
            && kind != KayoSyntaxKind::ImportList
            && last_non_eof_idx.is_some_and(|li| {
                !matches!(
                    last_token_of_element(&inner[li])
                        .and_then(|t| KayoSyntaxKind::from_syntax_kind(t.kind)),
                    Some(
                        KayoSyntaxKind::TokComma
                            | KayoSyntaxKind::TokDotDot
                            | KayoSyntaxKind::TokSemi
                    )
                )
            });

        for (idx, el) in inner.iter().enumerate() {
            let is_last = Some(idx) == last_non_eof_idx;
            match el {
                GreenElement::Node(n) => {
                    if first_token(n).is_some_and(GreenToken::has_leading_blank_line)
                        && self.at_line_start()
                    {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    self.fmt_node(n, ctx, true);
                    if is_last && needs_inserted_trailing_comma {
                        // Insert trailing comma before any trailing comment on the final line!
                        insert_comma_before_trailing_comment(&mut self.out);
                    }
                }
                GreenElement::Token(t) => {
                    let tk = KayoSyntaxKind::from_syntax_kind(t.kind);
                    if is_last
                        && tk == Some(KayoSyntaxKind::TokComma)
                        && self.mutant == Some(FmtMutantKind::DropDelimTrailingComma)
                    {
                        self.emit_leading_comments(t, false);
                        self.emit_trailing_comments(t);
                        self.ensure_newline();
                        continue;
                    }
                    if t.has_leading_blank_line() && self.at_line_start() {
                        self.coverage.hit_slot(FmtSlot::BlankLinePreserved);
                        self.ensure_blank_line();
                    }
                    self.emit_token(t, ctx, true, is_last && needs_inserted_trailing_comma);
                    if tk == Some(KayoSyntaxKind::TokComma) || tk == Some(KayoSyntaxKind::TokSemi) {
                        self.ensure_newline();
                    }
                }
            }
        }

        if let Some(GreenElement::Token(close)) = node.children.last() {
            self.emit_dangling_leading_comments(close);
            self.indent = self.indent.saturating_sub(1);
            self.ensure_newline();
            self.emit_token_skip_leading_comments(close, ctx);
        } else {
            self.indent = self.indent.saturating_sub(1);
        }
    }

    fn emit_compact_empty_pair(&mut self, node: &GreenNode) {
        self.coverage.hit_pair(FmtTokenPair::EmptyDelims);
        for (i, el) in node.children.iter().enumerate() {
            if let GreenElement::Token(t) = el {
                if i == 0 {
                    self.emit_token(t, SpaceCtx::Normal, false, false);
                } else {
                    self.prev = PrevTok::None;
                    self.emit_token(t, SpaceCtx::Normal, false, false);
                }
            }
        }
    }

    fn emit_dangling_leading_comments(&mut self, close_tok: &GreenToken) {
        let mut saw_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &close_tok.leading {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                self.coverage.hit_slot(FmtSlot::LeadingComment);
                if saw_comment && newlines_since_comment >= 2 {
                    self.ensure_blank_line();
                } else {
                    self.ensure_newline();
                }
                self.push_indent();
                self.out.push_str(&item.text);
                self.out.push('\n');
                saw_comment = true;
                newlines_since_comment = 0;
            }
        }
    }

    fn emit_token_skip_leading_comments(&mut self, tok: &GreenToken, ctx: SpaceCtx) {
        if self.at_line_start() {
            self.push_indent();
        }
        self.out.push_str(&tok.text);
        let kind = KayoSyntaxKind::from_syntax_kind(tok.kind).unwrap_or(KayoSyntaxKind::TokError);
        self.record_token_slots(tok, kind);
        self.emit_trailing_comments(tok);
        let _ = ctx;
        self.prev = PrevTok::Token {
            kind,
            text_is_spread_or_kw: classify_word(kind, &tok.text),
            was_unary_op: false,
            closed_lambda_pipe: false,
            opened_lambda_pipe: false,
            had_trailing_trivia: !tok.trailing.is_empty(),
        };
    }

    fn emit_leading_comments(&mut self, tok: &GreenToken, allow_inline_block: bool) {
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for item in &tok.leading {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                match item.kind {
                    TriviaKind::BlockComment if allow_inline_block && !self.at_line_start() => {
                        self.coverage.hit_slot(FmtSlot::BlockCommentInline);
                        if !self.out.ends_with([' ', '(', '[', '{']) {
                            self.out.push(' ');
                        }
                        self.out.push_str(&item.text);
                        self.out.push(' ');
                        self.prev = PrevTok::None;
                    }
                    _ => {
                        self.coverage.hit_slot(FmtSlot::LeadingComment);
                        let want_blank = if prev_was_comment {
                            newlines_since_comment >= 2
                        } else {
                            newlines_since_comment >= 1 && !self.out.is_empty()
                        };
                        if want_blank && !self.out.is_empty() && !self.out.ends_with("{\n") {
                            self.ensure_blank_line();
                        } else {
                            self.ensure_newline();
                        }
                        self.push_indent();
                        self.out.push_str(&item.text);
                        self.out.push('\n');
                        prev_was_comment = true;
                        newlines_since_comment = 0;
                        self.prev = PrevTok::None;
                    }
                }
            }
        }
        // Preserve a blank line between a leading comment block and the token if the author put one
        // (e.g., file header comments followed by a blank line before `import ...`).
        if prev_was_comment && newlines_since_comment >= 2 {
            self.ensure_blank_line();
        }
    }

    fn emit_trailing_comments(&mut self, tok: &GreenToken) {
        if self.mutant == Some(FmtMutantKind::DropTrailingComment) {
            return;
        }
        let mut emitted_line_comment = false;
        for item in &tok.trailing {
            if item.is_comment() {
                self.coverage.hit_slot(FmtSlot::TrailingComment);
                if item.kind == TriviaKind::BlockComment {
                    self.coverage.hit_slot(FmtSlot::BlockCommentInline);
                }
                self.out.push(' ');
                self.out.push_str(&item.text);
                if item.kind == TriviaKind::LineComment {
                    emitted_line_comment = true;
                }
            }
        }
        if emitted_line_comment {
            self.out.push('\n');
            self.prev = PrevTok::None;
        }
    }

    fn record_token_slots(&mut self, tok: &GreenToken, kind: KayoSyntaxKind) {
        match kind {
            KayoSyntaxKind::TokInt if tok.text.starts_with("0x") || tok.text.starts_with("0X") => {
                self.coverage.hit_slot(FmtSlot::HexLiteral);
            }
            KayoSyntaxKind::TokPipeGt => self.coverage.hit_slot(FmtSlot::PipeOp),
            KayoSyntaxKind::TokBigInt => self.coverage.hit_slot(FmtSlot::BigIntLiteral),
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::fn_params_excessive_bools,
        reason = "tracks canonical token-boundary spacing classes from emit_token state"
    )]
    fn record_token_pair(
        &mut self,
        prev: PrevTok,
        next: KayoSyntaxKind,
        ctx: SpaceCtx,
        is_adjacent_gt: bool,
        closed_quantifier_dot: bool,
        opened_lambda_pipe: bool,
        closed_lambda_pipe: bool,
    ) {
        if closed_quantifier_dot {
            self.coverage.hit_pair(FmtTokenPair::QuantifierDot);
        }
        if opened_lambda_pipe || closed_lambda_pipe {
            self.coverage.hit_pair(FmtTokenPair::LambdaPipe);
        }
        if is_adjacent_gt {
            if ctx == SpaceCtx::Angle {
                self.coverage.hit_pair(FmtTokenPair::NestedGenericClose);
            } else {
                self.coverage.hit_pair(FmtTokenPair::ShrAdjacentGt);
            }
        }
        let PrevTok::Token {
            kind: pk,
            was_unary_op,
            ..
        } = prev
        else {
            return;
        };
        if was_unary_op {
            self.coverage.hit_pair(FmtTokenPair::UnaryOp);
        }
        if next == KayoSyntaxKind::TokDot && !closed_quantifier_dot {
            self.coverage.hit_pair(FmtTokenPair::MemberDot);
        }
        if pk == KayoSyntaxKind::TokColonColon || next == KayoSyntaxKind::TokColonColon {
            self.coverage.hit_pair(FmtTokenPair::PathSep);
        }
        if next == KayoSyntaxKind::TokQuestion && !matches!(ctx, SpaceCtx::GrammarRule { .. }) {
            self.coverage.hit_pair(FmtTokenPair::TryQuestion);
        }
        if pk == KayoSyntaxKind::TokDotDot {
            self.coverage.hit_pair(FmtTokenPair::SpreadDotDot);
        }
        if pk == KayoSyntaxKind::TokHash && next == KayoSyntaxKind::TokLBracket {
            self.coverage.hit_pair(FmtTokenPair::AttrHashBracket);
        }
        if next == KayoSyntaxKind::TokComma {
            self.coverage.hit_pair(FmtTokenPair::CommaSpacing);
        }
        if next == KayoSyntaxKind::TokSemi {
            self.coverage.hit_pair(FmtTokenPair::SemiTightBefore);
        }
        if pk == KayoSyntaxKind::TokColon {
            match ctx {
                SpaceCtx::Bits => self.coverage.hit_pair(FmtTokenPair::BitsColon),
                SpaceCtx::GrammarRule {
                    after_token_kw: false,
                } => self.coverage.hit_pair(FmtTokenPair::GrammarBindColon),
                _ => self.coverage.hit_pair(FmtTokenPair::TypeColon),
            }
        }
        if ctx == SpaceCtx::Angle {
            if pk == KayoSyntaxKind::TokLt {
                self.coverage.hit_pair(FmtTokenPair::GenericOpen);
            }
            if next == KayoSyntaxKind::TokGt {
                self.coverage.hit_pair(FmtTokenPair::GenericClose);
            }
        }
        if matches!(ctx, SpaceCtx::GrammarRule { .. })
            && matches!(
                next,
                KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokQuestion
            )
        {
            self.coverage.hit_pair(FmtTokenPair::PostfixRepeat);
        }
        if next == KayoSyntaxKind::TokLParen {
            if matches!(
                pk,
                KayoSyntaxKind::TokIdent
                    | KayoSyntaxKind::TokRParen
                    | KayoSyntaxKind::TokRBracket
                    | KayoSyntaxKind::TokGt
            ) {
                self.coverage.hit_pair(FmtTokenPair::IdentLParen);
            } else {
                self.coverage.hit_pair(FmtTokenPair::SpacedLParen);
            }
        }
        if matches!(
            next,
            KayoSyntaxKind::TokPlus
                | KayoSyntaxKind::TokStar
                | KayoSyntaxKind::TokSlash
                | KayoSyntaxKind::TokEqEq
                | KayoSyntaxKind::TokNotEq
                | KayoSyntaxKind::TokAndAnd
                | KayoSyntaxKind::TokOrOr
        ) {
            self.coverage.hit_pair(FmtTokenPair::BinaryOp);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "single-pass token emitter tracking spacing pairs, comments, lambda pipes, and mutant hooks"
    )]
    fn emit_token(
        &mut self,
        tok: &GreenToken,
        ctx: SpaceCtx,
        _inside_multiline_list: bool,
        append_comma_before_trailing_comment: bool,
    ) {
        let kind = KayoSyntaxKind::from_syntax_kind(tok.kind).unwrap_or(KayoSyntaxKind::TokError);
        if kind == KayoSyntaxKind::TokEof {
            self.emit_eof_comments(tok);
            return;
        }

        self.emit_leading_comments(tok, !self.at_line_start());

        if kind == KayoSyntaxKind::TokKeyword && matches!(&*tok.text, "forall" | "exists") {
            self.in_quantifier_header = true;
        }
        let closed_quantifier_dot = kind == KayoSyntaxKind::TokDot && self.in_quantifier_header;
        if closed_quantifier_dot {
            self.in_quantifier_header = false;
        }

        // Track lambda `|a, b|` open/close state cleanly.
        let mut opened_lambda_pipe = false;
        let mut closed_lambda_pipe = false;
        if kind == KayoSyntaxKind::TokPipe {
            if self.in_lambda_params {
                self.in_lambda_params = false;
                closed_lambda_pipe = true;
            } else if prev_opens_lambda(self.prev) {
                self.in_lambda_params = true;
                opened_lambda_pipe = true;
            }
        }

        let is_unary_op = matches!(kind, KayoSyntaxKind::TokBang)
            || (kind == KayoSyntaxKind::TokMinus && prev_makes_minus_unary(self.prev));

        // Adjacent `>` + `>` (zero intervening trivia) is either `>>` shift or nested generic close `>>`.
        let is_adjacent_gt = kind == KayoSyntaxKind::TokGt
            && matches!(
                self.prev,
                PrevTok::Token {
                    kind: KayoSyntaxKind::TokGt,
                    had_trailing_trivia: false,
                    ..
                }
            )
            && tok.leading.is_empty();
        if is_adjacent_gt && ctx != SpaceCtx::Angle {
            self.coverage.hit_slot(FmtSlot::ShrOp);
        }

        self.record_token_pair(
            self.prev,
            kind,
            ctx,
            is_adjacent_gt,
            closed_quantifier_dot,
            opened_lambda_pipe,
            closed_lambda_pipe,
        );

        let break_gt = is_adjacent_gt && self.mutant == Some(FmtMutantKind::BreakAdjacentGtGt);
        let break_lambda = self.mutant == Some(FmtMutantKind::BreakLambdaPipeSpacing)
            && (closed_lambda_pipe
                || matches!(
                    self.prev,
                    PrevTok::Token {
                        opened_lambda_pipe: true,
                        ..
                    }
                ));
        let drop_binop_space = self.mutant == Some(FmtMutantKind::DropBinaryOpSpace)
            && (matches!(
                kind,
                KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokEqEq
            ) || matches!(
                self.prev,
                PrevTok::Token {
                    kind: KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokEqEq,
                    ..
                }
            ));

        if self.at_line_start() {
            self.push_indent();
        } else if break_gt
            || break_lambda
            || (!is_adjacent_gt
                && !drop_binop_space
                && needs_space(self.prev, kind, &tok.text, ctx, closed_lambda_pipe))
        {
            self.out.push(' ');
        }

        if self.mutant == Some(FmtMutantKind::BreakHexLiteral)
            && kind == KayoSyntaxKind::TokInt
            && let Some(hex_body) = tok
                .text
                .strip_prefix("0x")
                .or_else(|| tok.text.strip_prefix("0X"))
            && let Ok(val) = u128::from_str_radix(&hex_body.replace('_', ""), 16)
        {
            use std::fmt::Write as _;
            let _ = write!(self.out, "{val}");
        } else {
            self.out.push_str(&tok.text);
        }

        if closed_quantifier_dot && self.mutant != Some(FmtMutantKind::BreakQuantifierDotSpace) {
            self.out.push(' ');
        }
        if append_comma_before_trailing_comment {
            self.out.push(',');
        }
        self.record_token_slots(tok, kind);

        let had_line_comment = tok.trailing.iter().any(|t| t.kind == TriviaKind::LineComment);
        self.emit_trailing_comments(tok);

        if !had_line_comment {
            if closed_quantifier_dot {
                self.prev = PrevTok::None;
            } else {
                let prev_was_member_sep = matches!(
                    self.prev,
                    PrevTok::Token {
                        kind: KayoSyntaxKind::TokColonColon | KayoSyntaxKind::TokDot,
                        ..
                    }
                );
                let word_class = if kind == KayoSyntaxKind::TokKeyword && prev_was_member_sep {
                    PrevWordClass::NoParenSpaceKw
                } else {
                    classify_word(kind, &tok.text)
                };
                self.prev = PrevTok::Token {
                    kind: if append_comma_before_trailing_comment {
                        KayoSyntaxKind::TokComma
                    } else {
                        kind
                    },
                    text_is_spread_or_kw: word_class,
                    was_unary_op: is_unary_op,
                    closed_lambda_pipe,
                    opened_lambda_pipe,
                    had_trailing_trivia: !tok.trailing.is_empty(),
                };
            }
        }
    }
}

fn classify_word(kind: KayoSyntaxKind, text: &str) -> PrevWordClass {
    match kind {
        KayoSyntaxKind::TokKeyword => match text {
            "assert" | "discard" => PrevWordClass::NoParenSpaceKw,
            "if" | "else" | "match" | "where" | "handle" | "with" | "requires" | "let"
            | "emit" | "in" | "forall" | "exists" => PrevWordClass::BlockKw,
            _ => PrevWordClass::Normal,
        },
        KayoSyntaxKind::TokIdent => {
            if text.chars().next().is_some_and(char::is_uppercase) {
                PrevWordClass::UpperIdent
            } else {
                PrevWordClass::Ident
            }
        }
        _ => PrevWordClass::Normal,
    }
}

const fn prev_opens_lambda(prev: PrevTok) -> bool {
    match prev {
        PrevTok::None => true,
        PrevTok::Token { kind, .. } => matches!(
            kind,
            KayoSyntaxKind::TokLParen
                | KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokEq
                | KayoSyntaxKind::TokFatArrow
                | KayoSyntaxKind::TokLBrace
                | KayoSyntaxKind::TokLBracket
                | KayoSyntaxKind::TokPipeGt
        ),
    }
}

const fn prev_makes_minus_unary(prev: PrevTok) -> bool {
    match prev {
        PrevTok::None => true,
        PrevTok::Token {
            kind,
            text_is_spread_or_kw,
            ..
        } => {
            if matches!(text_is_spread_or_kw, PrevWordClass::BlockKw) {
                return true;
            }
            matches!(
                kind,
                KayoSyntaxKind::TokLParen
                    | KayoSyntaxKind::TokLBracket
                    | KayoSyntaxKind::TokLBrace
                    | KayoSyntaxKind::TokComma
                    | KayoSyntaxKind::TokSemi
                    | KayoSyntaxKind::TokColon
                    | KayoSyntaxKind::TokEq
                    | KayoSyntaxKind::TokFatArrow
                    | KayoSyntaxKind::TokThinArrow
                    | KayoSyntaxKind::TokBiArrow
                    | KayoSyntaxKind::TokImplies
                    | KayoSyntaxKind::TokPipeGt
                    | KayoSyntaxKind::TokPlus
                    | KayoSyntaxKind::TokMinus
                    | KayoSyntaxKind::TokStar
                    | KayoSyntaxKind::TokSlash
                    | KayoSyntaxKind::TokPercent
                    | KayoSyntaxKind::TokEqEq
                    | KayoSyntaxKind::TokNotEq
                    | KayoSyntaxKind::TokLt
                    | KayoSyntaxKind::TokLe
                    | KayoSyntaxKind::TokGt
                    | KayoSyntaxKind::TokGe
                    | KayoSyntaxKind::TokAndAnd
                    | KayoSyntaxKind::TokOrOr
                    | KayoSyntaxKind::TokAmp
                    | KayoSyntaxKind::TokPipe
                    | KayoSyntaxKind::TokCaret
                    | KayoSyntaxKind::TokShl
                    | KayoSyntaxKind::TokPlusPlus
                    | KayoSyntaxKind::TokBang
            )
        }
    }
}

fn needs_space(
    prev: PrevTok,
    next: KayoSyntaxKind,
    next_text: &str,
    ctx: SpaceCtx,
    next_closes_lambda_pipe: bool,
) -> bool {
    let PrevTok::Token {
        kind: pk,
        text_is_spread_or_kw: pclass,
        was_unary_op,
        closed_lambda_pipe,
        opened_lambda_pipe,
        ..
    } = prev
    else {
        return false;
    };

    if opened_lambda_pipe || next_closes_lambda_pipe {
        return false;
    }
    if closed_lambda_pipe {
        return !matches!(
            next,
            KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokRParen
                | KayoSyntaxKind::TokRBracket
                | KayoSyntaxKind::TokSemi
        );
    }
    if was_unary_op {
        return false;
    }

    // Punctuation that NEVER takes a leading space:
    if matches!(
        next,
        KayoSyntaxKind::TokComma
            | KayoSyntaxKind::TokSemi
            | KayoSyntaxKind::TokColon
            | KayoSyntaxKind::TokColonColon
            | KayoSyntaxKind::TokDot
            | KayoSyntaxKind::TokRParen
            | KayoSyntaxKind::TokRBracket
            | KayoSyntaxKind::TokQuestion
    ) {
        return false;
    }

    // Punctuation that NEVER takes a trailing space:
    if matches!(
        pk,
        KayoSyntaxKind::TokLParen
            | KayoSyntaxKind::TokLBracket
            | KayoSyntaxKind::TokColonColon
            | KayoSyntaxKind::TokHash
            | KayoSyntaxKind::TokBitsBang
    ) {
        return false;
    }

    // `.` (field/method access) has no space after, EXCEPT after `forall ... .` / `exists ... .`!
    if pk == KayoSyntaxKind::TokDot {
        // After `forall x: T.` or `forall m in mid.`, `.` is followed by space before body!
        // Field/method access `a.b` has lowercase ident immediately after `.` when `a` was not quantifier.
        // We check the previous token emitted in `out`: quantifier dots are distinguished via context;
        // Wait: `a.b` never has space after `.` unless `.` closes a quantifier header!
        return false;
    }

    // `..` spread (`..env`, `..Group`): no space after when followed by ident/expr, space after `..` only never needed.
    if pk == KayoSyntaxKind::TokDotDot {
        return matches!(next, KayoSyntaxKind::TokAt);
    }

    // `AngleGroup` (`<T, U>`): zero space before `<`, zero space after `<`, zero space before `>`.
    if ctx == SpaceCtx::Angle {
        if pk == KayoSyntaxKind::TokLt || next == KayoSyntaxKind::TokGt {
            return false;
        }
        if next == KayoSyntaxKind::TokLt {
            return false;
        }
    }

    // `BitsGroup` (`bits![1:2, dst:3]`): zero space around `:`.
    if ctx == SpaceCtx::Bits && pk == KayoSyntaxKind::TokColon {
        return false;
    }

    // `GrammarRule` (`e:Expr`, `args:{Ty ","}+`, `stmts:Stmt+`, `Nt?`):
    if let SpaceCtx::GrammarRule { after_token_kw } = ctx {
        if !after_token_kw && pk == KayoSyntaxKind::TokColon {
            return false;
        }
        if matches!(
            next,
            KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokQuestion
        ) && matches!(
            pk,
            KayoSyntaxKind::TokIdent | KayoSyntaxKind::TokRParen | KayoSyntaxKind::TokRBrace
        ) {
            return false;
        }
    }

    // `(` after callee / constructor / `assert` / `discard` / `)` / `]` / `>` has 0 space.
    if next == KayoSyntaxKind::TokLParen {
        return !matches!(
            (pk, pclass),
            (
                KayoSyntaxKind::TokIdent
                    | KayoSyntaxKind::TokRParen
                    | KayoSyntaxKind::TokRBracket
                    | KayoSyntaxKind::TokGt,
                _
            ) | (KayoSyntaxKind::TokKeyword, PrevWordClass::NoParenSpaceKw)
        );
    }

    // `[` after `#` (`#[skip]`) or `bits!` or machine name (`machine Evm[Hook]` — space before `[` in `machine Evm [Hook]` is fine too,
    // wait: `machine Evm[Hook]` or `machine Evm [Hook]` both parse cleanly; keep space after machine name).
    if next == KayoSyntaxKind::TokLBracket && pk == KayoSyntaxKind::TokHash {
        return false;
    }

    // `)` / `]` / `}` before `(` / `[` already handled; `}` before `,` / `;` handled.
    if pk == KayoSyntaxKind::TokRBrace && next == KayoSyntaxKind::TokRBrace {
        return false;
    }

    // `forall x: T.` / `exists x in xs.` — space after `.` is handled by checking if next is not ident/int?
    // Wait: `forall x: Int. x == x` has `.` after type `Int` or after `list_id` (`in mid.`).
    // Let's handle quantifier `.` accurately via `prev_was_quantifier_dot`? Even simpler:
    let _ = next_text;
    true
}

fn analyze_delim_group(node: &GreenNode) -> (bool, bool, bool, bool) {
    let len = node.children.len();
    if len <= 2 {
        return (false, false, false, false);
    }
    let inner = &node.children[1..len - 1];
    let has_any_comma = inner.iter().any(|el| match el {
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
        }
        GreenElement::Node(_) => false,
    });
    let has_trailing_comma = inner.last().is_some_and(|el| match el {
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
        }
        GreenElement::Node(_) => false,
    });

    let mut has_newline = false;
    let mut has_line_comment = false;

    // Opening delimiter trailing newline / line comment counts as internal!
    if let Some(GreenElement::Token(open)) = node.children.first() {
        if open.has_trailing_newline() {
            has_newline = true;
        }
        if open.trailing.iter().any(|t| t.kind == TriviaKind::LineComment) {
            has_line_comment = true;
        }
    }
    // Only inspect direct child tokens (plus open/close delimiters) so a nested `match { ... }`
    // or `if { ... }` block inside `foo(match x { ... })` does not force `foo(...)` multi-line.
    for el in inner {
        if let GreenElement::Token(t) = el {
            if t.has_leading_newline() || t.has_trailing_newline() {
                has_newline = true;
            }
            if t.has_line_comment() {
                has_line_comment = true;
            }
        }
    }
    // Closing delimiter leading newline / line comment counts as internal!
    if let Some(GreenElement::Token(close)) = node.children.last() {
        if close.has_leading_newline() {
            has_newline = true;
        }
        if close.leading.iter().any(|t| t.kind == TriviaKind::LineComment) {
            has_line_comment = true;
        }
    }

    (has_trailing_comma, has_any_comma, has_newline, has_line_comment)
}

fn token_preceded_by_newline(siblings: &[GreenElement], idx: usize) -> bool {
    if let Some(GreenElement::Token(t)) = siblings.get(idx)
        && t.has_leading_newline()
    {
        return true;
    }
    idx.checked_sub(1)
        .and_then(|pi| siblings.get(pi))
        .and_then(last_token_of_element)
        .is_some_and(GreenToken::has_trailing_newline)
}

fn next_continues_after_block(next_el: Option<&GreenElement>) -> bool {
    let Some(el) = next_el else {
        return false;
    };
    let Some(tok) = first_token_of_element(el) else {
        return false;
    };
    let k = KayoSyntaxKind::from_syntax_kind(tok.kind);
    matches!(
        k,
        Some(
            KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokSemi
                | KayoSyntaxKind::TokDot
                | KayoSyntaxKind::TokQuestion
                | KayoSyntaxKind::TokFatArrow
                | KayoSyntaxKind::TokPipeGt
                | KayoSyntaxKind::TokAndAnd
                | KayoSyntaxKind::TokOrOr
                | KayoSyntaxKind::TokEqEq
                | KayoSyntaxKind::TokNotEq
                | KayoSyntaxKind::TokPlus
                | KayoSyntaxKind::TokMinus
                | KayoSyntaxKind::TokStar
                | KayoSyntaxKind::TokSlash
                | KayoSyntaxKind::TokPlusPlus
                | KayoSyntaxKind::TokRParen
                | KayoSyntaxKind::TokRBracket
        )
    ) || matches!(
        &*tok.text,
        "else" | "where" | "handle" | "with" | "is"
    )
}

fn insert_comma_before_trailing_comment(out: &mut String) {
    // If `out` ended with ` // comment\n`, insert `,` before the trailing ` // comment\n`.
    if out.ends_with('\n')
        && let Some(nl_before) = out[..out.len() - 1].rfind('\n')
    {
        let last_line = &out[nl_before + 1..out.len() - 1];
        if let Some(cpos) = last_line.find(" //") {
            let insert_at = nl_before + 1 + cpos;
            out.insert(insert_at, ',');
            return;
        }
    }
    out.push(',');
}

fn node_has_comments(node: &GreenNode) -> bool {
    node.tokens().iter().any(|t| t.has_comments())
}

fn first_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in &node.children {
        if let Some(t) = first_token_of_element(el) {
            return Some(t);
        }
    }
    None
}

fn last_token(node: &GreenNode) -> Option<&GreenToken> {
    for el in node.children.iter().rev() {
        if let Some(t) = last_token_of_element(el) {
            return Some(t);
        }
    }
    None
}

fn first_token_of_element(el: &GreenElement) -> Option<&GreenToken> {
    match el {
        GreenElement::Token(t) => Some(t),
        GreenElement::Node(n) => first_token(n),
    }
}

fn last_token_of_element(el: &GreenElement) -> Option<&GreenToken> {
    match el {
        GreenElement::Token(t) => Some(t),
        GreenElement::Node(n) => last_token(n),
    }
}

fn write_element_verbatim(out: &mut String, el: &GreenElement) {
    match el {
        GreenElement::Token(t) => t.write_full_text(out),
        GreenElement::Node(n) => n.write_full_text(out),
    }
}

fn block_is_comma_list(node: &GreenNode) -> bool {
    let len = node.children.len();
    if len <= 2 {
        return false;
    }
    let inner = &node.children[1..len - 1];
    let mut has_comma_or_arm = false;
    for el in inner {
        if let GreenElement::Token(t) = el {
            match KayoSyntaxKind::from_syntax_kind(t.kind) {
                Some(KayoSyntaxKind::TokSemi) => return false,
                Some(KayoSyntaxKind::TokKeyword)
                    if matches!(
                        &*t.text,
                        "let"
                            | "emit"
                            | "discard"
                            | "assert"
                            | "fn"
                            | "law"
                            | "rule"
                            | "tapes"
                            | "states"
                            | "remove"
                            | "override"
                            | "precedence"
                            | "format"
                    ) =>
                {
                    return false;
                }
                Some(KayoSyntaxKind::TokFatArrow | KayoSyntaxKind::TokComma) => {
                    has_comma_or_arm = true;
                }
                _ => {}
            }
        }
    }
    has_comma_or_arm
}

fn contains_error_node(node: &GreenNode) -> bool {
    if KayoSyntaxKind::from_syntax_kind(node.kind) == Some(KayoSyntaxKind::Error) {
        return true;
    }
    node.children.iter().any(|el| match el {
        GreenElement::Node(n) => contains_error_node(n),
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokError)
        }
    })
}

fn count_error_nodes(node: &GreenNode) -> usize {
    let self_err = usize::from(
        KayoSyntaxKind::from_syntax_kind(node.kind) == Some(KayoSyntaxKind::Error),
    );
    self_err
        + node
            .children
            .iter()
            .map(|el| match el {
                GreenElement::Node(n) => count_error_nodes(n),
                GreenElement::Token(_) => 0,
            })
            .sum::<usize>()
}

fn token_leading_fmt_toggle(tok: &GreenToken) -> Option<bool> {
    let mut state = None;
    for item in &tok.leading {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(&item.text)
        {
            state = Some(toggle);
        }
    }
    state
}

fn update_fmt_off_from_token(tok: &GreenToken, mut state: bool) -> bool {
    for item in tok.leading.iter().chain(tok.trailing.iter()) {
        if item.is_comment()
            && let Some(toggle) = comment_toggles_fmt(&item.text)
        {
            state = toggle;
        }
    }
    state
}

fn update_fmt_off_from_node(node: &GreenNode, mut state: bool) -> bool {
    for tok in node.tokens() {
        state = update_fmt_off_from_token(&tok, state);
    }
    state
}

fn update_fmt_off_from_element(el: &GreenElement, state: bool) -> bool {
    match el {
        GreenElement::Token(t) => update_fmt_off_from_token(t, state),
        GreenElement::Node(n) => update_fmt_off_from_node(n, state),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FormatOptions, SourceCorpusExclusionCache, expand_smashed_lines, format_range,
        format_source, format_source_detailed, format_source_resilient, is_source_corpus_excluded,
        sort_imports,
    };
    use std::path::Path;

    #[test]
    fn cst_fmt_preserves_hex_literals_pipes_trailing_commas_and_trailing_comments() {
        let src = concat!(
            "// header\n",
            "pub fn demo(x: U8) -> U8 {\n",
            "    let mask = 0xC7; // keep on mask\n",
            "    let env = new Env {\n",
            "        a: 0x01,\n",
            "        b: 0x02,\n",
            "    };\n",
            "    let res = x\n",
            "        |> add_one()\n",
            "        |> mask_with(mask);\n",
            "    res\n",
            "}\n",
        );
        let out = format_source(src).expect("format cleanly");
        assert!(out.contains("0xC7"), "hex literal must survive:\n{out}");
        assert!(out.contains("0x01"), "hex literal must survive:\n{out}");
        assert!(out.contains("|> add_one()"), "pipe operator must survive:\n{out}");
        assert!(
            out.contains("let mask = 0xC7; // keep on mask\n"),
            "trailing comment must stay on same line:\n{out}"
        );
        assert!(
            out.contains("new Env {\n        a: 0x01,\n        b: 0x02,\n    }"),
            "multi-line trailing-comma struct must NOT be smashed:\n{out}"
        );
    }

    #[test]
    fn non_destructive_steering_preserves_multiline_even_if_trailing_comma_omitted() {
        let src = "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2\n    }\n}\n";
        let out = format_source(src).expect("format cleanly");
        assert_eq!(
            out,
            "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2,\n    }\n}\n"
        );
    }

    #[test]
    fn block_trailing_commas_and_fmt_off_and_resilient_and_cleanups_work() {
        // FMT-3: multi-line struct/match trailing commas
        let blk = "struct S {\n    a: U8,\n    b: U8\n}\n\nfn g(x: U8) -> U8 {\n    match x {\n        0 => 1,\n        _ => 2\n    }\n}\n";
        let blk_out = format_source(blk).expect("format block trailing commas");
        assert!(blk_out.contains("b: U8,\n}"), "{blk_out}");
        assert!(blk_out.contains("_ => 2,\n    }"), "{blk_out}");

        // FMT-5: // kayo-fmt: off .. // kayo-fmt: on verbatim region
        let off = concat!(
            "fn a() -> U8 { 1 }\n\n",
            "// kayo-fmt: off\n",
            "fn  table( x : U8 ) -> U8 {   x+1   }\n",
            "// kayo-fmt: on\n\n",
            "fn c() -> U8 { 2 }\n",
        );
        let off_out = format_source(off).expect("format with kayo-fmt: off");
        assert!(off_out.contains("fn  table( x : U8 ) -> U8 {   x+1   }\n"), "{off_out}");
        assert!(off_out.contains("fn c() -> U8 {\n    2\n}\n"), "{off_out}");

        // FMT-4: resilient formatting preserves broken decl while formatting healthy siblings
        let broken = "fn ok(x:U8)->U8{x+1}\n\nfn broken( -> {\n\nfn ok2() -> U8 { 2 }\n";
        let res = format_source_resilient(broken, FormatOptions::default());
        assert!(res.had_errors);
        assert!(res.formatted.contains("fn ok(x: U8) -> U8 {\n    x + 1\n}"), "{}", res.formatted);

        // FMT-4: range formatting only touches selected decl
        let two = "fn a(x:U8)->U8{x+1}\n\nfn b(y:U8)->U8{y+2}\n";
        let b_pos = two.find("fn b").expect("find fn b");
        let edit = format_range(two, b_pos, two.len(), FormatOptions::default())
            .expect("range fmt")
            .expect("should edit fn b");
        assert!(edit.0 >= b_pos - 2);
        assert!(edit.2.contains("fn b(y: U8) -> U8"));

        // FMT-8: expand_smashed_lines + sort_imports
        let crammed = "struct S {\n    alpha_field_one: U64,\n    beta_field_two: U64,\n    gamma_field_three: U64,\n    delta_field_four: U64,\n    epsilon_field_five: U64,\n}\n\nfn f() -> S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
        let (expanded, cnt) = expand_smashed_lines(crammed, FormatOptions::default()).expect("expand");
        assert_eq!(cnt, 1);
        assert!(expanded.contains("alpha_field_one: 1000000000,\n"), "{expanded}");

        let unsorted = "import zeta::{b, a};\nimport alpha::{d, c};\n\nfn f() -> U8 {\n    1\n}\n";
        let (sorted, changed) = sort_imports(unsorted, FormatOptions::default()).expect("sort");
        assert!(changed);
        assert!(sorted.starts_with("import alpha::{c, d};\nimport zeta::{a, b};\n"), "{sorted}");
    }

    #[test]
    fn smashed_line_lint_flags_crammed_struct_but_ignores_u256_constants() {
        let crammed = concat!(
            "fn f() -> S {\n",
            "    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n",
            "}\n",
        );
        let det = format_source_detailed(crammed, FormatOptions::default()).expect("format");
        assert_eq!(det.lints.len(), 1, "expected 1 smashed-line lint: {:?}", det.lints);

        let u256_ok = "fn max_u256() -> U256 {\n    U256::from_int(115792089237316195423570985008687907853269984665640564039457584007913129639935)\n}\n";
        let det2 = format_source_detailed(u256_ok, FormatOptions::default()).expect("format");
        assert!(det2.lints.is_empty(), "U256 literal must not trigger lint");
    }

    #[test]
    fn source_driver_corpus_exclusion_protects_corpus_but_allows_spec() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let corpus_file = repo_root.join("semantics/kayo-lang/corpus/01-wrapping-arith.kayo");
        let spec_file = repo_root.join("semantics/kayo-lang/spec/main.kayo");
        let mut cache = SourceCorpusExclusionCache::new();
        for member in ["private-1/lib.kayo", "diamond-import/main.kayo"] {
            let p = repo_root.join("semantics/kayo-lang/corpus/projects").join(member);
            assert!(cache.is_excluded(&p));
        }
        assert!(is_source_corpus_excluded(&corpus_file));
        assert!(!cache.is_excluded(&spec_file));
    }
}

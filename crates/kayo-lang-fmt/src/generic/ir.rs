#![forbid(unsafe_code)]
//! Flat, 8-byte `Copy` formatting IR (`FmtOp`, `TokenEdges`, `ListSpanMeta`) for the 3-stage
//! CST formatter (`Pass 0: ProdLayoutPlan -> Pass 1: lower.rs -> Pass 2: print.rs`, `FMT-30c`).
//!
//! Design goals:
//! - Zero heap allocations per op: every [`FmtOp`] is strictly 8 bytes (`Copy`), compiler-asserted.
//! - Zero spacing-scope state in Pass 2: named `in:S` scopes, `tight_inside`/`space_inside`, and
//!   `PF_TIGHT` are pre-resolved onto each token's compact 1-byte [`TokenEdges`] during lowering.
//! - Zero retroactive `String::insert_str`: Pass 2 uses a 4-byte `pending_trailing: TokenId`
//!   slot so `SynthSep` emits cleanly BEFORE trailing block comments (`1, /* c */`).
//! - Single-door `kayo-fmt: off`/`on` verbatim handling in Pass 2 across both `Token` and
//!   `BlockClose` ops.

use kayo_lang_core::lang::syntax_tree::{NodeId, TokenId};

/// Pre-resolved spacing override on one edge (left or right) of a lowered token.
///
/// Encoded in 3 bits (`0..=6`) inside [`TokenEdges`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub(crate) enum EdgeSpacing {
    /// No local override: defer to root-scope `root_space_raw` bitmatrix + lexer merge guard.
    #[default]
    Default = 0,
    /// Unconditional no-space (collapsed empty `{}` and empty `space_inside "{" "}"`):
    /// NEVER flipped by `BreakTightPair`.
    ForceNoSpace = 1,
    /// `tight_inside` opener right-edge or closer left-edge (flipped by `BreakTightPair`).
    InsideTight = 2,
    /// `space_inside` non-empty opener right-edge or closer left-edge (always inserts space).
    InsideSpace = 3,
    /// Named `in:S` `space_before` (left-edge) or `space_after` (right-edge).
    ScopeSpace = 4,
    /// Named `in:S` `tight_before`/`tight_around` (left-edge) or `tight_after`/`tight_around`
    /// (right-edge) — flipped by `BreakTightPair`.
    ScopeTight = 5,
    /// Direct token of a `PF_TIGHT` production (`ShallowTight`) — flipped by `BreakTightPair`.
    ShallowTight = 6,
}

impl EdgeSpacing {
    #[inline]
    pub(crate) const fn from_u8(v: u8) -> Self {
        match v & 0b111 {
            1 => Self::ForceNoSpace,
            2 => Self::InsideTight,
            3 => Self::InsideSpace,
            4 => Self::ScopeSpace,
            5 => Self::ScopeTight,
            6 => Self::ShallowTight,
            _ => Self::Default,
        }
    }
}

/// Compact 1-byte packed `(left_edge, right_edge)` spacing overrides on a lowered token.
///
/// Layout:
/// - bits `0..3`: `left_edge` ([`EdgeSpacing`])
/// - bits `3..6`: `right_edge` ([`EdgeSpacing`])
/// - bits `6..8`: reserved flags
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct TokenEdges(u8);

impl TokenEdges {
    pub(crate) const DEFAULT: Self = Self(0);

    #[inline]
    pub(crate) const fn new(left: EdgeSpacing, right: EdgeSpacing) -> Self {
        Self(((left as u8) & 0b111) | (((right as u8) & 0b111) << 3))
    }

    #[inline]
    pub(crate) const fn left(self) -> EdgeSpacing {
        EdgeSpacing::from_u8(self.0)
    }

    #[inline]
    pub(crate) const fn right(self) -> EdgeSpacing {
        EdgeSpacing::from_u8(self.0 >> 3)
    }

    #[inline]
    pub(crate) const fn with_left(self, left: EdgeSpacing) -> Self {
        Self((self.0 & !0b111) | ((left as u8) & 0b111))
    }

    #[inline]
    pub(crate) const fn with_right(self, right: EdgeSpacing) -> Self {
        Self((self.0 & !(0b111 << 3)) | (((right as u8) & 0b111) << 3))
    }
}

/// Compact side-table entry for `FmtOp::ListSpanStart`, carrying source metadata needed ONLY
/// when a single-line steerable list exceeds `SMASHED_LINE_MAX_CHARS`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ListSpanMeta {
    pub(crate) node: NodeId,
    pub(crate) item_count: u32,
    pub(crate) sep_id: u16,
    /// Optional byte offset of the second list item (for `SmashedLineLint.fix`).
    pub(crate) second_item_off: u32,
    pub(crate) has_second_item_off: bool,
}

/// Flat 8-byte `Copy` formatting operation emitted by Pass 1 (`lower.rs`) and executed linearly
/// by Pass 2 (`print.rs`, monomorphized over `Emit | Verify | LintOnly`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FmtOp {
    /// Normal non-trivia CST token with pre-resolved left/right edge spacing overrides.
    Token { id: TokenId, edges: TokenEdges },
    /// Closing delimiter of a multiline block or multiline steerable list (`}`, `)`, `]`):
    /// emits dangling leading comments at current indent, decrements indent, ensures newline,
    /// then emits token text (all gated through the single-door `verbatim_off` check).
    BlockClose { id: TokenId, edges: TokenEdges },
    /// Resilient CPCT+ `Error` subtree passed through verbatim with boundary merge guard.
    ErrorNode { id: NodeId },
    /// `verbatim` directive subtree (leading comments, spacing vs prev, trimmed verbatim text,
    /// and trailing comments of `last_token`).
    VerbatimNode { id: NodeId, edges: TokenEdges },
    /// Synthesized steerable trailing separator (`sep_id` indexes `policy.sep_table`).
    /// Executed BEFORE flushing `pending_trailing` so `1, /* block */` needs zero `insert_str`.
    SynthSep { sep_id: u16 },
    /// Ensures output is at start of a new line (no-op if empty or already at line start).
    Newline,
    /// Ensures a blank line (`\n\n`) unless at start of file or suppressed by `BlockOpenNewline`.
    BlankLine,
    /// Ensures a newline AND marks that a multiline block `{` just opened (`{\n`), suppressing an
    /// immediately following `BlankLine`; cleared by any token, comment, or verbatim emission.
    BlockOpenNewline,
    /// Increases indentation by 1 level (does NOT flush `pending_trailing`).
    Indent,
    /// Decreases indentation by 1 level (does NOT flush `pending_trailing`).
    Dedent,
    /// Opens a single-line steerable list span (`meta_idx` indexes the sink's list-span table).
    ListSpanStart { meta_idx: u32 },
    /// Closes the innermost single-line steerable list span and evaluates `smashed-line` lint.
    ListSpanEnd,
}

const _: () = assert!(std::mem::size_of::<FmtOp>() == 8);

/// Zero-allocation streaming sink consumed directly by Pass 1 (`lower.rs`, `FMT-31`).
///
/// Implemented by `Printer<'a, S>` via a 1-op peephole buffer (streaming directly into
/// `EmitSink`, fail-fast `VerifySink`, or `LintOnlySink` with zero intermediate `Vec<FmtOp>`
/// allocation!).
pub(super) trait OpSink {
    fn op_count(&self) -> usize;
    fn last_op(&self) -> Option<FmtOp>;
    fn last_op_mut(&mut self) -> Option<&mut FmtOp>;
    fn push_op(&mut self, op: FmtOp);
    fn push_list_span(&mut self, meta: ListSpanMeta) -> u32;
    fn coverage_mut(&mut self) -> &mut super::coverage::GenericFmtCoverage;
    #[inline]
    fn aborted(&self) -> bool {
        false
    }
}

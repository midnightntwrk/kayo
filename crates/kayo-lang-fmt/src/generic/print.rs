#![forbid(unsafe_code)]
//! Pass 2 flat-IR linear printer (`print.rs`, `FMT-30c`), monomorphized over three zero-overhead
//! modes (`Emit | Verify | LintOnly`):
//! - Zero spacing-scope state (pre-resolved onto 1-byte [`TokenEdges`] in Pass 1).
//! - Zero retroactive `String::insert_str` (`pending_trailing: TokenId` defers trailing trivia so
//!   `FmtOp::SynthSep` emits cleanly BEFORE trailing block comments: `1, /* block */`).
//! - Single-door `kayo-fmt: off`/`on` verbatim handling across both `Token` and `BlockClose`.

use super::coverage::{GenericFmtCoverage, GenericFmtMutantKind, collect_arena_2d_coverage};
use super::ir::{EdgeSpacing, FmtOp, ListSpanMeta, OpSink, TokenEdges};
use super::lower::{LowerListMode, Lowerer, subtree_may_contain_smashed_list};
use super::policy::{
    CompiledFormatPolicy, RootSpace, TF_DEFAULT_NO_SPACE_AFTER, TF_DEFAULT_NO_SPACE_BEFORE,
    TF_SPACE_AFTER, TF_SPACE_BEFORE, TF_TIGHT_AFTER, TF_TIGHT_BEFORE,
};
use kayo_lang_core::lang::cst::{GRAMMAR_EOF_KIND, GrammarCstResult};
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lint::{
    GIANT_ATOM_MIN_LEN, LintTextEdit, SMASHED_LINE_MAX_CHARS, SmashedLineLint,
    collect_fmt_off_byte_ranges_arena, comment_toggles_fmt, update_fmt_off_from_arena_child,
    update_fmt_off_interior_node,
};
use kayo_lang_core::lang::syntax_tree::{
    ARENA_NO_LR_STATE, ARENA_NO_TOKEN, ArenaChild, NodeId, SyntaxArena, TokenId,
    offset_to_line_col,
};
use kayo_lang_core::lang::trivia::TriviaKind;

const INDENT_WIDTH: usize = 4;

// ---------------------------------------------------------------------------
// Monomorphized output sinks (`Emit | Verify | LintOnly`) over shared `SinkState`
// ---------------------------------------------------------------------------

#[derive(Default)]
struct SinkState {
    non_empty: bool,
    tail_nl: u8,
    char_count: usize,
    newline_count: u32,
}

impl SinkState {
    #[inline]
    const fn is_empty(&self) -> bool {
        !self.non_empty
    }
    #[inline]
    const fn at_line_start(&self) -> bool {
        !self.non_empty || self.tail_nl >= 1
    }
    #[inline]
    const fn ends_with_nl(&self) -> bool {
        self.tail_nl >= 1
    }
    #[inline]
    const fn ends_with_double_nl(&self) -> bool {
        self.tail_nl >= 2
    }
    #[inline]
    fn record_byte(&mut self, b: u8, track_span: bool) {
        self.non_empty = true;
        if b == b'\n' {
            self.tail_nl = (self.tail_nl + 1).min(2);
            if track_span {
                self.newline_count = self.newline_count.saturating_add(1);
            }
        } else {
            self.tail_nl = 0;
        }
        if track_span {
            self.char_count += 1;
        }
    }
    #[inline]
    fn record_str(&mut self, s: &str, track_span: bool) {
        self.non_empty = true;
        self.tail_nl = update_tail_nl(self.tail_nl, s);
        if track_span {
            let (c, nl) = count_chars_and_nls(s);
            self.char_count += c;
            self.newline_count = self.newline_count.saturating_add(nl);
        }
    }
}

trait PrintSink {
    fn state(&self) -> &SinkState;
    fn state_mut(&mut self) -> &mut SinkState;
    fn aborted(&self) -> bool {
        false
    }
    fn write_byte(&mut self, b: u8) -> bool;
    fn write_str(&mut self, s: &str) -> bool;

    #[inline]
    fn is_empty(&self) -> bool {
        self.state().is_empty()
    }
    #[inline]
    fn at_line_start(&self) -> bool {
        self.state().at_line_start()
    }
    #[inline]
    fn ends_with_nl(&self) -> bool {
        self.state().ends_with_nl()
    }
    #[inline]
    fn ends_with_double_nl(&self) -> bool {
        self.state().ends_with_double_nl()
    }
    #[inline]
    fn char_count(&self) -> usize {
        self.state().char_count
    }
    #[inline]
    fn newline_count(&self) -> u32 {
        self.state().newline_count
    }
    #[inline]
    fn push_byte(&mut self, b: u8, track_span: bool) {
        if self.write_byte(b) {
            self.state_mut().record_byte(b, track_span);
        }
    }
    #[inline]
    fn push_str(&mut self, s: &str, track_span: bool) {
        if !s.is_empty() && self.write_str(s) {
            self.state_mut().record_str(s, track_span);
        }
    }
    #[inline]
    fn push_indent_levels(&mut self, levels: usize, track_span: bool) {
        const SPACES: &str = "                                                                ";
        let mut rem = levels * INDENT_WIDTH;
        while rem > 0 {
            let chunk = rem.min(SPACES.len());
            self.push_str(&SPACES[..chunk], track_span);
            rem -= chunk;
        }
    }
    #[inline]
    fn ensure_newline(&mut self, track_span: bool) {
        if !self.at_line_start() {
            self.push_byte(b'\n', track_span);
        }
    }
    #[inline]
    fn ensure_blank_line(&mut self, track_span: bool) {
        if self.is_empty() {
            return;
        }
        self.ensure_newline(track_span);
        if !self.ends_with_double_nl() {
            self.push_byte(b'\n', track_span);
        }
    }
}

#[inline]
fn count_chars_and_nls(s: &str) -> (usize, u32) {
    let chars = if s.is_ascii() {
        s.len()
    } else {
        s.chars().count()
    };
    let mut nls = 0u32;
    for &b in s.as_bytes() {
        if b == b'\n' {
            nls = nls.saturating_add(1);
        }
    }
    (chars, nls)
}

#[inline]
fn update_tail_nl(prev: u8, s: &str) -> u8 {
    let bytes = s.as_bytes();
    let n = bytes.len();
    if n == 0 {
        prev
    } else if bytes[n - 1] != b'\n' {
        0
    } else if n >= 2 {
        if bytes[n - 2] == b'\n' { 2 } else { 1 }
    } else {
        (prev + 1).min(2)
    }
}

struct EmitSink {
    out: String,
    state: SinkState,
}

impl EmitSink {
    fn new(cap: usize) -> Self {
        Self {
            out: String::with_capacity(cap),
            state: SinkState::default(),
        }
    }
}

impl PrintSink for EmitSink {
    #[inline]
    fn state(&self) -> &SinkState {
        &self.state
    }
    #[inline]
    fn state_mut(&mut self) -> &mut SinkState {
        &mut self.state
    }
    #[inline]
    fn write_byte(&mut self, b: u8) -> bool {
        self.out.push(char::from(b));
        true
    }
    #[inline]
    fn write_str(&mut self, s: &str) -> bool {
        self.out.push_str(s);
        true
    }
}

/// Copy-on-write Pass-2 sink (`FMT-32`): verifies emitted bytes against `src` with ZERO heap
/// allocation on clean files, materializing an owned `String` ONLY upon the first diverging byte!
struct VerifyThenEmitSink<'a> {
    src: &'a str,
    pos: usize,
    out: Option<String>,
    state: SinkState,
}

impl<'a> VerifyThenEmitSink<'a> {
    #[inline]
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            out: None,
            state: SinkState::default(),
        }
    }

    #[cold]
    fn materialize(&mut self, extra: usize) -> &mut String {
        let mut buf = String::with_capacity(self.src.len().max(self.pos + extra) + 64);
        buf.push_str(&self.src[..self.pos]);
        self.out.insert(buf)
    }

    #[inline]
    fn into_cow(self) -> std::borrow::Cow<'a, str> {
        match self.out {
            Some(s) => std::borrow::Cow::Owned(s),
            None if self.pos == self.src.len() => std::borrow::Cow::Borrowed(self.src),
            None => std::borrow::Cow::Owned(self.src[..self.pos].to_owned()),
        }
    }
}

impl PrintSink for VerifyThenEmitSink<'_> {
    #[inline]
    fn state(&self) -> &SinkState {
        &self.state
    }
    #[inline]
    fn state_mut(&mut self) -> &mut SinkState {
        &mut self.state
    }
    #[inline]
    fn write_byte(&mut self, b: u8) -> bool {
        if let Some(out) = &mut self.out {
            out.push(char::from(b));
            return true;
        }
        if self.src.as_bytes().get(self.pos) == Some(&b) {
            self.pos += 1;
        } else {
            self.materialize(1).push(char::from(b));
        }
        true
    }
    #[inline]
    fn write_str(&mut self, s: &str) -> bool {
        if let Some(out) = &mut self.out {
            out.push_str(s);
            return true;
        }
        let end = self.pos + s.len();
        if end <= self.src.len() && self.src.as_bytes()[self.pos..end] == *s.as_bytes() {
            self.pos = end;
        } else {
            self.materialize(s.len()).push_str(s);
        }
        true
    }
}

struct VerifySink<'v> {
    target: &'v str,
    pos: usize,
    failed: bool,
    state: SinkState,
}

impl<'v> VerifySink<'v> {
    fn new(target: &'v str) -> Self {
        Self {
            target,
            pos: 0,
            failed: false,
            state: SinkState::default(),
        }
    }

    #[inline]
    const fn matches_exact(&self) -> bool {
        !self.failed && self.pos == self.target.len()
    }
}

impl PrintSink for VerifySink<'_> {
    #[inline]
    fn state(&self) -> &SinkState {
        &self.state
    }
    #[inline]
    fn state_mut(&mut self) -> &mut SinkState {
        &mut self.state
    }
    #[inline]
    fn aborted(&self) -> bool {
        self.failed
    }
    #[inline]
    fn write_byte(&mut self, b: u8) -> bool {
        if self.failed {
            return false;
        }
        if self.target.as_bytes().get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            self.failed = true;
            false
        }
    }
    #[inline]
    fn write_str(&mut self, s: &str) -> bool {
        if self.failed {
            return false;
        }
        let end = self.pos + s.len();
        if end <= self.target.len() && self.target.as_bytes()[self.pos..end] == *s.as_bytes() {
            self.pos = end;
            true
        } else {
            self.failed = true;
            false
        }
    }
}

struct LintOnlySink {
    state: SinkState,
}

impl LintOnlySink {
    fn new() -> Self {
        Self {
            state: SinkState::default(),
        }
    }
}

impl PrintSink for LintOnlySink {
    #[inline]
    fn state(&self) -> &SinkState {
        &self.state
    }
    #[inline]
    fn state_mut(&mut self) -> &mut SinkState {
        &mut self.state
    }
    #[inline]
    fn write_byte(&mut self, _b: u8) -> bool {
        true
    }
    #[inline]
    fn write_str(&mut self, _s: &str) -> bool {
        true
    }
}

// ---------------------------------------------------------------------------
// Streaming Pass-2 Printer (1-op peephole `OpSink`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum CommentEmitMode {
    Leading { allow_inline_block: bool },
    Dangling,
    Eof,
}

#[derive(Clone, Copy)]
struct PrevToken<'a> {
    text: &'a str,
    tid: u16,
    /// LR state `text` was lexed in ([`ARENA_NO_LR_STATE`] for synthesized separators).
    lr_state: u16,
    right_edge: EdgeSpacing,
}

#[derive(Clone, Copy)]
enum LeftBoundary<'a> {
    /// At start of file or immediately after a newline.
    LineStart,
    /// Preceded on the same line by an emitted token.
    Token(PrevToken<'a>),
    /// Preceded on the same line by an inline block comment (active or `/* kayo-fmt: on */`).
    InlineBlockComment {
        prev_tok: Option<PrevToken<'a>>,
        ends_with_ws: bool,
    },
    /// Preceded on the same line by raw verbatim bytes (from `VerbatimOff` or `ErrorNode`).
    VerbatimInline {
        last_tok: Option<&'a str>,
        ends_with_ws: bool,
    },
}

impl<'a> LeftBoundary<'a> {
    #[inline]
    const fn prev_tok(self) -> Option<PrevToken<'a>> {
        match self {
            Self::Token(p) => Some(p),
            Self::InlineBlockComment { prev_tok, .. } => prev_tok,
            Self::LineStart | Self::VerbatimInline { .. } => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingBreak {
    None,
    Newline,
    BlankLine,
}

#[expect(clippy::struct_excessive_bools, reason = "compact Pass-2 streaming printer state flags")]
struct Printer<'a, S: PrintSink> {
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    arena: &'a SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    /// Optional precomputed `off_ranges` (borrowed) or lazily computed only when a list > 140 chars!
    borrowed_off_ranges: Option<&'a [(usize, usize)]>,
    lazy_off_ranges: Option<Vec<(usize, usize)>>,
    sink: S,
    indent: usize,
    left: LeftBoundary<'a>,
    /// 4-byte deferred trailing-comment token (`ARENA_NO_TOKEN` when none pending).
    pending_trailing: u32,
    last_flush_emitted_comment: bool,
    /// `true` immediately after a multiline block `{` + `\n` (suppressing a following `BlankLine`).
    block_open_mark: bool,
    verbatim_off: bool,
    pending_break: PendingBreak,
    /// 1-op peephole slot enabling zero-alloc streaming `OpSink` from Pass 1 (`FMT-31`).
    pending_op: Option<FmtOp>,
    emitted_ops: usize,
    list_spans: Vec<ListSpanMeta>,
    list_stack: Vec<(u32, usize, u32)>,
    lints: Vec<SmashedLineLint>,
    coverage: GenericFmtCoverage,
}

impl<'a, S: PrintSink> Printer<'a, S> {
    #[expect(clippy::too_many_arguments, reason = "internal Pass-2 streaming printer constructor")]
    fn new(
        rt: &'a CompiledGrammarRuntime,
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        src: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        borrowed_off_ranges: Option<&'a [(usize, usize)]>,
        sink: S,
        initial_verbatim_off: bool,
    ) -> Self {
        Self {
            rt,
            cst,
            arena: &cst.arena,
            policy,
            src,
            mutant,
            collect_coverage,
            borrowed_off_ranges,
            lazy_off_ranges: None,
            sink,
            indent: 0,
            left: LeftBoundary::LineStart,
            pending_trailing: ARENA_NO_TOKEN,
            last_flush_emitted_comment: false,
            block_open_mark: false,
            verbatim_off: initial_verbatim_off,
            pending_break: PendingBreak::None,
            pending_op: None,
            emitted_ops: 0,
            list_spans: Vec::new(),
            list_stack: Vec::new(),
            lints: Vec::new(),
            coverage: GenericFmtCoverage::default(),
        }
    }

    fn off_ranges(&mut self) -> &[(usize, usize)] {
        if let Some(r) = self.borrowed_off_ranges {
            return r;
        }
        let arena = self.arena;
        self.lazy_off_ranges
            .get_or_insert_with(|| collect_fmt_off_byte_ranges_arena(arena))
            .as_slice()
    }

    #[inline]
    fn track_span(&self) -> bool {
        !self.list_stack.is_empty()
    }

    #[inline]
    fn effective_indent(&self) -> usize {
        if self.mutant == Some(GenericFmtMutantKind::DropBlockIndent) {
            0
        } else {
            self.indent
        }
    }

    #[inline]
    fn next_non_trivia_text_after(&self, tok: TokenId) -> Option<&'a str> {
        let next_idx = (tok.0 as usize) + 1;
        let next_tok = self.arena.tokens.get(next_idx)?;
        if next_tok.kind == GRAMMAR_EOF_KIND || next_tok.text_len == 0 {
            return None;
        }
        Some(self.arena.token_text(TokenId(tok.0 + 1)))
    }

    /// Flushes `pending_trailing` (if any), emitting trailing comments and updating `verbatim_off`
    /// and `prev` state cleanly.
    fn flush_pending_trailing(&mut self) {
        let raw_id = self.pending_trailing;
        if raw_id == ARENA_NO_TOKEN {
            self.last_flush_emitted_comment = false;
            return;
        }
        self.pending_trailing = ARENA_NO_TOKEN;
        let tok = TokenId(raw_id);
        let t = self.arena.token(tok);
        let drop = self.mutant == Some(GenericFmtMutantKind::DropTrailingComment);
        let mut emitted_any = false;
        let mut emitted_line_comment = false;
        let mut emitted_newline = false;
        let mut in_verbatim_tail = false;
        let mut orig_prev_tok = self.left.prev_tok();
        let track = self.track_span();

        if !drop && t.has_trailing_comment() {
            let src = self.arena.source();
            for &item in self.arena.token_trailing(tok) {
                if in_verbatim_tail {
                    if item.kind == TriviaKind::Newline {
                        self.sink.push_byte(b'\n', track);
                        emitted_newline = true;
                        orig_prev_tok = None;
                        self.left = LeftBoundary::LineStart;
                    } else {
                        let s = item.text(src);
                        self.sink.push_str(s, track);
                        if item.is_comment() && comment_toggles_fmt(s) == Some(false) {
                            self.verbatim_off = false;
                            in_verbatim_tail = false;
                            if item.kind == TriviaKind::LineComment {
                                emitted_line_comment = true;
                            } else {
                                self.left = LeftBoundary::InlineBlockComment {
                                    prev_tok: orig_prev_tok,
                                    ends_with_ws: false,
                                };
                            }
                        } else {
                            self.left = LeftBoundary::VerbatimInline {
                                last_tok: None,
                                ends_with_ws: item.kind == TriviaKind::Whitespace
                                    || s.ends_with([' ', '\t']),
                            };
                        }
                    }
                } else if item.is_comment() {
                    emitted_any = true;
                    let s = item.text(src);
                    let sep = self.rt.comment_sep_before(s);
                    if !sep.is_empty() {
                        self.sink.push_str(sep, track);
                    }
                    self.sink.push_str(s, track);
                    if item.kind == TriviaKind::LineComment {
                        emitted_line_comment = true;
                    }
                    if let Some(toggle) = comment_toggles_fmt(s) {
                        self.verbatim_off = toggle;
                        if toggle {
                            in_verbatim_tail = true;
                            self.left = LeftBoundary::VerbatimInline {
                                last_tok: None,
                                ends_with_ws: false,
                            };
                        } else {
                            self.left = LeftBoundary::InlineBlockComment {
                                prev_tok: self.left.prev_tok(),
                                ends_with_ws: false,
                            };
                        }
                    } else if item.kind == TriviaKind::BlockComment {
                        self.left = LeftBoundary::InlineBlockComment {
                            prev_tok: self.left.prev_tok(),
                            ends_with_ws: false,
                        };
                    }
                }
            }
            if emitted_line_comment && !emitted_newline && !in_verbatim_tail {
                self.sink.push_byte(b'\n', track);
                emitted_newline = true;
            }
        } else if t.has_trailing_comment() {
            let src = self.arena.source();
            for &item in self.arena.token_trailing(tok) {
                if item.is_comment()
                    && let Some(toggle) = comment_toggles_fmt(item.text(src))
                {
                    self.verbatim_off = toggle;
                }
            }
        }
        if emitted_any {
            self.block_open_mark = false;
        }
        if emitted_line_comment || emitted_newline {
            self.left = LeftBoundary::LineStart;
        }
        self.last_flush_emitted_comment = emitted_any;
    }

    #[inline]
    fn decide_space_after_left(
        &mut self,
        next_tid: u16,
        next_text: &str,
        next_left: EdgeSpacing,
        next_tok_for_lookahead: Option<TokenId>,
    ) -> bool {
        match self.left {
            LeftBoundary::LineStart => false,
            LeftBoundary::Token(prev) => self.decide_space(
                prev,
                next_tid,
                next_text,
                next_left,
                next_tok_for_lookahead,
            ),
            LeftBoundary::InlineBlockComment {
                prev_tok,
                ends_with_ws,
            } => {
                if ends_with_ws {
                    return false;
                }
                if let Some(prev) = prev_tok {
                    return self.decide_space(
                        prev,
                        next_tid,
                        next_text,
                        next_left,
                        next_tok_for_lookahead,
                    );
                }
                if matches!(
                    next_left,
                    EdgeSpacing::ForceNoSpace
                        | EdgeSpacing::InsideTight
                        | EdgeSpacing::ShallowTight
                        | EdgeSpacing::ScopeTight
                ) {
                    return false;
                }
                let no_space_before = self
                    .policy
                    .default_term_flags
                    .get(usize::from(next_tid))
                    .is_some_and(|&nf| (nf & TF_DEFAULT_NO_SPACE_BEFORE) != 0);
                !no_space_before
            }
            LeftBoundary::VerbatimInline {
                last_tok,
                ends_with_ws,
            } => {
                if ends_with_ws {
                    return false;
                }
                if let Some(lt) = last_tok {
                    let next2 =
                        next_tok_for_lookahead.and_then(|t| self.next_non_trivia_text_after(t));
                    return self.rt.tokens_merge_under_lexer(lt, next_text, next2);
                }
                false
            }
        }
    }

    /// Maximal-munch guard: `true` iff emitting `next` (then `next2`) directly after `prev` would
    /// re-lex differently under either the context-free lexer or `prev`'s LR state, except for
    /// nested-generic `>` `>` closers (`List<Option<Int>>`), which both `syntax.kayo` and the
    /// Rust parser split in generic type position.
    #[inline]
    fn prev_merges_with(&self, prev: PrevToken<'a>, next_text: &str, next2: Option<&str>) -> bool {
        if self.is_closing_angle_pair(prev, next_text) {
            return false;
        }
        self.rt
            .tokens_merge_under_lexer(prev.text, next_text, next2)
    }

    /// `true` when `prev` and `next_text` are two `>` tokens that every state on `prev`'s
    /// pre-shift reduce chain lexes separately (closing nested generics such as
    /// `List<Option<Int>>`), independent of whether the input wrote `>>` or `> >`.
    ///
    /// A token whose chain switched lex readings carries [`ARENA_NO_LR_STATE`] and never takes
    /// the exemption.
    #[inline]
    fn is_closing_angle_pair(&self, prev: PrevToken<'a>, next_text: &str) -> bool {
        prev.text == ">"
            && next_text == ">"
            && prev.lr_state != ARENA_NO_LR_STATE
            && !self
                .rt
                .tokens_merge_in_chain(prev.lr_state, prev.tid, prev.text, next_text, None)
    }

    /// Resolves exact asymmetric spacing between `prev` and `(next_tid, next_text, next_left)`
    /// with lazy `next2` lookup (only computed when `raw_decision == false`, saving ~70% of
    /// lookahead slices!).
    ///
    /// The decision depends only on the two tokens, their edges, and `prev`'s LR state — never on
    /// the input spacing between them.
    #[inline]
    fn decide_space(
        &mut self,
        prev: PrevToken<'a>,
        next_tid: u16,
        next_text: &str,
        next_left: EdgeSpacing,
        next_tok_for_lookahead: Option<TokenId>,
    ) -> bool {
        if self.collect_coverage {
            self.coverage
                .token_pairs_hit
                .insert((prev.text.to_owned(), next_text.to_owned()));
            if prev.tid != u16::MAX && next_tid != u16::MAX {
                self.coverage.token_term_pairs_hit.insert((prev.tid, next_tid));
            }
        }

        // L1-resident 2-bit fast path when both edges are Default and neither coverage nor mutant is active.
        if !self.collect_coverage
            && self.mutant.is_none()
            && prev.right_edge == EdgeSpacing::Default
            && next_left == EdgeSpacing::Default
            && !(prev.text == ">" && next_text == ">")
            && let Some(mode) = self.policy.root_space_mode(prev.tid, next_tid)
        {
            return match mode {
                RootSpace::Space => true,
                RootSpace::NoSpaceSafe => false,
                RootSpace::NoSpaceCheckMerge => {
                    let next2 =
                        next_tok_for_lookahead.and_then(|t| self.next_non_trivia_text_after(t));
                    self.prev_merges_with(prev, next_text, next2)
                }
            };
        }

        let raw_decision = self.decide_space_raw(prev, next_tid, next_text, next_left);
        if raw_decision {
            return true;
        }
        if self.mutant == Some(GenericFmtMutantKind::DropMaximalMunchGuard) {
            return false;
        }
        if self.policy.root_space_mode(prev.tid, next_tid) == Some(RootSpace::NoSpaceSafe) {
            return false;
        }
        let next2 = next_tok_for_lookahead.and_then(|t| self.next_non_trivia_text_after(t));
        let merges = self.prev_merges_with(prev, next_text, next2);
        if merges && self.collect_coverage {
            let policy = self.policy;
            for h in formed_merge_hazards(&policy.merge_hazards, prev.text, next_text, next2) {
                self.coverage.merge_hazards_hit.insert(h.clone());
            }
        }
        merges
    }

    #[inline]
    fn decide_space_raw(
        &mut self,
        prev: PrevToken<'a>,
        next_tid: u16,
        next_text: &str,
        next_left: EdgeSpacing,
    ) -> bool {
        let break_tight = self.mutant == Some(GenericFmtMutantKind::BreakTightPair);

        // Step 0: Unconditional ForceNoSpace (collapsed `{}` and empty `space_inside "{" "}"`).
        if prev.right_edge == EdgeSpacing::ForceNoSpace || next_left == EdgeSpacing::ForceNoSpace {
            return false;
        }
        // Step 1: InsideTight (either side).
        if prev.right_edge == EdgeSpacing::InsideTight || next_left == EdgeSpacing::InsideTight {
            return break_tight;
        }
        // Step 2: InsideSpace (either side).
        if prev.right_edge == EdgeSpacing::InsideSpace || next_left == EdgeSpacing::InsideSpace {
            return true;
        }
        // Step 3: Previous token's named-scope `after` override.
        match prev.right_edge {
            EdgeSpacing::ScopeSpace => return true,
            EdgeSpacing::ScopeTight => return break_tight,
            _ => {}
        }
        // Step 4: ShallowTight (PF_TIGHT direct tokens, either side).
        if prev.right_edge == EdgeSpacing::ShallowTight || next_left == EdgeSpacing::ShallowTight {
            return break_tight;
        }
        // Step 4.5: `>` `>` closing nested generics (`List<Option<Int>>`), decided by `prev`'s LR
        // state rather than by whether the input happened to write `>>` or `> >`.
        if self.is_closing_angle_pair(prev, next_text) {
            return false;
        }
        // Step 5: Next token's named-scope `before` override.
        match next_left {
            EdgeSpacing::ScopeSpace => return true,
            EdgeSpacing::ScopeTight => return break_tight,
            _ => {}
        }
        // Step 6: Root scope + default spacing, decided by the single compiled `root_space_mode`
        // table in every mode; coverage and the tight-pair mutant only annotate that decision.
        if let Some(mode) = self.policy.root_space_mode(prev.tid, next_tid) {
            if (self.collect_coverage || break_tight)
                && self.annotate_root_scope_decision(prev.tid, next_tid, prev.text, next_text)
            {
                return break_tight;
            }
            return mode == RootSpace::Space;
        }
        if let (Some(&pf), Some(&nf)) = (
            self.policy.default_term_flags.get(usize::from(prev.tid)),
            self.policy.default_term_flags.get(usize::from(next_tid)),
        ) {
            return !((nf & TF_DEFAULT_NO_SPACE_BEFORE) != 0
                || (pf & TF_DEFAULT_NO_SPACE_AFTER) != 0);
        }
        !(matches!(next_text, "," | ";" | ")" | "]") || matches!(prev.text, "(" | "["))
    }

    /// Classifies which root-scope directive compiled the `root_space_raw` bit for
    /// `(prev_tid, next_tid)` (mirroring the bit compiler's precedence exactly), records it as a
    /// coverage hit when collecting coverage, and returns `true` iff that directive was a tight one.
    fn annotate_root_scope_decision(
        &mut self,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
    ) -> bool {
        let root_tf = &self.policy.scopes[0].term_flags;
        let (Some(&pf), Some(&nf)) = (
            root_tf.get(usize::from(prev_tid)),
            root_tf.get(usize::from(next_tid)),
        ) else {
            return false;
        };
        let (verb, lit, tight) = if (nf & TF_SPACE_BEFORE) != 0 {
            ("space_before", next, false)
        } else if (pf & TF_SPACE_AFTER) != 0 {
            ("space_after", prev, false)
        } else if (nf & TF_TIGHT_BEFORE) != 0 {
            ("tight_before", next, true)
        } else if (pf & TF_TIGHT_AFTER) != 0 {
            ("tight_after", prev, true)
        } else {
            return false;
        };
        if self.collect_coverage {
            self.coverage.directives_hit.insert(format!("{verb}:{lit}"));
            if tight {
                self.coverage
                    .directives_hit
                    .insert(format!("tight_around:{lit}"));
            }
        }
        tight
    }

    /// Unified item-by-item leading / dangling / EOF trivia state machine.
    ///
    /// Transitions `self.verbatim_off` at the exact `ArenaTrivia` comment item that carries
    /// `kayo-fmt: off` or `kayo-fmt: on` — never collapsing a token's leading slice into a single
    /// scalar toggle, and never stripping newlines retroactively with `strip_one`.
    #[expect(
        clippy::too_many_lines,
        reason = "unified item-by-item active/verbatim leading trivia state machine"
    )]
    fn emit_leading_trivia(&mut self, tok: TokenId, mode: CommentEmitMode) {
        let t = self.arena.token(tok);
        if !self.verbatim_off && !t.has_leading_comment() {
            return;
        }
        let src = self.arena.source();
        let track = self.track_span();
        let ind = self.effective_indent();
        let leading = self.arena.token_leading(tok);
        let mut prev_was_comment = false;
        let mut prev_was_inline_on = false;
        let mut newlines_since_comment = 0usize;

        let mut li = 0usize;
        while li < leading.len() {
            let item = leading[li];
            if self.verbatim_off {
                if item.kind == TriviaKind::Newline {
                    self.sink.push_byte(b'\n', track);
                    self.left = LeftBoundary::LineStart;
                    self.block_open_mark = false;
                    li += 1;
                    continue;
                }
                // Indentation whitespace immediately preceding an own-line `kayo-fmt: on` comment
                // belongs to the `on` directive's canonical line, not the verbatim interior.
                if item.kind == TriviaKind::Whitespace && self.sink.at_line_start() {
                    let mut scan = li + 1;
                    while scan < leading.len() && leading[scan].kind == TriviaKind::Whitespace {
                        scan += 1;
                    }
                    if leading.get(scan).is_some_and(|next| {
                        next.is_comment() && comment_toggles_fmt(next.text(src)) == Some(false)
                    }) {
                        li = scan;
                        continue;
                    }
                }
                let text = item.text(src);
                if item.is_comment() && comment_toggles_fmt(text) == Some(false) {
                    self.verbatim_off = false;
                    if self.sink.at_line_start() {
                        // Never flush `pending_break` BEFORE an own-line `kayo-fmt: on` comment:
                        // doing so injects a blank line INSIDE the `[off, on)` verbatim region!
                        // Flush immediately AFTER `kayo-fmt: on\n` for regular leading tokens so
                        // subsequent doc comments stay attached to their declaration, and discard
                        // any queued break before `}` or EOF (`Dangling` / `Eof`).
                        if !text.as_bytes().first().is_some_and(u8::is_ascii_whitespace) {
                            self.sink.push_indent_levels(ind, track);
                        }
                        self.sink.push_str(text, track);
                        self.sink.push_byte(b'\n', track);
                        self.left = LeftBoundary::LineStart;
                        self.block_open_mark = false;
                        match mode {
                            CommentEmitMode::Leading { .. } => {
                                self.flush_pending_break();
                            }
                            CommentEmitMode::Eof | CommentEmitMode::Dangling => {
                                self.pending_break = PendingBreak::None;
                            }
                        }
                        prev_was_comment = true;
                        prev_was_inline_on = false;
                        newlines_since_comment = 0;
                    } else {
                        self.pending_break = PendingBreak::None;
                        self.sink.push_str(text, track);
                        if item.kind == TriviaKind::LineComment {
                            self.sink.push_byte(b'\n', track);
                            self.left = LeftBoundary::LineStart;
                            prev_was_inline_on = false;
                        } else {
                            self.left = LeftBoundary::InlineBlockComment {
                                prev_tok: self.left.prev_tok(),
                                ends_with_ws: false,
                            };
                            prev_was_inline_on = true;
                        }
                        prev_was_comment = true;
                        newlines_since_comment = 0;
                        self.block_open_mark = false;
                    }
                    li += 1;
                    continue;
                }
                self.sink.push_str(text, track);
                self.block_open_mark = false;
                self.left = LeftBoundary::VerbatimInline {
                    last_tok: None,
                    ends_with_ws: item.kind == TriviaKind::Whitespace
                        || text.ends_with([' ', '\t']),
                };
                li += 1;
                continue;
            }

            // Active mode
            if item.is_newline() {
                if prev_was_inline_on && !self.sink.at_line_start() {
                    self.sink.push_byte(b'\n', track);
                    self.left = LeftBoundary::LineStart;
                    prev_was_inline_on = false;
                }
                newlines_since_comment += 1;
            } else if item.is_comment() {
                let text = item.text(src);
                let toggle = comment_toggles_fmt(text);
                let has_following_nl = leading[li + 1..].iter().any(|next| next.is_newline());
                if let CommentEmitMode::Leading {
                    allow_inline_block: true,
                } = mode
                    && item.kind == TriviaKind::BlockComment
                    && !self.sink.at_line_start()
                    && newlines_since_comment == 0
                    && !has_following_nl
                    && !text.contains('\n')
                {
                    let sep = self.rt.comment_sep_before(text);
                    if !sep.is_empty() {
                        self.sink.push_str(sep, track);
                    }
                    self.sink.push_str(text, track);
                    self.block_open_mark = false;
                    prev_was_inline_on = false;
                    if toggle == Some(true) {
                        self.verbatim_off = true;
                        self.pending_break = PendingBreak::None;
                        self.left = LeftBoundary::VerbatimInline {
                            last_tok: None,
                            ends_with_ws: false,
                        };
                    } else {
                        self.left = LeftBoundary::InlineBlockComment {
                            prev_tok: self.left.prev_tok(),
                            ends_with_ws: false,
                        };
                        prev_was_comment = true;
                        newlines_since_comment = 0;
                    }
                    li += 1;
                    continue;
                }
                prev_was_inline_on = false;
                let want_blank = match mode {
                    CommentEmitMode::Dangling => prev_was_comment && newlines_since_comment >= 2,
                    CommentEmitMode::Leading { .. } | CommentEmitMode::Eof => {
                        if prev_was_comment {
                            newlines_since_comment >= 2
                        } else {
                            newlines_since_comment >= 1 && !self.sink.is_empty()
                        }
                    }
                };
                let suppress_block_open = matches!(mode, CommentEmitMode::Leading { .. })
                    && (self.sink.is_empty() || self.block_open_mark);
                if want_blank && !suppress_block_open {
                    self.sink.ensure_blank_line(track);
                } else {
                    self.sink.ensure_newline(track);
                }
                if !text.as_bytes().first().is_some_and(u8::is_ascii_whitespace) {
                    self.sink.push_indent_levels(ind, track);
                }
                self.sink.push_str(text, track);
                self.block_open_mark = false;
                if toggle == Some(true) {
                    // Enter verbatim mode immediately: any trailing `\n` / whitespace / comments
                    // after `kayo-fmt: off` in this leading slice will now emit verbatim.
                    self.verbatim_off = true;
                    self.pending_break = PendingBreak::None;
                    self.left = LeftBoundary::VerbatimInline {
                        last_tok: None,
                        ends_with_ws: false,
                    };
                } else {
                    self.sink.push_byte(b'\n', track);
                    self.left = LeftBoundary::LineStart;
                    prev_was_comment = true;
                    newlines_since_comment = 0;
                }
            }
            li += 1;
        }

        if !self.verbatim_off
            && matches!(mode, CommentEmitMode::Leading { .. })
            && prev_was_comment
            && newlines_since_comment >= 2
        {
            self.sink.ensure_blank_line(track);
            self.left = LeftBoundary::LineStart;
        }
    }

    /// Emits `tok`'s trailing trivia item-by-item when `tok` itself was emitted in `verbatim_off`
    /// mode (preserving CRLF-safe interior bytes while cleanly resuming active mode immediately
    /// after an inline `/* kayo-fmt: on */` without leaking trailing spaces).
    fn emit_verbatim_trailing_trivia(&mut self, tok: TokenId, prev_tok: PrevToken<'a>) {
        let src = self.arena.source();
        let track = self.track_span();
        let mut emitted_line_comment = false;
        let mut emitted_newline = false;
        for &item in self.arena.token_trailing(tok) {
            if self.verbatim_off {
                if item.kind == TriviaKind::Newline {
                    self.sink.push_byte(b'\n', track);
                    self.left = LeftBoundary::LineStart;
                    emitted_newline = true;
                } else {
                    let s = item.text(src);
                    self.sink.push_str(s, track);
                    if item.is_comment() && comment_toggles_fmt(s) == Some(false) {
                        self.verbatim_off = false;
                        if item.kind == TriviaKind::LineComment {
                            emitted_line_comment = true;
                        } else {
                            self.left = LeftBoundary::InlineBlockComment {
                                prev_tok: Some(prev_tok),
                                ends_with_ws: false,
                            };
                        }
                    } else {
                        self.left = LeftBoundary::VerbatimInline {
                            last_tok: None,
                            ends_with_ws: item.kind == TriviaKind::Whitespace
                                || s.ends_with([' ', '\t']),
                        };
                    }
                }
            } else if item.is_comment() {
                let s = item.text(src);
                let sep = self.rt.comment_sep_before(s);
                if !sep.is_empty() {
                    self.sink.push_str(sep, track);
                }
                self.sink.push_str(s, track);
                if item.kind == TriviaKind::LineComment {
                    emitted_line_comment = true;
                }
                if let Some(toggle) = comment_toggles_fmt(s) {
                    self.verbatim_off = toggle;
                    if toggle {
                        self.left = LeftBoundary::VerbatimInline {
                            last_tok: None,
                            ends_with_ws: false,
                        };
                    } else {
                        self.left = LeftBoundary::InlineBlockComment {
                            prev_tok: Some(prev_tok),
                            ends_with_ws: false,
                        };
                    }
                } else if item.kind == TriviaKind::BlockComment {
                    self.left = LeftBoundary::InlineBlockComment {
                        prev_tok: Some(prev_tok),
                        ends_with_ws: false,
                    };
                }
            }
        }
        if emitted_line_comment && !emitted_newline && !self.verbatim_off {
            self.sink.push_byte(b'\n', track);
            self.left = LeftBoundary::LineStart;
        }
    }

    /// Single-door token emitter handling BOTH `FmtOp::Token` and `FmtOp::BlockClose` —
    /// guarantees `kayo-fmt: off`/`on` can NEVER be bypassed on closing braces (`FMT-30b`/`30c`)!
    fn emit_token_op(&mut self, id: TokenId, edges: TokenEdges, is_block_close: bool) {
        self.flush_pending_trailing();

        let t = *self.arena.token(id);
        let lead_mode = if t.kind == GRAMMAR_EOF_KIND {
            CommentEmitMode::Eof
        } else if is_block_close {
            CommentEmitMode::Dangling
        } else {
            CommentEmitMode::Leading {
                allow_inline_block: !self.sink.at_line_start(),
            }
        };

        self.emit_leading_trivia(id, lead_mode);

        if self.verbatim_off {
            if is_block_close {
                self.indent = self.indent.saturating_sub(1);
            }
            let track = self.track_span();
            let text = self.arena.token_text(id);
            if !text.is_empty() {
                self.sink.push_str(text, track);
                self.left = LeftBoundary::VerbatimInline {
                    last_tok: Some(text),
                    ends_with_ws: false,
                };
            }
            let prev_tok = PrevToken {
                text,
                tid: t.term_id,
                lr_state: t.lr_state,
                right_edge: edges.right(),
            };
            self.emit_verbatim_trailing_trivia(id, prev_tok);
            self.block_open_mark = false;
            self.pending_break = PendingBreak::None;
            return;
        }

        if t.kind == GRAMMAR_EOF_KIND {
            self.pending_break = PendingBreak::None;
            self.left = LeftBoundary::LineStart;
            return;
        }

        let track = self.track_span();
        if is_block_close {
            self.indent = self.indent.saturating_sub(1);
            self.sink.ensure_newline(track);
            self.left = LeftBoundary::LineStart;
            self.block_open_mark = false;
            if self.sink.at_line_start() {
                self.sink.push_indent_levels(self.effective_indent(), track);
            }
            let text = self.arena.token_text(id);
            self.sink.push_str(text, track);
            self.left = LeftBoundary::Token(PrevToken {
                text,
                tid: t.term_id,
                lr_state: t.lr_state,
                right_edge: edges.right(),
            });
            if t.has_trailing_comment() {
                self.pending_trailing = id.0;
            }
            return;
        }

        let text = self.arena.token_text(id);
        if self.sink.at_line_start() {
            self.sink.push_indent_levels(self.effective_indent(), track);
        } else if self.decide_space_after_left(t.term_id, text, edges.left(), Some(id)) {
            self.sink.push_byte(b' ', track);
        }

        self.sink.push_str(text, track);
        self.block_open_mark = false;
        self.left = LeftBoundary::Token(PrevToken {
            text,
            tid: t.term_id,
            lr_state: t.lr_state,
            right_edge: edges.right(),
        });
        if t.has_trailing_comment() {
            self.pending_trailing = id.0;
        }
    }

    fn flush_pending_break(&mut self) {
        let pb = self.pending_break;
        self.pending_break = PendingBreak::None;
        let track = self.track_span();
        match pb {
            PendingBreak::BlankLine => {
                if self.block_open_mark {
                    self.sink.ensure_newline(track);
                } else {
                    self.sink.ensure_blank_line(track);
                }
                self.left = LeftBoundary::LineStart;
            }
            PendingBreak::Newline => {
                self.sink.ensure_newline(track);
                self.left = LeftBoundary::LineStart;
            }
            PendingBreak::None => {}
        }
    }

    /// Emits `node` full verbatim text while normalizing `\r\n` ONLY on `TriviaKind::Newline`
    /// items (used by `emit_error_node`).
    fn emit_node_verbatim_crlf_safe(&mut self, node: NodeId) {
        let n = *self.arena.node(node);
        if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
            return;
        }
        let raw = self.arena.node_full_text(node);
        let track = self.track_span();
        if !raw.contains('\r') {
            self.sink.push_str(raw, track);
            return;
        }
        let src = self.arena.source();
        for tidx in n.first_tok..=n.last_tok {
            let tid = TokenId(tidx);
            for &item in self.arena.token_leading(tid) {
                if item.kind == TriviaKind::Newline {
                    self.sink.push_byte(b'\n', track);
                } else {
                    self.sink.push_str(item.text(src), track);
                }
            }
            self.sink.push_str(self.arena.token_text(tid), track);
            for &item in self.arena.token_trailing(tid) {
                if item.kind == TriviaKind::Newline {
                    self.sink.push_byte(b'\n', track);
                } else {
                    self.sink.push_str(item.text(src), track);
                }
            }
        }
    }

    /// Emits `node` trimmed range (used by active `VerbatimNode`) while normalizing `\r\n` ONLY on
    /// `TriviaKind::Newline` items (`FMT-31`).
    fn emit_node_trimmed_crlf_safe(&mut self, node: NodeId) {
        let (ts, te) = self.arena.node_trimmed_range(node);
        let trimmed = &self.src[ts..te];
        let track = self.track_span();
        if !trimmed.contains('\r') {
            self.sink.push_str(trimmed, track);
            return;
        }
        let n = *self.arena.node(node);
        if n.first_tok == ARENA_NO_TOKEN || n.last_tok == ARENA_NO_TOKEN {
            return;
        }
        let src = self.arena.source();
        for tidx in n.first_tok..=n.last_tok {
            let tid = TokenId(tidx);
            if tidx > n.first_tok {
                for &item in self.arena.token_leading(tid) {
                    if item.kind == TriviaKind::Newline {
                        self.sink.push_byte(b'\n', track);
                    } else {
                        self.sink.push_str(item.text(src), track);
                    }
                }
            }
            self.sink.push_str(self.arena.token_text(tid), track);
            if tidx < n.last_tok {
                for &item in self.arena.token_trailing(tid) {
                    if item.kind == TriviaKind::Newline {
                        self.sink.push_byte(b'\n', track);
                    } else {
                        self.sink.push_str(item.text(src), track);
                    }
                }
            }
        }
    }

    fn emit_error_node(&mut self, node: NodeId) {
        // 0-token CPCT+ `Insert` ghost nodes have zero source bytes; never flush trailing trivia
        // or clobber `self.left` / `block_open_mark` on an empty ghost!
        let Some(first_err_tok) = self.arena.first_token(node) else {
            return;
        };
        self.flush_pending_trailing();
        let track = self.track_span();
        if self.arena.token(first_err_tok).lead_len == 0 {
            let next_text = self.arena.token_text(first_err_tok);
            let merges = match self.left {
                LeftBoundary::Token(p) => {
                    let next2 = self.next_non_trivia_text_after(first_err_tok);
                    self.prev_merges_with(p, next_text, next2)
                }
                LeftBoundary::VerbatimInline {
                    last_tok: Some(pt),
                    ends_with_ws: false,
                } => {
                    let next2 = self.next_non_trivia_text_after(first_err_tok);
                    self.rt.tokens_merge_under_lexer(pt, next_text, next2)
                }
                LeftBoundary::LineStart
                | LeftBoundary::InlineBlockComment { .. }
                | LeftBoundary::VerbatimInline { .. } => false,
            };
            if merges {
                self.sink.push_byte(b' ', track);
            }
        }
        let raw = self.arena.node_full_text(node);
        self.emit_node_verbatim_crlf_safe(node);
        self.block_open_mark = false;
        let prev_off = self.verbatim_off;
        self.verbatim_off =
            update_fmt_off_from_arena_child(self.arena, ArenaChild::node(node), prev_off);
        if prev_off && !self.verbatim_off {
            self.pending_break = PendingBreak::None;
        }
        if raw.ends_with('\n') || raw.ends_with('\r') {
            self.left = LeftBoundary::LineStart;
        } else if let Some(last_tok) = self.arena.last_token(node) {
            let lt = self.arena.token(last_tok);
            if lt.trail_len > 0 {
                self.left = LeftBoundary::VerbatimInline {
                    last_tok: None,
                    ends_with_ws: raw.ends_with([' ', '\t']),
                };
            } else {
                self.left = LeftBoundary::Token(PrevToken {
                    text: self.arena.token_text(last_tok),
                    tid: lt.term_id,
                    lr_state: lt.lr_state,
                    right_edge: EdgeSpacing::Default,
                });
            }
        } else {
            self.left = LeftBoundary::LineStart;
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles verbatim-off and active-verbatim node emission with interior toggle tracking"
    )]
    fn emit_verbatim_node(&mut self, node: NodeId, edges: TokenEdges) {
        self.flush_pending_trailing();
        let Some(first) = self.arena.first_token(node) else {
            return;
        };
        let last = self.arena.last_token(node).unwrap_or(first);
        self.emit_leading_trivia(
            first,
            CommentEmitMode::Leading {
                allow_inline_block: !self.sink.at_line_start(),
            },
        );
        if self.verbatim_off {
            let track = self.track_span();
            let src = self.arena.source();
            for tidx in first.0..=last.0 {
                let tid = TokenId(tidx);
                if tidx > first.0 {
                    for &item in self.arena.token_leading(tid) {
                        if item.kind == TriviaKind::Newline {
                            self.sink.push_byte(b'\n', track);
                            self.left = LeftBoundary::LineStart;
                        } else {
                            let s = item.text(src);
                            self.sink.push_str(s, track);
                            if item.is_comment()
                                && let Some(toggle) = comment_toggles_fmt(s)
                            {
                                self.verbatim_off = toggle;
                            }
                            self.left = LeftBoundary::VerbatimInline {
                                last_tok: None,
                                ends_with_ws: item.kind == TriviaKind::Whitespace
                                    || s.ends_with([' ', '\t']),
                            };
                        }
                    }
                }
                let txt = self.arena.token_text(tid);
                self.sink.push_str(txt, track);
                let tk = *self.arena.token(tid);
                let ptok = PrevToken {
                    text: txt,
                    tid: tk.term_id,
                    lr_state: tk.lr_state,
                    right_edge: if tidx == last.0 {
                        edges.right()
                    } else {
                        EdgeSpacing::Default
                    },
                };
                self.left = LeftBoundary::VerbatimInline {
                    last_tok: Some(txt),
                    ends_with_ws: false,
                };
                if tidx == last.0 {
                    if self.verbatim_off {
                        self.emit_verbatim_trailing_trivia(tid, ptok);
                    } else {
                        self.left = LeftBoundary::Token(ptok);
                        if tk.has_trailing_comment() {
                            self.pending_trailing = tid.0;
                        }
                    }
                } else {
                    for &item in self.arena.token_trailing(tid) {
                        if item.kind == TriviaKind::Newline {
                            self.sink.push_byte(b'\n', track);
                            self.left = LeftBoundary::LineStart;
                        } else {
                            let s = item.text(src);
                            self.sink.push_str(s, track);
                            if item.is_comment()
                                && let Some(toggle) = comment_toggles_fmt(s)
                            {
                                self.verbatim_off = toggle;
                            }
                            self.left = LeftBoundary::VerbatimInline {
                                last_tok: None,
                                ends_with_ws: item.kind == TriviaKind::Whitespace
                                    || s.ends_with([' ', '\t']),
                            };
                        }
                    }
                }
            }
            self.block_open_mark = false;
            self.pending_break = PendingBreak::None;
            return;
        }
        let track = self.track_span();
        let first_text = self.arena.token_text(first);
        let first_tid = self.arena.token(first).term_id;
        if self.sink.at_line_start() {
            self.sink.push_indent_levels(self.effective_indent(), track);
        } else if self.decide_space_after_left(first_tid, first_text, edges.left(), Some(first)) {
            self.sink.push_byte(b' ', track);
        }
        self.emit_node_trimmed_crlf_safe(node);
        self.block_open_mark = false;
        let interior_off = update_fmt_off_interior_node(self.arena, node, self.verbatim_off);
        let lt = *self.arena.token(last);
        let last_ptok = PrevToken {
            text: self.arena.token_text(last),
            tid: lt.term_id,
            lr_state: lt.lr_state,
            right_edge: edges.right(),
        };
        if !self.verbatim_off && interior_off {
            self.verbatim_off = true;
            self.left = LeftBoundary::VerbatimInline {
                last_tok: Some(last_ptok.text),
                ends_with_ws: false,
            };
            self.emit_verbatim_trailing_trivia(last, last_ptok);
            self.pending_trailing = ARENA_NO_TOKEN;
            self.pending_break = PendingBreak::None;
            return;
        }
        self.verbatim_off = interior_off;
        self.left = LeftBoundary::Token(last_ptok);
        if lt.has_trailing_comment() {
            self.pending_trailing = last.0;
        }
    }

    #[expect(clippy::too_many_lines, reason = "streaming Pass-2 dispatch over all 11 FmtOp variants")]
    fn exec_op(&mut self, op: FmtOp, next_is_synth_sep: bool) {
        if self.sink.aborted() {
            return;
        }
        match op {
            FmtOp::Token { id, edges } => {
                self.emit_token_op(id, edges, false);
            }
            FmtOp::BlockClose { id, edges } => {
                self.emit_token_op(id, edges, true);
            }
            FmtOp::ErrorNode { id } => {
                self.emit_error_node(id);
            }
            FmtOp::VerbatimNode { id, edges } => {
                self.emit_verbatim_node(id, edges);
            }
            FmtOp::SynthSep { sep_id } => {
                if self.verbatim_off {
                    return;
                }
                let sep = self.policy.sep_text(sep_id);
                let sep_tid = self.policy.sep_tid(sep_id);
                if self.mutant == Some(GenericFmtMutantKind::DropTrailingSepBeforeComment) {
                    self.flush_pending_trailing();
                }
                let track = self.track_span();
                if self.sink.at_line_start() {
                    self.sink.push_indent_levels(self.effective_indent(), track);
                } else if self.decide_space_after_left(sep_tid, sep, EdgeSpacing::Default, None) {
                    self.sink.push_byte(b' ', track);
                }
                self.sink.push_str(sep, track);
                self.block_open_mark = false;
                self.left = LeftBoundary::Token(PrevToken {
                    text: sep,
                    tid: sep_tid,
                    lr_state: ARENA_NO_LR_STATE,
                    right_edge: EdgeSpacing::Default,
                });
            }
            FmtOp::Newline => {
                self.flush_pending_trailing();
                if self.verbatim_off {
                    if self.pending_break == PendingBreak::None {
                        self.pending_break = PendingBreak::Newline;
                    }
                    return;
                }
                let track = self.track_span();
                self.sink.ensure_newline(track);
                self.left = LeftBoundary::LineStart;
            }
            FmtOp::BlankLine => {
                self.flush_pending_trailing();
                if self.verbatim_off {
                    self.pending_break = PendingBreak::BlankLine;
                    return;
                }
                if self.block_open_mark {
                    return;
                }
                let track = self.track_span();
                self.sink.ensure_blank_line(track);
                self.left = LeftBoundary::LineStart;
            }
            FmtOp::BlockOpenNewline => {
                self.flush_pending_trailing();
                if self.verbatim_off {
                    if self.pending_break == PendingBreak::None {
                        self.pending_break = PendingBreak::Newline;
                    }
                    return;
                }
                let track = self.track_span();
                self.sink.ensure_newline(track);
                self.left = LeftBoundary::LineStart;
                if !self.last_flush_emitted_comment {
                    self.block_open_mark = true;
                }
            }
            FmtOp::Indent => {
                self.indent += 1;
            }
            FmtOp::Dedent => {
                self.indent = self.indent.saturating_sub(1);
            }
            FmtOp::ListSpanStart { meta_idx } => {
                self.flush_pending_trailing();
                let leading_indent = if self.sink.at_line_start() {
                    self.effective_indent().saturating_mul(INDENT_WIDTH)
                } else {
                    0
                };
                self.list_stack.push((
                    meta_idx,
                    self.sink.char_count().saturating_add(leading_indent),
                    self.sink.newline_count(),
                ));
            }
            FmtOp::ListSpanEnd => {
                let (extra_chars, extra_nls) = if next_is_synth_sep {
                    self.measure_pending_trailing()
                } else {
                    self.flush_pending_trailing();
                    (0, 0)
                };
                if let Some((meta_idx, start_chars, start_nls)) = self.list_stack.pop()
                    && let Some(&meta) = self.list_spans.get(meta_idx as usize)
                {
                    let end_nls = self.sink.newline_count().saturating_add(extra_nls);
                    let rendered_width = self
                        .sink
                        .char_count()
                        .saturating_add(extra_chars)
                        .saturating_sub(start_chars);
                    if end_nls == start_nls && rendered_width > SMASHED_LINE_MAX_CHARS {
                        let (ts, te) = self.arena.node_trimmed_range(meta.node);
                        let inside_fmt_off =
                            self.off_ranges().iter().any(|&(os, oe)| ts < oe && te > os);
                        if !inside_fmt_off && !has_giant_token(self.arena, meta.node) {
                            let (line, col) = offset_to_line_col(self.src, ts);
                            let fix = meta.has_second_item_off.then(|| LintTextEdit {
                                start: meta.second_item_off as usize,
                                end: meta.second_item_off as usize,
                                replacement: "\n".to_owned(),
                            });
                            let kind_name =
                                self.cst.kind_name(self.arena.node(meta.node).kind);
                            let sep = self.policy.sep_text(meta.sep_id);
                            let len = meta.item_count as usize;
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
        }
    }

    fn finish(&mut self) {
        if let Some(prev) = self.pending_op.take() {
            self.exec_op(prev, false);
        }
        self.flush_pending_trailing();
    }

    fn measure_pending_trailing(&self) -> (usize, u32) {
        let raw_id = self.pending_trailing;
        if raw_id == ARENA_NO_TOKEN
            || self.mutant == Some(GenericFmtMutantKind::DropTrailingComment)
        {
            return (0, 0);
        }
        let tok = TokenId(raw_id);
        let t = self.arena.token(tok);
        if !t.has_trailing_comment() {
            return (0, 0);
        }
        let src = self.arena.source();
        let mut chars = 0usize;
        let mut nls = 0u32;
        let mut has_line = false;
        let mut emitted_newline = false;
        let mut in_verbatim_tail = false;
        for &item in self.arena.token_trailing(tok) {
            if in_verbatim_tail {
                if item.kind == TriviaKind::Newline {
                    chars += 1;
                    nls = nls.saturating_add(1);
                    emitted_newline = true;
                } else {
                    let s = item.text(src);
                    let (c, nl) = count_chars_and_nls(s);
                    chars += c;
                    nls = nls.saturating_add(nl);
                    if item.is_comment() && comment_toggles_fmt(s) == Some(false) {
                        in_verbatim_tail = false;
                        if item.kind == TriviaKind::LineComment {
                            has_line = true;
                        }
                    }
                }
            } else if item.is_comment() {
                let s = item.text(src);
                let (c, nl) = count_chars_and_nls(s);
                let sep = self.rt.comment_sep_before(s).len();
                chars += sep + c;
                nls = nls.saturating_add(nl);
                if item.kind == TriviaKind::LineComment {
                    has_line = true;
                }
                if comment_toggles_fmt(s) == Some(true) {
                    in_verbatim_tail = true;
                }
            }
        }
        if has_line && !emitted_newline && !in_verbatim_tail {
            chars += 1;
            nls = nls.saturating_add(1);
        }
        (chars, nls)
    }

    fn finish_eof_newline(&mut self) {
        if !self.sink.aborted()
            && !self.verbatim_off
            && !self.sink.is_empty()
            && !self.sink.ends_with_nl()
        {
            self.sink.push_byte(b'\n', false);
        }
    }
}

impl<S: PrintSink> OpSink for Printer<'_, S> {
    #[inline]
    fn op_count(&self) -> usize {
        self.emitted_ops
    }
    #[inline]
    fn last_op(&self) -> Option<FmtOp> {
        self.pending_op
    }
    #[inline]
    fn last_op_mut(&mut self) -> Option<&mut FmtOp> {
        self.pending_op.as_mut()
    }
    #[inline]
    fn push_op(&mut self, op: FmtOp) {
        if let Some(prev) = self.pending_op.replace(op) {
            self.exec_op(prev, matches!(op, FmtOp::SynthSep { .. }));
        }
        self.emitted_ops += 1;
    }
    #[inline]
    fn push_list_span(&mut self, meta: ListSpanMeta) -> u32 {
        let idx = u32::try_from(self.list_spans.len()).unwrap_or(u32::MAX);
        self.list_spans.push(meta);
        idx
    }
    #[inline]
    fn coverage_mut(&mut self) -> &mut GenericFmtCoverage {
        &mut self.coverage
    }
    #[inline]
    fn aborted(&self) -> bool {
        self.sink.aborted()
    }
}

/// Yields every hazard in `hazards` that `prev ++ next (++ next2)` would form across the `prev`
/// boundary (i.e. the maximal-munch guard is what kept the space there).
fn formed_merge_hazards<'h>(
    hazards: &'h std::collections::BTreeSet<String>,
    prev: &str,
    next: &str,
    next2: Option<&str>,
) -> impl Iterator<Item = &'h String> {
    let joined = format!("{prev}{next}{}", next2.unwrap_or(""));
    let p_len = prev.len();
    hazards
        .iter()
        .filter(move |h| h.len() > p_len && joined.starts_with(h.as_str()))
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

// ---------------------------------------------------------------------------
// Public Pass 1 + Pass 2 streaming entry points
// ---------------------------------------------------------------------------

/// Copy-on-write Pass 1 + Pass 2 formatter returning `Cow::Borrowed(src)` with ZERO output
/// allocation when `src` is already canonical (`FMT-32`).
pub(crate) fn format_grammar_cst_cow<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (std::borrow::Cow<'a, str>, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let printer = Printer::new(
        rt,
        cst,
        policy,
        src,
        mutant,
        collect_coverage,
        None,
        VerifyThenEmitSink::new(src),
        false,
    );
    let mut lowerer = Lowerer::new(cst, policy, mutant, collect_coverage, printer);
    lowerer.lower_node(cst.arena.root, LowerListMode::Steerable);
    lowerer.sink.finish();
    lowerer.sink.finish_eof_newline();

    if collect_coverage {
        collect_arena_2d_coverage(&cst.arena, policy, &mut lowerer.sink.coverage);
    }
    (
        lowerer.sink.sink.into_cow(),
        lowerer.sink.coverage,
        lowerer.sink.lints,
    )
}

pub(crate) fn format_grammar_cst_once<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (String, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let (cow, cov, lints) =
        format_grammar_cst_cow(rt, cst, policy, src, mutant, collect_coverage);
    (cow.into_owned(), cov, lints)
}

/// Zero-allocation, fail-fast Pass-2 idempotence verifier via streaming `VerifySink`.
pub(crate) fn verify_grammar_cst_idempotent<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    expected: &'a str,
    mutant: Option<GenericFmtMutantKind>,
) -> Result<Vec<SmashedLineLint>, String> {
    let printer = Printer::new(
        rt,
        cst,
        policy,
        expected,
        mutant,
        false,
        None,
        VerifySink::new(expected),
        false,
    );
    let mut lowerer = Lowerer::new(cst, policy, mutant, false, printer);
    lowerer.lower_node(cst.arena.root, LowerListMode::Steerable);
    lowerer.sink.finish();
    lowerer.sink.finish_eof_newline();

    if lowerer.sink.sink.matches_exact() {
        return Ok(lowerer.sink.lints);
    }
    let (second, _, _) = format_grammar_cst_once(rt, cst, policy, expected, mutant, false);
    Err(crate::oracle::first_diff_line(expected, &second))
}

/// Zero-String-allocation `smashed-line` arena linter via sound shallow steerable-spine pruning
/// + streaming `LintOnlySink` (100% parity with `format_grammar_cst_once.lints`!).
#[doc(hidden)]
pub fn lint_arena_smashed_lines(
    rt: &CompiledGrammarRuntime,
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    src: &str,
) -> Vec<SmashedLineLint> {
    let mut top_items = Vec::new();
    super::pipeline::collect_top_level_items(cst, policy, cst.arena.root, &mut top_items);
    if top_items.is_empty() {
        if (cst.arena.node(cst.arena.root).full_len as usize).saturating_mul(2)
            <= SMASHED_LINE_MAX_CHARS
        {
            return Vec::new();
        }
        top_items.push(cst.arena.root);
    }

    let mut off_ranges: Option<Vec<(usize, usize)>> = None;
    let mut out = Vec::new();
    for item in top_items {
        if !subtree_may_contain_smashed_list(&cst.arena, policy, item) {
            continue;
        }
        let off = off_ranges.get_or_insert_with(|| collect_fmt_off_byte_ranges_arena(&cst.arena));
        let (is, ie) = cst.arena.node_trimmed_range(item);
        if off.iter().any(|&(os, oe)| is >= os && ie <= oe) {
            continue;
        }
        let start_off = off.iter().any(|&(os, oe)| is >= os && is < oe);
        let printer = Printer::new(
            rt,
            cst,
            policy,
            src,
            None,
            false,
            Some(off.as_slice()),
            LintOnlySink::new(),
            start_off,
        );
        let mut lowerer = Lowerer::new(cst, policy, None, false, printer);
        lowerer.set_hint_fmt_off(start_off);
        lowerer.lower_node(item, LowerListMode::Steerable);
        lowerer.sink.finish();
        out.extend(lowerer.sink.lints);
    }
    out
}

/// Formats a single CST node (used by `format_range_from_parsed`).
pub(crate) fn format_node_ir(
    rt: &CompiledGrammarRuntime,
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    src: &str,
    node: NodeId,
    off_ranges: &[(usize, usize)],
) -> String {
    let printer = Printer::new(
        rt,
        cst,
        policy,
        src,
        None,
        false,
        Some(off_ranges),
        EmitSink::new((cst.arena.node(node).full_len as usize).saturating_add(64)),
        false,
    );
    let mut lowerer = Lowerer::new(cst, policy, None, false, printer);
    lowerer.lower_node(node, LowerListMode::Steerable);
    lowerer.sink.finish();
    lowerer.sink.sink.out
}

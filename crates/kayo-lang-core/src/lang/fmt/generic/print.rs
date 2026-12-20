#![forbid(unsafe_code)]
//! Stage 2 flat-IR linear printer (`print.rs`, `FMT-30c`), monomorphized over three zero-overhead
//! modes (`Emit | Verify | LintOnly`):
//! - Zero spacing-scope state (pre-resolved onto 1-byte [`TokenEdges`] in Stage 1).
//! - Zero retroactive `String::insert_str` (`pending_trailing: TokenId` defers trailing trivia so
//!   `FmtOp::SynthSep` emits cleanly BEFORE trailing block comments: `1, /* block */`).
//! - Single-door `kayo-fmt: off`/`on` verbatim handling across both `Token` and `BlockClose`.

use super::coverage::{GenericFmtCoverage, GenericFmtMutantKind, collect_arena_2d_coverage};
use super::ir::{EdgeSpacing, FmtOp, LoweredStream, TokenEdges};
use super::lower::{LowerListMode, Lowerer, subtree_may_contain_smashed_list};
use super::policy::{
    CompiledFormatPolicy, TF_DEFAULT_NO_SPACE_AFTER, TF_DEFAULT_NO_SPACE_BEFORE, TF_SPACE_AFTER,
    TF_SPACE_BEFORE, TF_TIGHT_AFTER, TF_TIGHT_BEFORE,
};
use crate::lang::cst::{GRAMMAR_EOF_KIND, GrammarCstResult};
use crate::lang::cst_runtime::CompiledGrammarRuntime;
use crate::lang::fmt::lint::{
    GIANT_ATOM_MIN_LEN, LintTextEdit, SMASHED_LINE_MAX_CHARS, SmashedLineLint,
    arena_token_leading_fmt_toggle, arena_token_trailing_fmt_toggle,
    collect_fmt_off_byte_ranges_arena,
};
use crate::lang::syntax_tree::{
    ARENA_NO_TOKEN, NodeId, SyntaxArena, TokenId, offset_to_line_col,
};
use crate::lang::trivia::TriviaKind;

// ---------------------------------------------------------------------------
// Monomorphized output sinks (`Emit | Verify | LintOnly`)
// ---------------------------------------------------------------------------

trait PrintSink {
    fn is_empty(&self) -> bool;
    fn at_line_start(&self) -> bool;
    fn ends_with_nl(&self) -> bool;
    fn ends_with_double_nl(&self) -> bool;
    fn aborted(&self) -> bool {
        false
    }
    fn char_count(&self) -> usize;
    fn newline_count(&self) -> u32;
    fn push_byte(&mut self, b: u8, track_span: bool);
    fn push_str(&mut self, s: &str, track_span: bool);

    #[inline]
    fn push_indent_levels(&mut self, levels: usize, indent_width: usize, track_span: bool) {
        const SPACES: &str = "                                                                ";
        let mut rem = levels * indent_width;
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

    fn push_verbatim(&mut self, text: &str, track_span: bool) {
        if text.contains('\r') {
            for (i, chunk) in text.split("\r\n").enumerate() {
                if i > 0 {
                    self.push_byte(b'\n', track_span);
                }
                if !chunk.is_empty() {
                    self.push_str(chunk, track_span);
                }
            }
        } else {
            self.push_str(text, track_span);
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
    tail_nl: u8,
    char_count: usize,
    newline_count: u32,
}

impl EmitSink {
    fn new(cap: usize) -> Self {
        Self {
            out: String::with_capacity(cap),
            tail_nl: 0,
            char_count: 0,
            newline_count: 0,
        }
    }
}

impl PrintSink for EmitSink {
    #[inline]
    fn is_empty(&self) -> bool {
        self.out.is_empty()
    }
    #[inline]
    fn at_line_start(&self) -> bool {
        self.out.is_empty() || self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_nl(&self) -> bool {
        self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_double_nl(&self) -> bool {
        self.tail_nl >= 2
    }
    #[inline]
    fn char_count(&self) -> usize {
        self.char_count
    }
    #[inline]
    fn newline_count(&self) -> u32 {
        self.newline_count
    }
    #[inline]
    fn push_byte(&mut self, b: u8, track_span: bool) {
        self.out.push(char::from(b));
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
    fn push_str(&mut self, s: &str, track_span: bool) {
        if s.is_empty() {
            return;
        }
        self.out.push_str(s);
        self.tail_nl = update_tail_nl(self.tail_nl, s);
        if track_span {
            let (c, nl) = count_chars_and_nls(s);
            self.char_count += c;
            self.newline_count = self.newline_count.saturating_add(nl);
        }
    }
}

struct VerifySink<'v> {
    target: &'v str,
    pos: usize,
    failed: bool,
    tail_nl: u8,
    char_count: usize,
    newline_count: u32,
}

impl<'v> VerifySink<'v> {
    const fn new(target: &'v str) -> Self {
        Self {
            target,
            pos: 0,
            failed: false,
            tail_nl: 0,
            char_count: 0,
            newline_count: 0,
        }
    }

    #[inline]
    const fn matches_exact(&self) -> bool {
        !self.failed && self.pos == self.target.len()
    }
}

impl PrintSink for VerifySink<'_> {
    #[inline]
    fn is_empty(&self) -> bool {
        self.pos == 0
    }
    #[inline]
    fn at_line_start(&self) -> bool {
        self.pos == 0 || self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_nl(&self) -> bool {
        self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_double_nl(&self) -> bool {
        self.tail_nl >= 2
    }
    #[inline]
    fn aborted(&self) -> bool {
        self.failed
    }
    #[inline]
    fn char_count(&self) -> usize {
        self.char_count
    }
    #[inline]
    fn newline_count(&self) -> u32 {
        self.newline_count
    }
    #[inline]
    fn push_byte(&mut self, b: u8, track_span: bool) {
        if self.failed {
            return;
        }
        if self.target.as_bytes().get(self.pos) == Some(&b) {
            self.pos += 1;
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
        } else {
            self.failed = true;
        }
    }
    #[inline]
    fn push_str(&mut self, s: &str, track_span: bool) {
        if self.failed || s.is_empty() {
            return;
        }
        let end = self.pos + s.len();
        if end <= self.target.len() && self.target.as_bytes()[self.pos..end] == *s.as_bytes() {
            self.pos = end;
            self.tail_nl = update_tail_nl(self.tail_nl, s);
            if track_span {
                let (c, nl) = count_chars_and_nls(s);
                self.char_count += c;
                self.newline_count = self.newline_count.saturating_add(nl);
            }
        } else {
            self.failed = true;
        }
    }
}

struct LintOnlySink {
    empty: bool,
    tail_nl: u8,
    char_count: usize,
    newline_count: u32,
}

impl LintOnlySink {
    const fn new() -> Self {
        Self {
            empty: true,
            tail_nl: 0,
            char_count: 0,
            newline_count: 0,
        }
    }
}

impl PrintSink for LintOnlySink {
    #[inline]
    fn is_empty(&self) -> bool {
        self.empty
    }
    #[inline]
    fn at_line_start(&self) -> bool {
        self.empty || self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_nl(&self) -> bool {
        self.tail_nl >= 1
    }
    #[inline]
    fn ends_with_double_nl(&self) -> bool {
        self.tail_nl >= 2
    }
    #[inline]
    fn char_count(&self) -> usize {
        self.char_count
    }
    #[inline]
    fn newline_count(&self) -> u32 {
        self.newline_count
    }
    #[inline]
    fn push_byte(&mut self, b: u8, track_span: bool) {
        self.empty = false;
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
    fn push_str(&mut self, s: &str, track_span: bool) {
        if s.is_empty() {
            return;
        }
        self.empty = false;
        self.tail_nl = update_tail_nl(self.tail_nl, s);
        if track_span {
            let (c, nl) = count_chars_and_nls(s);
            self.char_count += c;
            self.newline_count = self.newline_count.saturating_add(nl);
        }
    }
}

// ---------------------------------------------------------------------------
// Linear Stage-2 Printer
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct PrevToken<'a> {
    text: &'a str,
    tid: u16,
    right_edge: EdgeSpacing,
    had_trailing_trivia: bool,
    had_trailing_nl: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingBreak {
    None,
    Newline,
    BlankLine,
}

#[expect(clippy::struct_excessive_bools, reason = "compact Stage-2 linear printer state flags")]
struct Printer<'a, S: PrintSink> {
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    arena: &'a SyntaxArena,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
    off_ranges: &'a [(usize, usize)],
    sink: S,
    indent: usize,
    prev: Option<PrevToken<'a>>,
    /// 4-byte deferred trailing-comment token (`ARENA_NO_TOKEN` when none pending).
    pending_trailing: u32,
    last_flush_emitted_comment: bool,
    /// `true` immediately after a multiline block `{` + `\n` (suppressing a following `BlankLine`).
    block_open_mark: bool,
    verbatim_off: bool,
    pending_break: PendingBreak,
    list_stack: Vec<(u32, usize, u32)>,
    lints: Vec<SmashedLineLint>,
}

impl<'a, S: PrintSink> Printer<'a, S> {
    #[expect(clippy::too_many_arguments, reason = "internal Stage-2 linear printer constructor")]
    fn new(
        rt: &'a CompiledGrammarRuntime,
        cst: &'a GrammarCstResult,
        policy: &'a CompiledFormatPolicy,
        src: &'a str,
        mutant: Option<GenericFmtMutantKind>,
        collect_coverage: bool,
        off_ranges: &'a [(usize, usize)],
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
            off_ranges,
            sink,
            indent: 0,
            prev: None,
            pending_trailing: ARENA_NO_TOKEN,
            last_flush_emitted_comment: false,
            block_open_mark: false,
            verbatim_off: initial_verbatim_off,
            pending_break: PendingBreak::None,
            list_stack: Vec::new(),
            lints: Vec::new(),
        }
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
        let track = self.track_span();

        if !drop && t.has_trailing_comment() {
            let src = self.arena.source();
            for &item in self.arena.token_trailing(tok) {
                if item.is_comment() {
                    emitted_any = true;
                    self.sink.push_byte(b' ', track);
                    self.sink.push_str(item.text(src), track);
                    if item.kind == TriviaKind::LineComment {
                        emitted_line_comment = true;
                    }
                }
            }
            if emitted_line_comment {
                self.sink.push_byte(b'\n', track);
            }
        }
        if t.has_trailing_comment()
            && let Some(toggle) = arena_token_trailing_fmt_toggle(self.arena, tok)
        {
            self.verbatim_off = toggle;
        }
        if emitted_any {
            self.block_open_mark = false;
        }
        if emitted_line_comment {
            self.prev = None;
        }
        self.last_flush_emitted_comment = emitted_any;
    }

    /// Resolves exact asymmetric spacing between `prev` and `(next_tid, next_text, next_left)`
    /// (1:1 match with `engine.rs` `decide_space` / `decide_space_raw`).
    #[inline]
    #[expect(clippy::too_many_arguments, reason = "hot spacing decision needs prev/next/next2 lookahead and coverage sink")]
    fn decide_space(
        &mut self,
        prev: PrevToken<'a>,
        next_tid: u16,
        next_text: &str,
        next_left: EdgeSpacing,
        next2: Option<&str>,
        adjacent_raw: bool,
        coverage: &mut GenericFmtCoverage,
    ) -> bool {
        if self.collect_coverage {
            coverage
                .token_pairs_hit
                .insert((prev.text.to_owned(), next_text.to_owned()));
        }

        // L1-resident fast path when both edges are Default and neither coverage nor mutant is active.
        if !self.collect_coverage
            && self.mutant.is_none()
            && prev.right_edge == EdgeSpacing::Default
            && next_left == EdgeSpacing::Default
            && !(prev.text == ">" && next_text == ">" && adjacent_raw)
            && let Some(raw_decision) = self.policy.root_space_raw(prev.tid, next_tid)
        {
            if raw_decision {
                return true;
            }
            return self
                .rt
                .tokens_merge_under_lexer(prev.text, next_text, next2, adjacent_raw);
        }

        let raw_decision = self.decide_space_raw(
            prev,
            next_tid,
            next_text,
            next_left,
            adjacent_raw,
            coverage,
        );
        if raw_decision {
            return true;
        }
        if self.mutant == Some(GenericFmtMutantKind::DropMaximalMunchGuard) {
            return false;
        }
        self.rt
            .tokens_merge_under_lexer(prev.text, next_text, next2, adjacent_raw)
    }

    #[inline]
    fn decide_space_raw(
        &self,
        prev: PrevToken<'a>,
        next_tid: u16,
        next_text: &str,
        next_left: EdgeSpacing,
        adjacent_raw: bool,
        coverage: &mut GenericFmtCoverage,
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
        // Step 4.5: Adjacent `>>` closing nested generics (`List<Option<Int>>`).
        if prev.text == ">" && next_text == ">" && adjacent_raw {
            return false;
        }
        // Step 5: Next token's named-scope `before` override.
        match next_left {
            EdgeSpacing::ScopeSpace => return true,
            EdgeSpacing::ScopeTight => return break_tight,
            _ => {}
        }
        // Step 6: Root scope + default spacing rules.
        if !self.collect_coverage && self.mutant.is_none() {
            if let Some(d) = self.policy.root_space_raw(prev.tid, next_tid) {
                return d;
            }
        } else if let Some(d) =
            self.check_root_scope_slow(prev.tid, next_tid, prev.text, next_text, coverage)
        {
            return d;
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

    fn check_root_scope_slow(
        &self,
        prev_tid: u16,
        next_tid: u16,
        prev: &str,
        next: &str,
        coverage: &mut GenericFmtCoverage,
    ) -> Option<bool> {
        let sc = &self.policy.scopes[0];
        let break_tight = self.mutant == Some(GenericFmtMutantKind::BreakTightPair);
        if let (Some(&pf), Some(&nf)) = (
            sc.term_flags.get(usize::from(prev_tid)),
            sc.term_flags.get(usize::from(next_tid)),
        ) {
            if (nf & TF_SPACE_BEFORE) != 0 {
                if self.collect_coverage {
                    coverage.directives_hit.insert(format!("space_before:{next}"));
                }
                return Some(true);
            }
            if (pf & TF_SPACE_AFTER) != 0 {
                if self.collect_coverage {
                    coverage.directives_hit.insert(format!("space_after:{prev}"));
                }
                return Some(true);
            }
            if (nf & TF_TIGHT_BEFORE) != 0 {
                if self.collect_coverage {
                    coverage.directives_hit.insert(format!("tight_before:{next}"));
                    coverage.directives_hit.insert(format!("tight_around:{next}"));
                }
                return Some(break_tight);
            }
            if (pf & TF_TIGHT_AFTER) != 0 {
                if self.collect_coverage {
                    coverage.directives_hit.insert(format!("tight_after:{prev}"));
                    coverage.directives_hit.insert(format!("tight_around:{prev}"));
                }
                return Some(break_tight);
            }
            return None;
        }
        if sc.raw.space_before.contains(next) {
            if self.collect_coverage {
                coverage.directives_hit.insert(format!("space_before:{next}"));
            }
            return Some(true);
        }
        if sc.raw.space_after.contains(prev) {
            if self.collect_coverage {
                coverage.directives_hit.insert(format!("space_after:{prev}"));
            }
            return Some(true);
        }
        if sc.raw.tight_before.contains(next) {
            if self.collect_coverage {
                coverage.directives_hit.insert(format!("tight_before:{next}"));
                coverage.directives_hit.insert(format!("tight_around:{next}"));
            }
            return Some(break_tight);
        }
        if sc.raw.tight_after.contains(prev) {
            if self.collect_coverage {
                coverage.directives_hit.insert(format!("tight_after:{prev}"));
                coverage.directives_hit.insert(format!("tight_around:{prev}"));
            }
            return Some(break_tight);
        }
        None
    }

    fn emit_leading_comments(&mut self, tok: TokenId, allow_inline_block: bool) -> bool {
        if !self.arena.token(tok).has_leading_comment() {
            return false;
        }
        let src = self.arena.source();
        let track = self.track_span();
        let ind = self.effective_indent();
        let mut emitted_own_line = false;
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;

        for &item in self.arena.token_leading(tok) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                let text = item.text(src);
                match item.kind {
                    TriviaKind::BlockComment
                        if allow_inline_block
                            && !self.sink.at_line_start()
                            && !text.contains('\n') =>
                    {
                        self.sink.push_byte(b' ', track);
                        self.sink.push_str(text, track);
                        self.block_open_mark = false;
                    }
                    _ => {
                        emitted_own_line = true;
                        let want_blank = if prev_was_comment {
                            newlines_since_comment >= 2
                        } else {
                            newlines_since_comment >= 1 && !self.sink.is_empty()
                        };
                        if want_blank && !self.sink.is_empty() && !self.block_open_mark {
                            self.sink.ensure_blank_line(track);
                        } else {
                            self.sink.ensure_newline(track);
                        }
                        self.sink.push_indent_levels(ind, 4, track);
                        self.sink.push_str(text, track);
                        self.sink.push_byte(b'\n', track);
                        self.block_open_mark = false;
                        prev_was_comment = true;
                        newlines_since_comment = 0;
                    }
                }
            }
        }
        if prev_was_comment && newlines_since_comment >= 2 {
            self.sink.ensure_blank_line(track);
        }
        emitted_own_line
    }

    fn emit_dangling_leading_comments(&mut self, close_tok: TokenId) {
        if !self.arena.token(close_tok).has_leading_comment() {
            return;
        }
        let src = self.arena.source();
        let track = self.track_span();
        let ind = self.effective_indent();
        let mut saw_comment = false;
        let mut newlines_since_comment = 0usize;
        for &item in self.arena.token_leading(close_tok) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                if saw_comment && newlines_since_comment >= 2 {
                    self.sink.ensure_blank_line(track);
                } else {
                    self.sink.ensure_newline(track);
                }
                self.sink.push_indent_levels(ind, 4, track);
                self.sink.push_str(item.text(src), track);
                self.sink.push_byte(b'\n', track);
                self.block_open_mark = false;
                saw_comment = true;
                newlines_since_comment = 0;
            }
        }
    }

    fn emit_eof_comments(&mut self, eof: TokenId) {
        if !self.arena.token(eof).has_leading_comment() {
            return;
        }
        let src = self.arena.source();
        let track = self.track_span();
        let ind = self.effective_indent();
        let mut prev_was_comment = false;
        let mut newlines_since_comment = 0usize;
        for &item in self.arena.token_leading(eof) {
            if item.is_newline() {
                newlines_since_comment += 1;
            } else if item.is_comment() {
                let want_blank = if prev_was_comment {
                    newlines_since_comment >= 2
                } else {
                    newlines_since_comment >= 1 && !self.sink.is_empty()
                };
                if want_blank {
                    self.sink.ensure_blank_line(track);
                } else {
                    self.sink.ensure_newline(track);
                }
                self.sink.push_indent_levels(ind, 4, track);
                self.sink.push_str(item.text(src), track);
                self.sink.push_byte(b'\n', track);
                self.block_open_mark = false;
                prev_was_comment = true;
                newlines_since_comment = 0;
            }
        }
    }

    /// Single-door token emitter handling BOTH `FmtOp::Token` and `FmtOp::BlockClose` —
    /// guarantees `kayo-fmt: off`/`on` can NEVER be bypassed on closing braces (`FMT-30b`/`30c`)!
    #[expect(clippy::too_many_lines, reason = "single-door verbatim_off + BlockClose + Token emitter")]
    fn emit_token_op(
        &mut self,
        id: TokenId,
        edges: TokenEdges,
        is_block_close: bool,
        coverage: &mut GenericFmtCoverage,
    ) {
        self.flush_pending_trailing();

        let t = *self.arena.token(id);
        let lead_toggle = if t.has_leading_comment() {
            arena_token_leading_fmt_toggle(self.arena, id)
        } else {
            None
        };
        let was_off = self.verbatim_off;
        if let Some(b) = lead_toggle {
            self.verbatim_off = b;
        }

        if self.verbatim_off {
            if is_block_close {
                self.indent = self.indent.saturating_sub(1);
            }
            let raw = self.arena.token_full_text(id);
            let track = self.track_span();
            // When entering `VerbatimOff` via a leading `kayo-fmt: off` comment whose preceding
            // token ended with a newline in the original source (so `raw` starts with horizontal
            // indent rather than `\n`), ensure we are on a fresh line so an own-line comment never
            // collapses into a trailing comment on the previous token (`FMT-30d` catch!).
            if !was_off
                && !self.sink.at_line_start()
                && !raw.starts_with('\n')
                && !raw.starts_with("\r\n")
                && (is_block_close || self.prev.is_some_and(|p| p.had_trailing_nl))
            {
                self.sink.push_byte(b'\n', track);
            }
            let slice = if !was_off && self.sink.ends_with_double_nl() {
                raw.trim_start_matches(['\n', '\r'])
            } else if !was_off && self.sink.ends_with_nl() {
                raw.strip_prefix("\r\n")
                    .or_else(|| raw.strip_prefix('\n'))
                    .unwrap_or(raw)
            } else {
                raw
            };
            self.sink.push_verbatim(slice, track);
            self.prev = None;
            self.block_open_mark = false;
            self.pending_break = PendingBreak::None;
            if t.has_trailing_comment()
                && let Some(b) = arena_token_trailing_fmt_toggle(self.arena, id)
            {
                self.verbatim_off = b;
            }
            return;
        }

        // If we just transitioned from VerbatimOff -> Active via `lead_toggle == Some(false)`,
        // flush any buffered inter-decl break!
        if was_off {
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
                    self.prev = None;
                }
                PendingBreak::Newline => {
                    self.sink.ensure_newline(track);
                    self.prev = None;
                }
                PendingBreak::None => {}
            }
        }

        if t.kind == GRAMMAR_EOF_KIND {
            self.emit_eof_comments(id);
            self.prev = None;
            return;
        }

        let track = self.track_span();
        if is_block_close {
            self.emit_dangling_leading_comments(id);
            self.indent = self.indent.saturating_sub(1);
            self.sink.ensure_newline(track);
            self.prev = None;
            self.block_open_mark = false;
            if self.sink.at_line_start() {
                self.sink.push_indent_levels(self.effective_indent(), 4, track);
            }
            let text = self.arena.token_text(id);
            self.sink.push_str(text, track);
            self.prev = Some(PrevToken {
                text,
                tid: t.term_id,
                right_edge: edges.right(),
                had_trailing_trivia: t.trail_len > 0,
                had_trailing_nl: t.has_trailing_newline(),
            });
            if t.has_trailing_comment() {
                self.pending_trailing = id.0;
            }
            return;
        }

        let emitted_own_line = self.emit_leading_comments(id, !self.sink.at_line_start());
        if emitted_own_line {
            self.prev = None;
        }

        let text = self.arena.token_text(id);
        if self.sink.at_line_start() {
            self.sink.push_indent_levels(self.effective_indent(), 4, track);
        } else if let Some(prev) = self.prev {
            let adjacent_raw = !prev.had_trailing_trivia && t.lead_len == 0;
            let next2 = self.next_non_trivia_text_after(id);
            if self.decide_space(
                prev,
                t.term_id,
                text,
                edges.left(),
                next2,
                adjacent_raw,
                coverage,
            ) {
                self.sink.push_byte(b' ', track);
            }
        }

        self.sink.push_str(text, track);
        self.block_open_mark = false;
        self.prev = Some(PrevToken {
            text,
            tid: t.term_id,
            right_edge: edges.right(),
            had_trailing_trivia: t.trail_len > 0,
            had_trailing_nl: t.has_trailing_newline(),
        });
        if t.has_trailing_comment() {
            self.pending_trailing = id.0;
        }
    }

    fn emit_error_node(&mut self, node: NodeId) {
        self.flush_pending_trailing();
        let track = self.track_span();
        if let Some(prev) = self.prev
            && let Some(first_err_tok) = self.arena.first_token(node)
            && self.arena.token(first_err_tok).lead_len == 0
        {
            let next_text = self.arena.token_text(first_err_tok);
            let next2 = self.next_non_trivia_text_after(first_err_tok);
            if self
                .rt
                .tokens_merge_under_lexer(prev.text, next_text, next2, false)
            {
                self.sink.push_byte(b' ', track);
            }
        }
        let raw = self.arena.node_full_text(node);
        self.sink.push_verbatim(raw, track);
        self.block_open_mark = false;
        if raw.ends_with('\n') || raw.ends_with('\r') {
            self.prev = None;
        } else if let Some(last_tok) = self.arena.last_token(node) {
            let lt = self.arena.token(last_tok);
            if lt.trail_len > 0 {
                self.prev = None;
            } else {
                self.prev = Some(PrevToken {
                    text: self.arena.token_text(last_tok),
                    tid: lt.term_id,
                    right_edge: EdgeSpacing::Default,
                    had_trailing_trivia: false,
                    had_trailing_nl: lt.has_trailing_newline(),
                });
            }
        } else {
            self.prev = None;
        }
    }

    fn emit_verbatim_node(
        &mut self,
        node: NodeId,
        edges: TokenEdges,
        coverage: &mut GenericFmtCoverage,
    ) {
        self.flush_pending_trailing();
        let track = self.track_span();
        if self.verbatim_off {
            let raw = self.arena.node_full_text(node);
            self.sink.push_verbatim(raw, track);
            self.prev = None;
            self.block_open_mark = false;
            return;
        }
        let Some(first) = self.arena.first_token(node) else {
            return;
        };
        let last = self.arena.last_token(node).unwrap_or(first);
        if self.emit_leading_comments(first, !self.sink.at_line_start()) {
            self.prev = None;
        }
        let first_text = self.arena.token_text(first);
        let first_tid = self.arena.token(first).term_id;
        if self.sink.at_line_start() {
            self.sink.push_indent_levels(self.effective_indent(), 4, track);
        } else if let Some(prev) = self.prev
            && self.decide_space(
                prev,
                first_tid,
                first_text,
                edges.left(),
                self.next_non_trivia_text_after(first),
                false,
                coverage,
            )
        {
            self.sink.push_byte(b' ', track);
        }
        let (ts, te) = self.arena.node_trimmed_range(node);
        self.sink.push_str(&self.src[ts..te], track);
        self.block_open_mark = false;
        let lt = self.arena.token(last);
        self.prev = Some(PrevToken {
            text: self.arena.token_text(last),
            tid: lt.term_id,
            right_edge: edges.right(),
            had_trailing_trivia: lt.trail_len > 0,
            had_trailing_nl: lt.has_trailing_newline(),
        });
        if lt.has_trailing_comment() {
            self.pending_trailing = last.0;
        }
    }

    #[expect(clippy::too_many_lines, reason = "linear Stage-2 dispatch over all 12 FmtOp variants")]
    fn run(&mut self, stream: &LoweredStream, coverage: &mut GenericFmtCoverage) {
        let ops = &stream.ops;
        for (ip, &op) in ops.iter().enumerate() {
            if self.sink.aborted() {
                return;
            }
            match op {
                FmtOp::Token { id, edges } => {
                    self.emit_token_op(id, edges, false, coverage);
                }
                FmtOp::BlockClose { id, edges } => {
                    self.emit_token_op(id, edges, true, coverage);
                }
                FmtOp::ErrorNode { id } => {
                    self.emit_error_node(id);
                }
                FmtOp::VerbatimNode { id, edges } => {
                    self.emit_verbatim_node(id, edges, coverage);
                }
                FmtOp::SynthSep { sep_id } => {
                    if self.verbatim_off {
                        continue;
                    }
                    let sep = self.policy.sep_text(sep_id);
                    if self.mutant == Some(GenericFmtMutantKind::DropTrailingSepBeforeComment) {
                        self.flush_pending_trailing();
                    }
                    let track = self.track_span();
                    self.sink.push_str(sep, track);
                    self.block_open_mark = false;
                    self.prev = Some(PrevToken {
                        text: sep,
                        tid: u16::MAX,
                        right_edge: EdgeSpacing::Default,
                        had_trailing_trivia: false,
                        had_trailing_nl: false,
                    });
                }
                FmtOp::Newline => {
                    self.flush_pending_trailing();
                    if self.verbatim_off {
                        if self.pending_break == PendingBreak::None {
                            self.pending_break = PendingBreak::Newline;
                        }
                        continue;
                    }
                    let track = self.track_span();
                    self.sink.ensure_newline(track);
                    self.prev = None;
                }
                FmtOp::BlankLine => {
                    self.flush_pending_trailing();
                    if self.verbatim_off {
                        self.pending_break = PendingBreak::BlankLine;
                        continue;
                    }
                    if self.block_open_mark {
                        continue;
                    }
                    let track = self.track_span();
                    self.sink.ensure_blank_line(track);
                    self.prev = None;
                }
                FmtOp::BlockOpenMark => {
                    if !self.verbatim_off && !self.last_flush_emitted_comment {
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
                    self.list_stack.push((
                        meta_idx,
                        self.sink.char_count(),
                        self.sink.newline_count(),
                    ));
                }
                FmtOp::ListSpanEnd => {
                    let next_is_synth_sep =
                        matches!(ops.get(ip + 1), Some(FmtOp::SynthSep { .. }));
                    let (extra_chars, extra_nls) = if next_is_synth_sep {
                        self.measure_pending_trailing()
                    } else {
                        self.flush_pending_trailing();
                        (0, 0)
                    };
                    if let Some((meta_idx, start_chars, start_nls)) = self.list_stack.pop()
                        && let Some(meta) = stream.list_spans.get(meta_idx as usize)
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
                                self.off_ranges.iter().any(|&(os, oe)| ts >= os && te <= oe);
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
        for &item in self.arena.token_trailing(tok) {
            if item.is_comment() {
                let (c, nl) = count_chars_and_nls(item.text(src));
                chars += 1 + c;
                nls = nls.saturating_add(nl);
                if item.kind == TriviaKind::LineComment {
                    has_line = true;
                }
            }
        }
        if has_line {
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
// Public Stage 1 + Stage 2 entry points
// ---------------------------------------------------------------------------

pub(crate) fn format_grammar_cst_once<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    src: &'a str,
    mutant: Option<GenericFmtMutantKind>,
    collect_coverage: bool,
) -> (String, GenericFmtCoverage, Vec<SmashedLineLint>) {
    let off_ranges = collect_fmt_off_byte_ranges_arena(&cst.arena);
    let mut lowerer = Lowerer::new(
        cst,
        policy,
        mutant,
        collect_coverage,
        cst.arena.tokens.len().saturating_mul(2),
    );
    lowerer.lower_node(cst.arena.root, LowerListMode::Steerable);

    let mut printer = Printer::new(
        rt,
        cst,
        policy,
        src,
        mutant,
        collect_coverage,
        &off_ranges,
        EmitSink::new(src.len() + 64),
        false,
    );
    printer.run(&lowerer.stream, &mut lowerer.coverage);
    printer.finish_eof_newline();

    if collect_coverage {
        collect_arena_2d_coverage(&cst.arena, policy, &mut lowerer.coverage);
    }
    (printer.sink.out, lowerer.coverage, printer.lints)
}

/// Zero-allocation Pass-2 idempotence verifier via Stage 1 + Stage 2 `VerifySink`.
pub(crate) fn verify_grammar_cst_idempotent<'a>(
    rt: &'a CompiledGrammarRuntime,
    cst: &'a GrammarCstResult,
    policy: &'a CompiledFormatPolicy,
    expected: &'a str,
    mutant: Option<GenericFmtMutantKind>,
) -> Result<Vec<SmashedLineLint>, String> {
    let off_ranges = collect_fmt_off_byte_ranges_arena(&cst.arena);
    let mut lowerer = Lowerer::new(
        cst,
        policy,
        mutant,
        false,
        cst.arena.tokens.len().saturating_mul(2),
    );
    lowerer.lower_node(cst.arena.root, LowerListMode::Steerable);

    let mut printer = Printer::new(
        rt,
        cst,
        policy,
        expected,
        mutant,
        false,
        &off_ranges,
        VerifySink::new(expected),
        false,
    );
    printer.run(&lowerer.stream, &mut lowerer.coverage);
    printer.finish_eof_newline();

    if printer.sink.matches_exact() {
        return Ok(printer.lints);
    }
    let (second, _, _) = format_grammar_cst_once(rt, cst, policy, expected, mutant, false);
    Err(crate::lang::fmt::oracle::first_diff_line(expected, &second))
}

/// Zero-String-allocation `smashed-line` arena linter via sound `PF_MAYBE_STEERABLE` prefilter +
/// Stage 1 + Stage 2 `LintOnlySink` (100% parity with `format_grammar_cst_once.lints`!).
pub(crate) fn lint_arena_smashed_lines(
    rt: &CompiledGrammarRuntime,
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    src: &str,
) -> Vec<SmashedLineLint> {
    let mut top_items = Vec::new();
    super::pipeline::collect_top_level_items(cst, cst.arena.root, &mut top_items);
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
        let mut lowerer = Lowerer::new(cst, policy, None, false, 128);
        lowerer.set_hint_fmt_off(start_off);
        lowerer.lower_node(item, LowerListMode::Steerable);

        let mut printer = Printer::new(
            rt,
            cst,
            policy,
            src,
            None,
            false,
            off,
            LintOnlySink::new(),
            start_off,
        );
        printer.run(&lowerer.stream, &mut lowerer.coverage);
        out.extend(printer.lints);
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
    let mut lowerer = Lowerer::new(cst, policy, None, false, 128);
    lowerer.lower_node(node, LowerListMode::Steerable);

    let mut printer = Printer::new(
        rt,
        cst,
        policy,
        src,
        None,
        false,
        off_ranges,
        EmitSink::new((cst.arena.node(node).full_len as usize).saturating_add(64)),
        false,
    );
    printer.run(&lowerer.stream, &mut lowerer.coverage);
    printer.sink.out
}

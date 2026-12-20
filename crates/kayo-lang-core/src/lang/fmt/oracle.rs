#![forbid(unsafe_code)]
//! Shared flat-arena CST preservation oracles & dynamic CRLF synthesis for `kayo fmt` and
//! `kayo hillclimb` (`FMT-20`).

use std::collections::BTreeSet;

use crate::lang::syntax_tree::{SyntaxArena, TokenId};
use crate::lang::trivia::TriviaKind;

/// Advances `idx` to the next non-empty, non-trivia token in `arena.tokens`.
#[inline]
fn next_non_trivia_tok<'a>(arena: &'a SyntaxArena, idx: &mut usize) -> Option<&'a str> {
    while *idx < arena.tokens.len() {
        let i = *idx;
        *idx += 1;
        let t = arena.tokens[i];
        if t.text_len > 0 {
            let s = t.text_start as usize;
            return Some(&arena.source()[s..s + t.text_len as usize]);
        }
    }
    None
}

/// Zero-allocation two-pointer flat-arena token spelling fidelity check (`FMT-20`, `FMT-25`, `FMT-27`).
///
/// Returns `Ok(true)` when non-trivia token sequences are strictly identical (enabling the
/// Parser-Determinism Fast Oracle to skip AST re-parsing), or `Ok(false)` when only allowed
/// steerable trailing separators from `allowed_seps` were inserted/removed (regardless of closing
/// token — handling `}`, `)`, `]`, `>`, `.`, etc.).
pub(crate) fn check_token_spelling_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
    allowed_seps: &BTreeSet<String>,
) -> Result<bool, String> {
    let is_allowed_sep = |tok: &str| tok == "," || allowed_seps.contains(tok);
    let mut bi = 0usize;
    let mut ai = 0usize;
    let mut cur_b = next_non_trivia_tok(before, &mut bi);
    let mut cur_a = next_non_trivia_tok(after, &mut ai);
    let mut identical = true;
    let mut b_pos = 0usize;
    let mut a_pos = 0usize;

    loop {
        match (cur_b, cur_a) {
            (Some(bt), Some(at)) if bt == at => {
                cur_b = next_non_trivia_tok(before, &mut bi);
                cur_a = next_non_trivia_tok(after, &mut ai);
                b_pos += 1;
                a_pos += 1;
            }
            (Some(bt), Some(at)) => {
                // Allow a single inserted/removed steerable trailing separator (`allowed_seps`)
                // whenever the immediately following token realigns cleanly.
                if is_allowed_sep(at) {
                    let mut peek_ai = ai;
                    if next_non_trivia_tok(after, &mut peek_ai) == Some(bt) {
                        identical = false;
                        cur_a = next_non_trivia_tok(after, &mut ai);
                        a_pos += 1;
                        continue;
                    }
                }
                if is_allowed_sep(bt) {
                    let mut peek_bi = bi;
                    if next_non_trivia_tok(before, &mut peek_bi) == Some(at) {
                        identical = false;
                        cur_b = next_non_trivia_tok(before, &mut bi);
                        b_pos += 1;
                        continue;
                    }
                }
                return Err(format!(
                    "token mismatch at ({b_pos}, {a_pos}): before=`{bt}` vs after=`{at}`"
                ));
            }
            (Some(bt), None) => {
                if is_allowed_sep(bt) {
                    let mut peek_bi = bi;
                    if next_non_trivia_tok(before, &mut peek_bi).is_none() {
                        return Ok(false);
                    }
                }
                return Err(format!("dropped trailing token `{bt}`"));
            }
            (None, Some(at)) => {
                if is_allowed_sep(at) {
                    let mut peek_ai = ai;
                    if next_non_trivia_tok(after, &mut peek_ai).is_none() {
                        return Ok(false);
                    }
                }
                return Err(format!("inserted unexpected token `{at}`"));
            }
            (None, None) => return Ok(identical),
        }
    }
}

/// Zero-allocation resilient token-preservation contract (`FMT-25` Law 3): verifies that
/// formatting a syntax-broken file NEVER glues or drops tokens (e.g. `fn foo bar()` -> `foobar`).
pub(crate) fn check_resilient_token_preservation_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
    allowed_seps: &BTreeSet<String>,
) -> Result<(), String> {
    check_token_spelling_fidelity_arena(before, after, allowed_seps).map(|_| ())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StreamCommentSlot {
    Leading,
    Trailing,
    Eof,
}

struct ArenaCommentIter<'a> {
    arena: &'a SyntaxArena,
    tok_idx: usize,
    in_trailing: bool,
    tr_idx: usize,
}

impl<'a> ArenaCommentIter<'a> {
    const fn new(arena: &'a SyntaxArena) -> Self {
        Self {
            arena,
            tok_idx: 0,
            in_trailing: false,
            tr_idx: 0,
        }
    }
}

impl<'a> Iterator for ArenaCommentIter<'a> {
    type Item = (StreamCommentSlot, TriviaKind, &'a str);

    fn next(&mut self) -> Option<Self::Item> {
        let src = self.arena.source();
        let n_toks = self.arena.tokens.len();
        while self.tok_idx < n_toks {
            let tid = TokenId(u32::try_from(self.tok_idx).unwrap_or(u32::MAX));
            let t = self.arena.tokens[self.tok_idx];
            if !t.has_comments() {
                self.tok_idx += 1;
                self.in_trailing = false;
                self.tr_idx = 0;
                continue;
            }
            if !self.in_trailing {
                let slice = self.arena.token_leading(tid);
                while self.tr_idx < slice.len() {
                    let tr = slice[self.tr_idx];
                    self.tr_idx += 1;
                    if tr.is_comment() {
                        let slot = if t.text_len == 0 && self.tok_idx + 1 == n_toks {
                            StreamCommentSlot::Eof
                        } else {
                            StreamCommentSlot::Leading
                        };
                        return Some((slot, tr.kind, tr.text(src)));
                    }
                }
                self.in_trailing = true;
                self.tr_idx = 0;
            }
            let slice = self.arena.token_trailing(tid);
            while self.tr_idx < slice.len() {
                let tr = slice[self.tr_idx];
                self.tr_idx += 1;
                if tr.is_comment() {
                    return Some((StreamCommentSlot::Trailing, tr.kind, tr.text(src)));
                }
            }
            self.tok_idx += 1;
            self.in_trailing = false;
            self.tr_idx = 0;
        }
        None
    }
}

/// Zero-allocation two-pointer flat-arena comment attachment fidelity check (`FMT-20`, `FMT-25`, `FMT-27`).
pub(crate) fn check_comment_attachment_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
) -> Result<(), String> {
    if !before.node(before.root).has_comments() && !after.node(after.root).has_comments() {
        return Ok(());
    }
    let mut ib = ArenaCommentIter::new(before);
    let mut ia = ArenaCommentIter::new(after);
    let mut idx = 0usize;
    loop {
        match (ib.next(), ia.next()) {
            (Some((bslot, bkind, btext)), Some((aslot, _akind, atext))) => {
                if btext != atext {
                    return Err(format!(
                        "comment #{idx} text drifted: `{btext}` -> `{atext}`"
                    ));
                }
                if bslot != aslot
                    && bkind != TriviaKind::BlockComment
                    && !btext.contains('\n')
                {
                    return Err(format!(
                        "line comment #{idx} `{btext}` changed slot: {bslot:?} -> {aslot:?}"
                    ));
                }
                idx += 1;
            }
            (Some(_), None) => {
                let rem = 1 + ib.count();
                return Err(format!(
                    "comment count changed: {} -> {idx}",
                    idx + rem
                ));
            }
            (None, Some(_)) => {
                let rem = 1 + ia.count();
                return Err(format!(
                    "comment count changed: {idx} -> {}",
                    idx + rem
                ));
            }
            (None, None) => return Ok(()),
        }
    }
}

/// Formats a concise first-differing-line diagnostic when two formatted outputs disagree.
#[must_use]
pub(crate) fn first_diff_line(a: &str, b: &str) -> String {
    let mut a_lines = a.lines();
    let mut b_lines = b.lines();
    let mut line_no = 1usize;
    loop {
        match (a_lines.next(), b_lines.next()) {
            (Some(la), Some(lb)) if la != lb => {
                return format!("line {line_no}: `{la}` vs `{lb}`");
            }
            (Some(la), None) => return format!("line {line_no}: `{la}` vs <EOF>"),
            (None, Some(lb)) => return format!("line {line_no}: <EOF> vs `{lb}`"),
            (None, None) => return format!("len {} vs {}", a.len(), b.len()),
            _ => line_no += 1,
        }
    }
}

/// Dynamically synthesizes a CRLF (`\r\n`) twin from a lossless [`SyntaxArena`] by replacing
/// ONLY [`TriviaKind::Newline`] `"\n"` pieces with `"\r\n"` — never mutating string literals or
/// multi-line block comments. Avoids fragile checked-in CRLF files in git (`core.autocrlf`).
#[must_use]
pub fn synthesize_crlf_from_arena(arena: &SyntaxArena) -> String {
    let src = arena.source();
    let mut out = String::with_capacity(src.len() + 64);
    for idx in 0..arena.tokens.len() {
        let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        for tr in arena.token_leading(tid) {
            let txt = tr.text(src);
            if tr.kind == TriviaKind::Newline && txt == "\n" {
                out.push_str("\r\n");
            } else {
                out.push_str(txt);
            }
        }
        out.push_str(arena.token_text(tid));
        for tr in arena.token_trailing(tid) {
            let txt = tr.text(src);
            if tr.kind == TriviaKind::Newline && txt == "\n" {
                out.push_str("\r\n");
            } else {
                out.push_str(txt);
            }
        }
    }
    out
}

/// Dynamically synthesizes a CRLF (`\r\n`) twin of `.kayo` source using the lossless compiled
/// `syntax.kayo` CST so string literals and block comments are never corrupted.
#[must_use]
pub fn synthesize_crlf(src: &str) -> String {
    let parsed = super::parse_kayo_cst(src);
    synthesize_crlf_from_arena(&parsed.arena)
}

#![forbid(unsafe_code)]
//! Shared flat-arena CST preservation oracles & dynamic CRLF synthesis for `kayo fmt` and
//! `kayo hillclimb` (`FMT-20`).

use std::collections::BTreeSet;

use kayo_lang_core::lang::syntax_tree::{NodeId, SyntaxArena, TokenId};
use kayo_lang_core::lang::trivia::TriviaKind;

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
    let is_allowed_sep = |tok: &str| allowed_seps.contains(tok);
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

/// Side of the surrounding code that a comment is attached to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CommentSide {
    /// Before the code it is attached to, after a line break.
    Leading,
    /// After the code it is attached to, at the end of the line.
    Trailing,
    /// After the code it is attached to, with more code on the same line.
    Inline,
    /// On its own line before the `}` that closes the block.
    BlockInterior,
}

impl CommentSide {
    /// Whether the comment is attached to the code before it.
    /// A line break inserted after an inline comment makes it trailing and keeps its owner.
    const fn follows_owner(self) -> bool {
        matches!(self, Self::Trailing | Self::Inline)
    }
}

/// One comment in source order.
///
/// `anchor` is the number of non-empty, non-separator tokens before the comment.
/// It is invariant under a comment switching between the trailing slot of one token and
/// the leading slot of the next, and under insertion or removal of separator tokens, but changes
/// whenever a comment drifts across a real token.
struct AnchoredComment<'a> {
    anchor: usize,
    slot: StreamCommentSlot,
    kind: TriviaKind,
    text: &'a str,
    /// Index of the token that holds the comment.
    tok_idx: usize,
}

struct ArenaCommentIter<'a> {
    arena: &'a SyntaxArena,
    allowed_seps: &'a BTreeSet<String>,
    tok_idx: usize,
    in_trailing: bool,
    tr_idx: usize,
    /// Non-empty, non-separator tokens strictly before `tok_idx`.
    anchor: usize,
}

impl<'a> ArenaCommentIter<'a> {
    const fn new(arena: &'a SyntaxArena, allowed_seps: &'a BTreeSet<String>) -> Self {
        Self {
            arena,
            allowed_seps,
            tok_idx: 0,
            in_trailing: false,
            tr_idx: 0,
            anchor: 0,
        }
    }

    /// Returns `true` when token `i` is non-empty and not a separator (i.e. it advances anchors).
    fn is_anchor_token(&self, i: usize) -> bool {
        let t = self.arena.tokens[i];
        t.text_len > 0
            && !self
                .allowed_seps
                .contains(self.arena.token_text(TokenId(u32::try_from(i).unwrap_or(u32::MAX))))
    }

    fn advance_token(&mut self) {
        if self.is_anchor_token(self.tok_idx) {
            self.anchor += 1;
        }
        self.tok_idx += 1;
        self.in_trailing = false;
        self.tr_idx = 0;
    }
}

impl<'a> Iterator for ArenaCommentIter<'a> {
    type Item = AnchoredComment<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        let src = self.arena.source();
        let n_toks = self.arena.tokens.len();
        while self.tok_idx < n_toks {
            let tid = TokenId(u32::try_from(self.tok_idx).unwrap_or(u32::MAX));
            let t = self.arena.tokens[self.tok_idx];
            if !t.has_comments() {
                self.advance_token();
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
                        return Some(AnchoredComment {
                            anchor: self.anchor,
                            slot,
                            kind: tr.kind,
                            text: tr.text(src),
                            tok_idx: self.tok_idx,
                        });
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
                    let anchor = self.anchor + usize::from(self.is_anchor_token(self.tok_idx));
                    return Some(AnchoredComment {
                        anchor,
                        slot: StreamCommentSlot::Trailing,
                        kind: tr.kind,
                        text: tr.text(src),
                        tok_idx: self.tok_idx,
                    });
                }
            }
            self.advance_token();
        }
        None
    }
}

/// The non-separator tokens around one comment.
struct CommentGap<'a> {
    arena: &'a SyntaxArena,
    prev: Option<usize>,
    next: Option<usize>,
    has_separator: bool,
}

impl<'a> CommentGap<'a> {
    fn around(iter: &ArenaCommentIter<'a>, c: &AnchoredComment<'_>) -> Self {
        let arena = iter.arena;
        let n_toks = arena.tokens.len();
        let next_from = c.tok_idx + usize::from(c.slot == StreamCommentSlot::Trailing);
        let prev = (0..next_from).rev().find(|&i| iter.is_anchor_token(i));
        let next = (next_from..n_toks).find(|&i| iter.is_anchor_token(i));
        let has_separator = (prev.map_or(0, |p| p + 1)..next.unwrap_or(n_toks))
            .any(|i| arena.tokens[i].text_len > 0);
        Self {
            arena,
            prev,
            next,
            has_separator,
        }
    }

    fn text(&self, tok: Option<usize>) -> &'a str {
        tok.map_or("", |i| {
            self.arena
                .token_text(TokenId(u32::try_from(i).unwrap_or(u32::MAX)))
        })
    }

    fn side(&self, c: &AnchoredComment<'_>) -> CommentSide {
        let on_separator = self.next.is_some_and(|n| c.tok_idx < n);
        if c.slot == StreamCommentSlot::Trailing || on_separator {
            if self.arena.tokens[c.tok_idx].has_trailing_newline() || self.next.is_none() {
                CommentSide::Trailing
            } else {
                CommentSide::Inline
            }
        } else if self.text(self.next) == "}" {
            CommentSide::BlockInterior
        } else {
            CommentSide::Leading
        }
    }

    /// Whether the innermost bracket open before the gap is `{`, or no bracket is open.
    fn in_braces_or_top_level(&self) -> bool {
        let Some(prev) = self.prev else {
            return true;
        };
        let mut closed = 0usize;
        for i in (0..=prev).rev() {
            match self.text(Some(i)) {
                "}" | ")" | "]" => closed += 1,
                open @ ("{" | "(" | "[") => {
                    if closed == 0 {
                        return open == "{";
                    }
                    closed -= 1;
                }
                _ => {}
            }
        }
        true
    }

    /// Whether `prev` and `next` lie in two child nodes of the smallest node that contains both.
    ///
    /// This holds between two statements or items.
    /// It fails before `else`, `.`, or an operator, where one of the two tokens is a direct child.
    fn in_sibling_nodes(&self, prev: usize, next: usize) -> bool {
        let covers = |id: NodeId, tok: usize| {
            let n = self.arena.node(id);
            n.first_tok as usize <= tok && tok <= n.last_tok as usize && n.child_len > 0
        };
        let mut cur = self.arena.root;
        loop {
            let holder = |tok: usize| {
                self.arena
                    .node_children(cur)
                    .iter()
                    .filter_map(|c| c.as_node())
                    .find(|&id| covers(id, tok))
            };
            match (holder(prev), holder(next)) {
                (Some(p), Some(n)) if p == n => cur = p,
                (Some(_), Some(_)) => return true,
                _ => return false,
            }
        }
    }

    /// Whether the gap separates two statements, declarations, or arms, or separates the first or
    /// last of them from the brace of the block.
    fn is_boundary(&self) -> bool {
        let (Some(prev), Some(next)) = (self.prev, self.next) else {
            return false;
        };
        let (before, after) = (self.text(self.prev), self.text(self.next));
        if before == "{" && after == "}" || !self.in_braces_or_top_level() {
            return false;
        }
        self.has_separator
            || matches!(before, ";" | "{")
            || after == "}"
            || before == "}" && self.in_sibling_nodes(prev, next)
    }
}

/// Two-pointer flat-arena comment attachment fidelity check (`FMT-20`, `FMT-25`, `FMT-27`).
///
/// Compares each comment's text, its anchor (non-separator token position, see
/// [`AnchoredComment`]), and for single-line line comments its slot. Separators in
/// `allowed_seps` are excluded from anchors so steerable trailing-separator edits never count as
/// comment drift.
///
/// A comment of any kind that lies on a statement, declaration, or arm boundary must also stay on
/// its side of that boundary (see [`CommentSide`]). The anchor cannot detect that migration,
/// because no real token lies between the end of one statement and the start of the next.
pub(crate) fn check_comment_attachment_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
    allowed_seps: &BTreeSet<String>,
) -> Result<(), String> {
    if !before.node(before.root).has_comments() && !after.node(after.root).has_comments() {
        return Ok(());
    }
    let mut ib = ArenaCommentIter::new(before, allowed_seps);
    let mut ia = ArenaCommentIter::new(after, allowed_seps);
    let mut idx = 0usize;
    loop {
        match (ib.next(), ia.next()) {
            (Some(b), Some(a)) => {
                let (banchor, bslot, btext) = (b.anchor, b.slot, b.text);
                let (aanchor, aslot, atext) = (a.anchor, a.slot, a.text);
                if btext != atext {
                    return Err(format!(
                        "comment #{idx} text drifted: `{btext}` -> `{atext}`"
                    ));
                }
                if banchor != aanchor {
                    return Err(format!(
                        "comment #{idx} `{btext}` drifted across tokens: anchored after non-separator token #{banchor} -> #{aanchor}"
                    ));
                }
                if bslot != aslot
                    && b.kind != TriviaKind::BlockComment
                    && !btext.contains('\n')
                {
                    return Err(format!(
                        "line comment #{idx} `{btext}` changed slot: {bslot:?} -> {aslot:?}"
                    ));
                }
                let bgap = CommentGap::around(&ib, &b);
                let agap = CommentGap::around(&ia, &a);
                let (bside, aside) = (bgap.side(&b), agap.side(&a));
                if bside.follows_owner() != aside.follows_owner() && bgap.is_boundary() {
                    return Err(format!(
                        "comment #{idx} `{btext}` migrated across a statement, declaration, or arm boundary (between `{}` and `{}`): {bside:?} -> {aside:?}",
                        bgap.text(bgap.prev),
                        bgap.text(bgap.next)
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

fn trim_on_line_indent(s: &str) -> &str {
    if let Some(nl) = s.rfind('\n')
        && s[nl + 1..].bytes().all(|b| b == b' ' || b == b'\t')
    {
        return &s[..=nl];
    }
    s
}

/// Verifies that every `kayo-fmt: off .. kayo-fmt: on` verbatim region is preserved byte-for-byte
/// (normalizing `\r\n` to `\n` ONLY on `TriviaKind::Newline` items, allowing formatting of the
/// boundary transition immediately before a closing `kayo-fmt: on` comment and the canonical EOF
/// newline on unclosed regions).
///
/// # Errors
/// Returns a concise diagnostic if any verbatim region is missing, shifted, or modified.
pub(crate) fn check_verbatim_regions_fidelity_arena(
    before: &SyntaxArena,
    after: &SyntaxArena,
) -> Result<(), String> {
    if !before.has_fmt_toggle && !after.has_fmt_toggle {
        return Ok(());
    }
    let before_ranges = collect_fmt_off_payload_ranges(before);
    if before_ranges.is_empty() {
        return Ok(());
    }
    let after_ranges = collect_fmt_off_payload_ranges(after);
    if before_ranges.len() != after_ranges.len() {
        return Err(format!(
            "verbatim `kayo-fmt: off` region count changed: {} -> {}",
            before_ranges.len(),
            after_ranges.len()
        ));
    }
    for (idx, (&(bs, be, b_closed), &(as_, ae, a_closed))) in
        before_ranges.iter().zip(&after_ranges).enumerate()
    {
        if b_closed != a_closed {
            return Err(format!(
                "verbatim `kayo-fmt: off` region #{idx} open/closed state changed"
            ));
        }
        let b_raw = extract_verbatim_region_normalized(before, bs, be);
        let a_raw = extract_verbatim_region_normalized(after, as_, ae);
        // When closed by `kayo-fmt: on`, formatting resumes at the `on` comment (so only the
        // horizontal indentation immediately preceding `kayo-fmt: on` on its own line may be
        // canonicalized). Every newline and interior byte strictly inside the verbatim region
        // MUST match byte-for-byte!
        let (b_cmp, a_cmp) = if b_closed {
            (trim_on_line_indent(&b_raw), trim_on_line_indent(&a_raw))
        } else if !b_raw.ends_with('\n') && a_raw.strip_suffix('\n') == Some(b_raw.as_str()) {
            (b_raw.as_str(), b_raw.as_str())
        } else {
            (b_raw.as_str(), a_raw.as_str())
        };
        if b_cmp != a_cmp {
            return Err(format!(
                "verbatim `kayo-fmt: off` region #{idx} drifted ({})",
                first_diff_line(b_cmp, a_cmp)
            ));
        }
    }
    Ok(())
}

fn collect_fmt_off_payload_ranges(arena: &SyntaxArena) -> Vec<(usize, usize, bool)> {
    let src = arena.source();
    let mut ranges = Vec::new();
    let mut off_start = None;
    for (idx, t) in arena.tokens.iter().enumerate() {
        if !t.has_comments() {
            continue;
        }
        let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        for &item in arena
            .token_leading(tid)
            .iter()
            .chain(arena.token_trailing(tid).iter())
        {
            if item.is_comment()
                && let Some(toggle) = super::lint::comment_toggles_fmt(item.text(src))
            {
                let start = item.start as usize;
                if toggle && off_start.is_none() {
                    off_start = Some(start);
                } else if !toggle
                    && let Some(s) = off_start.take()
                {
                    ranges.push((s, start, true));
                }
            }
        }
    }
    if let Some(s) = off_start {
        ranges.push((s, src.len(), false));
    }
    ranges
}

fn extract_verbatim_region_normalized(arena: &SyntaxArena, start: usize, end: usize) -> String {
    let src = arena.source();
    let mut out = String::with_capacity(end.saturating_sub(start));
    for idx in 0..arena.tokens.len() {
        let tid = TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        let t = arena.token(tid);
        let full_start = t.full_start as usize;
        let full_end = full_start + t.full_len as usize;
        if full_end <= start {
            continue;
        }
        if full_start >= end {
            break;
        }
        for &tr in arena.token_leading(tid) {
            push_trivia_clipped(src, tr, start, end, &mut out);
        }
        let ts = t.text_start as usize;
        let te = ts + t.text_len as usize;
        let cs = ts.max(start);
        let ce = te.min(end);
        if cs < ce {
            out.push_str(&src[cs..ce]);
        }
        for &tr in arena.token_trailing(tid) {
            push_trivia_clipped(src, tr, start, end, &mut out);
        }
    }
    out
}

fn push_trivia_clipped(
    src: &str,
    tr: kayo_lang_core::lang::syntax_tree::ArenaTrivia,
    start: usize,
    end: usize,
    out: &mut String,
) {
    let s = tr.start as usize;
    let e = s + tr.len as usize;
    let cs = s.max(start);
    let ce = e.min(end);
    if cs >= ce {
        return;
    }
    if tr.kind == TriviaKind::Newline {
        out.push('\n');
    } else {
        out.push_str(&src[cs..ce]);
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::check_comment_attachment_fidelity_arena;
    use crate::parse_kayo_cst;

    fn check(before: &str, after: &str, seps: &BTreeSet<String>) -> Result<(), String> {
        let b = parse_kayo_cst(before);
        let a = parse_kayo_cst(after);
        assert!(b.is_ok(), "before must parse:\n{before}");
        assert!(a.is_ok(), "after must parse:\n{after}");
        check_comment_attachment_fidelity_arena(&b.arena, &a.arena, seps)
    }

    #[test]
    fn comment_anchor_rejects_drift_across_tokens_only() {
        let commas: BTreeSet<String> = std::iter::once(",".to_owned()).collect();
        let base = "fn f(a: Int, b: Int) -> Int {\n    a /* c */ + b\n}\n";

        let drifted = "fn f(a: Int, b: Int) -> Int {\n    a + /* c */ b\n}\n";
        let err = check(base, drifted, &commas).expect_err("block comment moved past `+`");
        assert!(err.contains("drifted across tokens"), "{err}");

        let reslotted = "fn f(a: Int, b: Int) -> Int {\n    a\n    /* c */ + b\n}\n";
        check(base, reslotted, &commas).expect("trailing `a` -> leading `+` keeps the anchor");

        let no_comma = "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2 // c\n    }\n}\n";
        let comma = "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2, // c\n    }\n}\n";
        check(no_comma, comma, &commas).expect("inserted trailing separator is not drift");
        let err = check(no_comma, comma, &BTreeSet::new())
            .expect_err("without the separator set, `,` is a real anchor token");
        assert!(err.contains("drifted across tokens"), "{err}");
    }

    const COMMENT_POSITIONS: &str = "// header line 1
// header line 2
/* multi-line
   declaration comment */
fn f(a: Int, b: Int) -> Int {
    /* before let
         second line */
    let x = a /* inline */ + b; /* after let
    second line */
    // before y
    let y = match x {
        // before arm 0
        0 => 1, // after arm 0
        /* before arm 1
           second line */
        1 => 2, /* after arm 1 */
        _ => 3,
        // last in match
    };
    x + y /* after tail */
    /* last in block */
}

/* before g */
fn g() -> Int {
    1
} /* after g */

fn h() -> Int {
    2
}
// end of file
";

    #[test]
    fn formatter_keeps_every_comment_on_its_side() {
        let seps = super::super::kayo_lang_engine().policy.separators();
        let squeezed: String = COMMENT_POSITIONS
            .lines()
            .flat_map(|l| [l.trim_start(), "\n"])
            .collect();
        let long_args = COMMENT_POSITIONS.replace("a /* inline */ + b", "a   /* inline */   +   b");
        for src in [COMMENT_POSITIONS, squeezed.as_str(), long_args.as_str()] {
            let out = crate::format_source(src).expect("format");
            check(src, &out, seps).expect("comments keep their sides");
        }
    }

    #[test]
    fn comment_migration_across_a_boundary_is_rejected() {
        let commas: BTreeSet<String> = std::iter::once(",".to_owned()).collect();
        let cases = [
            (
                "statement",
                "fn f() -> Int {\n    let x = 1; /* c\n    d */\n    let y = 2;\n    x + y\n}\n",
                "fn f() -> Int {\n    let x = 1;\n    /* c\n    d */\n    let y = 2;\n    x + y\n}\n",
            ),
            (
                "declaration",
                "fn f() -> Int {\n    1\n} /* c */\n\nfn g() -> Int {\n    2\n}\n",
                "fn f() -> Int {\n    1\n}\n\n/* c */\nfn g() -> Int {\n    2\n}\n",
            ),
            (
                "arm",
                "fn f(x: Int) -> Int {\n    match x {\n        0 => 1, /* c */\n        _ => 2,\n    }\n}\n",
                "fn f(x: Int) -> Int {\n    match x {\n        0 => 1,\n        /* c */\n        _ => 2,\n    }\n}\n",
            ),
            (
                "end of block",
                "fn f() -> Int {\n    1 /* c */\n}\n",
                "fn f() -> Int {\n    1\n    /* c */\n}\n",
            ),
            (
                "start of block",
                "fn f() -> Int { /* c */\n    1\n}\n",
                "fn f() -> Int {\n    /* c */\n    1\n}\n",
            ),
        ];
        for (name, a, b) in cases {
            check(a, a, &commas).expect("identical text");
            for (before, after) in [(a, b), (b, a)] {
                let err = check(before, after, &commas).expect_err(name);
                assert!(err.contains("migrated across"), "{name}: {err}");
            }
        }
    }

    #[test]
    fn comment_may_change_line_when_its_owner_is_unchanged() {
        let commas: BTreeSet<String> = std::iter::once(",".to_owned()).collect();
        for (before, after) in [
            (
                "fn f() -> Int { let x = 1; /* c */ x }\n",
                "fn f() -> Int {\n    let x = 1; /* c */\n    x\n}\n",
            ),
            (
                "fn f(b: Bool) -> Int { if b { 1 } /* c */ else { 2 } }\n",
                "fn f(b: Bool) -> Int { if b { 1 }\n/* c */ else { 2 } }\n",
            ),
            (
                "fn f(x: Int) -> Int { match x { 0 => 1, _ => 2 /* c */ } }\n",
                "fn f(x: Int) -> Int { match x { 0 => 1, _ => 2, /* c */\n} }\n",
            ),
        ] {
            check(before, after, &commas).expect("same owner");
        }
    }
}

//! Combined multi-pattern `regex-automata` hybrid lazy DFA lexer with anchored matching and
//! reusable scratch cache.

use kayo_kore::Span;
use regex_automata::hybrid::dfa::{Cache, DFA, OverlappingState};
use regex_automata::{Anchored, Input, MatchKind};
use smallvec::SmallVec;

use crate::FrontendError;
use crate::grammar::{Grammar, TokenKindId, TokenPattern};

const DEFAULT_LAYOUT_PATTERNS: [&str; 3] = [
    r"(/\*([^*]|(\*+([^*/])))*\*+/)",
    r"(//[^\n\r\x{0085}\x{2028}\x{2029}]*)",
    r"([\x20\t\n-\r\x{0085}\x{2028}\x{2029}]+)",
];

/// A single lexed token span with one or more tied winning [`TokenKindId`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexToken {
    /// Winning token kinds at `span` (length 1 when unambiguous; >1 when tied at equal length,
    /// literal/regex class, and precedence).
    pub kinds: SmallVec<[TokenKindId; 2]>,
    /// Exact byte span `[start, end)` in the tokenized input buffer.
    pub span: Span,
}

impl LexToken {
    /// Returns the primary winning [`TokenKindId`].
    #[inline]
    #[must_use]
    pub fn primary_kind(&self) -> TokenKindId {
        self.kinds[0]
    }

    /// Returns `true` if `kind` is one of the matched token kinds at this span.
    #[inline]
    #[must_use]
    pub fn matches_kind(&self, kind: TokenKindId) -> bool {
        self.kinds.contains(&kind)
    }

    /// Returns `true` if multiple distinct token kinds tied for this exact span.
    #[inline]
    #[must_use]
    pub fn is_ambiguous(&self) -> bool {
        self.kinds.len() > 1
    }

    /// Slices the matched lexeme text out of `source`.
    #[inline]
    #[must_use]
    pub fn lexeme<'a>(&self, source: &'a str) -> &'a str {
        &source[self.span.start as usize..self.span.end as usize]
    }
}

/// Reusable mutable scratch cache for [`Lexer`] avoiding per-call DFA cache allocations.
#[derive(Clone, Debug)]
pub struct LexerCache {
    token_cache: Option<Cache>,
    layout_cache: Option<Cache>,
}

#[derive(Clone, Copy, Debug)]
struct RegexTokenMeta {
    kind: TokenKindId,
    precedence: i32,
}

#[derive(Clone, Debug, Default)]
struct LiteralTrieNode {
    children: SmallVec<[(u8, u32); 4]>,
    matches: SmallVec<[(TokenKindId, i32); 1]>,
}

#[derive(Clone, Debug)]
struct LiteralTrie {
    root: [u32; 256],
    nodes: Vec<LiteralTrieNode>,
    has_any: bool,
}

impl LiteralTrie {
    const NONE: u32 = u32::MAX;

    fn new() -> Self {
        Self {
            root: [Self::NONE; 256],
            nodes: Vec::new(),
            has_any: false,
        }
    }

    fn insert(&mut self, literal: &str, kind: TokenKindId, precedence: i32) {
        let bytes = literal.as_bytes();
        if bytes.is_empty() {
            return;
        }
        self.has_any = true;
        let first = bytes[0] as usize;
        let mut cur = if self.root[first] == Self::NONE {
            let id = u32::try_from(self.nodes.len()).expect("trie node count fits in u32");
            self.nodes.push(LiteralTrieNode::default());
            self.root[first] = id;
            id
        } else {
            self.root[first]
        };

        for &b in &bytes[1..] {
            let next = match self.nodes[cur as usize]
                .children
                .binary_search_by_key(&b, |&(k, _)| k)
            {
                Ok(pos) => self.nodes[cur as usize].children[pos].1,
                Err(ins) => {
                    let id = u32::try_from(self.nodes.len()).expect("trie node count fits in u32");
                    self.nodes.push(LiteralTrieNode::default());
                    self.nodes[cur as usize].children.insert(ins, (b, id));
                    id
                }
            };
            cur = next;
        }
        let matches = &mut self.nodes[cur as usize].matches;
        if !matches.contains(&(kind, precedence)) {
            matches.push((kind, precedence));
        }
    }

    #[inline]
    fn longest_match(&self, bytes: &[u8], start: usize) -> Option<(usize, &[(TokenKindId, i32)])> {
        if !self.has_any || start >= bytes.len() {
            return None;
        }
        let mut cur = self.root[bytes[start] as usize];
        if cur == Self::NONE {
            return None;
        }
        let mut best: Option<(usize, &[(TokenKindId, i32)])> = None;
        let mut idx = start + 1;
        loop {
            let node = &self.nodes[cur as usize];
            if !node.matches.is_empty() {
                best = Some((idx, node.matches.as_slice()));
            }
            if idx >= bytes.len() {
                break;
            }
            let b = bytes[idx];
            match node.children.binary_search_by_key(&b, |&(k, _)| k) {
                Ok(pos) => {
                    cur = node.children[pos].1;
                    idx += 1;
                }
                Err(_) => break,
            }
        }
        best
    }
}

/// Multi-pattern hybrid lazy DFA + literal-trie lexer compiled once per [`Grammar`].
#[derive(Clone, Debug)]
pub struct Lexer {
    literal_trie: LiteralTrie,
    token_dfa: Option<Box<DFA>>,
    layout_dfa: Option<Box<DFA>>,
    regex_meta: Vec<RegexTokenMeta>,
}

impl Lexer {
    /// Compiles all literal terminals into a byte trie and all token regexes and `#Layout` rules
    /// of `grammar` into combined multi-pattern hybrid DFAs.
    ///
    /// # Errors
    /// Returns [`FrontendError::Lowering`] if any regex pattern fails to compile into a hybrid DFA.
    pub fn from_grammar(grammar: &Grammar) -> Result<Self, FrontendError> {
        let mut literal_trie = LiteralTrie::new();
        let mut regex_patterns: Vec<String> = Vec::new();
        let mut regex_meta: Vec<RegexTokenMeta> = Vec::new();

        for tok in &grammar.tokens {
            match &tok.pattern {
                TokenPattern::Literal(lit) => {
                    if lit.is_empty() {
                        continue;
                    }
                    literal_trie.insert(lit, tok.id, tok.precedence);
                }
                TokenPattern::Regex(rx) => {
                    regex_patterns.push(normalize_k_regex(rx));
                    regex_meta.push(RegexTokenMeta {
                        kind: tok.id,
                        precedence: tok.precedence,
                    });
                }
            }
        }

        let token_dfa = if regex_patterns.is_empty() {
            None
        } else {
            let dfa = DFA::builder()
                .configure(
                    DFA::config()
                        .match_kind(MatchKind::All)
                        .cache_capacity(1024 * 1024),
                )
                .build_many(&regex_patterns)
                .map_err(|err| {
                    FrontendError::Lowering(format!("failed to compile token hybrid DFA: {err}"))
                })?;
            Some(Box::new(dfa))
        };

        let layout_patterns: Vec<String> = if grammar.custom_layout.is_empty() {
            DEFAULT_LAYOUT_PATTERNS
                .iter()
                .map(|&pat| pat.to_owned())
                .collect()
        } else {
            grammar
                .custom_layout
                .iter()
                .map(|pat| normalize_k_regex(pat))
                .collect()
        };

        let layout_dfa = if layout_patterns.is_empty() {
            None
        } else {
            let dfa = DFA::builder()
                .configure(DFA::config().match_kind(MatchKind::All))
                .build_many(&layout_patterns)
                .map_err(|err| {
                    FrontendError::Lowering(format!("failed to compile layout hybrid DFA: {err}"))
                })?;
            Some(Box::new(dfa))
        };

        Ok(Self {
            literal_trie,
            token_dfa,
            layout_dfa,
            regex_meta,
        })
    }

    /// Creates a reusable [`LexerCache`] bound to this lexer's DFAs.
    #[must_use]
    pub fn create_cache(&self) -> LexerCache {
        LexerCache {
            token_cache: self.token_dfa.as_deref().map(DFA::create_cache),
            layout_cache: self.layout_dfa.as_deref().map(DFA::create_cache),
        }
    }

    /// Tokenizes `input` into a freshly allocated vector of [`LexToken`]s.
    ///
    /// # Errors
    /// Returns [`FrontendError::Parse`] if an unrecognized character sequence is encountered or if
    /// `input` exceeds the `u32` span limit.
    pub fn tokenize(
        &self,
        input: &str,
        cache: &mut LexerCache,
    ) -> Result<Vec<LexToken>, FrontendError> {
        let mut out = Vec::new();
        self.tokenize_into(input, cache, &mut out)?;
        Ok(out)
    }

    /// Tokenizes `input` into a caller-provided reusable buffer `out`.
    ///
    /// # Errors
    /// Returns [`FrontendError::Parse`] if an unrecognized character sequence is encountered or if
    /// `input` exceeds the `u32` span limit.
    pub fn tokenize_into(
        &self,
        input: &str,
        cache: &mut LexerCache,
        out: &mut Vec<LexToken>,
    ) -> Result<(), FrontendError> {
        out.clear();
        if u32::try_from(input.len()).is_err() {
            return Err(FrontendError::Parse(
                "lexer input exceeds 4 GiB span limit".to_owned(),
            ));
        }

        let bytes = input.as_bytes();
        let mut pos = 0_usize;
        let len = input.len();
        let mut rx_winners: SmallVec<[usize; 4]> = SmallVec::new();

        while pos < len {
            pos = self.skip_layout(input, pos, cache)?;
            if pos >= len {
                break;
            }

            if !self.literal_trie.has_any && self.token_dfa.is_none() {
                return Err(FrontendError::Parse(format!(
                    "unexpected input at byte {pos}: grammar defines no lexical tokens"
                )));
            }

            let lit_match = self.literal_trie.longest_match(bytes, pos);

            let mut rx_end = pos;
            rx_winners.clear();
            if let Some(token_dfa) = &self.token_dfa {
                let Some(token_cache) = &mut cache.token_cache else {
                    return Err(FrontendError::Parse(
                        "lexer cache missing token DFA state".to_owned(),
                    ));
                };
                let slice_input = Input::new(input).range(pos..).anchored(Anchored::Yes);
                let mut state = OverlappingState::start();

                loop {
                    token_dfa
                        .try_search_overlapping_fwd(token_cache, &slice_input, &mut state)
                        .map_err(|err| {
                            FrontendError::Parse(format!("token lexer error at byte {pos}: {err}"))
                        })?;
                    let Some(hm) = state.get_match() else {
                        break;
                    };
                    let end = hm.offset();
                    if end <= pos {
                        continue;
                    }
                    let pat = hm.pattern().as_usize();
                    if end > rx_end {
                        rx_end = end;
                        rx_winners.clear();
                        rx_winners.push(pat);
                    } else if end == rx_end && !rx_winners.contains(&pat) {
                        rx_winners.push(pat);
                    }
                }
            }

            let (best_end, kinds) = if let Some((lit_end, entries)) = lit_match
                && lit_end > pos
                && lit_end >= rx_end
            {
                (lit_end, select_literal_kinds(entries))
            } else if rx_end > pos {
                (rx_end, self.select_regex_kinds(&rx_winners))
            } else {
                let preview = unexpected_preview(&input[pos..]);
                return Err(FrontendError::Parse(format!(
                    "unexpected token `{preview}` at byte {pos}"
                )));
            };

            out.push(LexToken {
                kinds,
                span: byte_span(pos, best_end),
            });
            pos = best_end;
        }

        Ok(())
    }

    fn skip_layout(
        &self,
        input: &str,
        mut pos: usize,
        cache: &mut LexerCache,
    ) -> Result<usize, FrontendError> {
        let (Some(layout_dfa), Some(layout_cache)) = (&self.layout_dfa, &mut cache.layout_cache)
        else {
            return Ok(pos);
        };
        let len = input.len();
        while pos < len {
            let slice_input = Input::new(input).range(pos..).anchored(Anchored::Yes);
            match layout_dfa.try_search_fwd(layout_cache, &slice_input) {
                Ok(Some(hm)) if hm.offset() > pos => {
                    pos = hm.offset();
                }
                Ok(_) => break,
                Err(err) => {
                    return Err(FrontendError::Parse(format!(
                        "layout lexer error at byte {pos}: {err}"
                    )));
                }
            }
        }
        Ok(pos)
    }

    fn select_regex_kinds(&self, winners: &[usize]) -> SmallVec<[TokenKindId; 2]> {
        let mut best_prec = i32::MIN;
        for &idx in winners {
            let prec = self.regex_meta[idx].precedence;
            if prec > best_prec {
                best_prec = prec;
            }
        }
        let mut kinds = SmallVec::new();
        for &idx in winners {
            let meta = self.regex_meta[idx];
            if meta.precedence == best_prec && !kinds.contains(&meta.kind) {
                kinds.push(meta.kind);
            }
        }
        kinds
    }
}

fn select_literal_kinds(entries: &[(TokenKindId, i32)]) -> SmallVec<[TokenKindId; 2]> {
    let mut best_prec = i32::MIN;
    for &(_, prec) in entries {
        if prec > best_prec {
            best_prec = prec;
        }
    }
    let mut kinds = SmallVec::new();
    for &(kind, prec) in entries {
        if prec == best_prec && !kinds.contains(&kind) {
            kinds.push(kind);
        }
    }
    kinds
}

fn normalize_k_regex(pattern: &str) -> String {
    let mut out = String::with_capacity(pattern.len());
    let mut chars = pattern.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some(' ') => out.push_str(r"\x20"),
                Some(next) => {
                    out.push('\\');
                    out.push(next);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn byte_span(start: usize, end: usize) -> Span {
    Span::new(
        u32::try_from(start).expect("start offset fits in u32"),
        u32::try_from(end).expect("end offset fits in u32"),
    )
}

fn unexpected_preview(tail: &str) -> String {
    tail.chars().take(16).collect()
}

#[cfg(test)]
mod tests {
    use super::Lexer;
    use crate::grammar::{Grammar, TokenPattern};
    use crate::outer::parse_outer_file;

    #[test]
    fn longest_match_literal_over_regex_and_comment_skipping() {
        let src = r#"
            module LEX-DEMO
              syntax Id ::= r"[a-zA-Z][a-zA-Z0-9]*" [token]
              syntax Num ::= r"[0-9]+" [token]
              syntax Stmt ::= "if" Id "then" Num
                            | "iff" Id
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "LEX-DEMO").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();

        let input = "/* lead */ if ifx // comment\n then 42 iff";
        let tokens = lexer.tokenize(input, &mut cache).expect("lexes cleanly");

        let lexemes: Vec<&str> = tokens.iter().map(|tok| tok.lexeme(input)).collect();
        assert_eq!(lexemes, vec!["if", "ifx", "then", "42", "iff"]);

        // "if" prefers literal over regex Id; "ifx" wins by longest match as regex Id.
        assert!(matches!(
            grammar.tokens[tokens[0].primary_kind().index()].pattern,
            TokenPattern::Literal(ref lit) if lit == "if"
        ));
        assert!(matches!(
            grammar.tokens[tokens[1].primary_kind().index()].pattern,
            TokenPattern::Regex(_)
        ));
        assert!(matches!(
            grammar.tokens[tokens[4].primary_kind().index()].pattern,
            TokenPattern::Literal(ref lit) if lit == "iff"
        ));
    }

    #[test]
    fn anchored_matching_fails_at_unmatched_prefix_without_scanning_ahead() {
        let src = r#"
            module ANCHOR
              syntax Word ::= r"[a-z]+" [token]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "ANCHOR").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();

        // '@' does not match; anchored matching must immediately fail at byte 0 rather than
        // skipping ahead to "hello".
        let err = lexer
            .tokenize("@hello", &mut cache)
            .expect_err("unmatched leading byte must error");
        assert!(err.to_string().contains("byte 0"));
    }

    #[test]
    fn reusable_cache_and_buffer_tokenize_multiple_inputs() {
        let src = r#"
            module REUSE
              syntax #Layout ::= r"(\\/\\*([^\\*]|(\\*+([^\\*\\/])))*\\*+\\/)|(\\/\\/[^\\n]*)|([\\ \\t\\n-\\r])"
              syntax KoreId ::= r"[A-Za-z][A-Za-z0-9'\\-]*" [token]
              syntax KoreSlashId ::= r"[\\\\][A-Za-z][A-Za-z0-9'\\-]*" [token]
              syntax Pat ::= "\\top" "{" KoreId "}" "(" ")"
                           | KoreSlashId
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar =
            Grammar::from_outer_modules(&file.modules, "REUSE").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();
        let mut buf = Vec::new();

        lexer
            .tokenize_into(r"\top{SortBool}()", &mut cache, &mut buf)
            .expect("first input lexes");
        assert_eq!(buf.len(), 6);
        assert!(matches!(
            grammar.tokens[buf[0].primary_kind().index()].pattern,
            TokenPattern::Literal(ref lit) if lit == r"\top"
        ));

        lexer
            .tokenize_into(r"/* c */ \topper", &mut cache, &mut buf)
            .expect("second input lexes");
        assert_eq!(buf.len(), 1);
        assert_eq!(buf[0].lexeme(r"/* c */ \topper"), r"\topper");
        assert!(matches!(
            grammar.tokens[buf[0].primary_kind().index()].pattern,
            TokenPattern::Regex(_)
        ));
    }

    #[test]
    fn preserves_ambiguous_token_kinds_on_exact_tie() {
        let src = r#"
            module TIE
              syntax A ::= r"[a-z]+" [token]
              syntax B ::= r"[a-z_]+" [token]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("outer parses");
        let grammar = Grammar::from_outer_modules(&file.modules, "TIE").expect("grammar builds");
        let lexer = Lexer::from_grammar(&grammar).expect("lexer builds");
        let mut cache = lexer.create_cache();

        let tokens = lexer.tokenize("abc", &mut cache).expect("lexes");
        assert_eq!(tokens.len(), 1);
        assert!(tokens[0].is_ambiguous());
        assert_eq!(tokens[0].kinds.len(), 2);
    }
}

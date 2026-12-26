#![forbid(unsafe_code)]
//! Shared multi-nonterminal EBNF -> CFG lowering, `LL(1)` / `LALR(1)` automaton builder,
//! bounded ambiguity witness finder, and maximal-munch lexer for [`CoreGrammar`].
//!
//! One single source of truth powers:
//! 1. Formal grammar unambiguity & class analysis (`LL(1)` / `LR(1)` + ambiguity witness) in
//!    `audit::grammar_analysis`.
//! 2. Linear-time `O(n)` table-driven parsing in `core_eval` (`G_parse`, `G_parse_str`, `G_lex`).
//! 3. Table-driven parser codegen in `NativeLayer`.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use crate::lang::core_ir::{Assoc, GrammarItem, GrammarRepeat, GrammarRhs, IntWidth, TypeExpr};
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreTokenSpec};
use serde::{Deserialize, Serialize};

/// Single state in a compiled deterministic token automaton ([`TokenDfa`]).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TokenDfaState {
    /// Whether reaching this state at end-of-token accepts.
    pub accept: bool,
    /// Sorted, non-overlapping inclusive byte-range transitions `(lo, hi, next_state)`.
    pub transitions: Vec<(u8, u8, u32)>,
}

/// Self-contained, deterministic byte-level DFA compiled from a token regex pattern.
///
/// Built once during elaboration via `regex-automata` and consumed identically by `CoreEval`,
/// `Native`, `Symbolic`, and `Lean` backends with zero prefix-sniffing heuristics.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TokenDfa {
    /// Start state index in [`Self::states`].
    pub start: u32,
    /// Reachable DFA states.
    pub states: Vec<TokenDfaState>,
}

impl TokenDfa {
    /// Step one byte from `state`, returning the next state index or `None` on dead transition.
    #[must_use]
    pub fn step(&self, state: u32, byte: u8) -> Option<u32> {
        let st = self.states.get(state as usize)?;
        for &(lo, hi, next) in &st.transitions {
            if byte < lo {
                return None;
            }
            if byte <= hi {
                return Some(next);
            }
        }
        None
    }

    /// Returns `true` iff the entire non-empty byte slice of `s` is accepted by this DFA.
    #[must_use]
    pub fn matches_exact(&self, s: &str) -> bool {
        if s.is_empty() || self.states.is_empty() {
            return false;
        }
        let mut st = self.start;
        for &b in s.as_bytes() {
            let Some(next) = self.step(st, b) else {
                return false;
            };
            st = next;
        }
        self.states.get(st as usize).is_some_and(|s| s.accept)
    }

    /// Returns the longest non-empty byte prefix of `rest` accepted by this DFA.
    #[must_use]
    pub fn longest_prefix(&self, rest: &str) -> Option<usize> {
        if rest.is_empty() || self.states.is_empty() {
            return None;
        }
        let mut st = self.start;
        let mut best: Option<usize> = None;
        for (idx, &b) in rest.as_bytes().iter().enumerate() {
            let Some(next) = self.step(st, b) else {
                break;
            };
            st = next;
            if self.states[st as usize].accept {
                best = Some(idx + 1);
            }
        }
        best
    }
}

/// Precompiled `TextMate` / Oniguruma-compatible regex pattern backed by `regex-automata` hybrid
/// DFA, supporting full-string anchored matching (`\A(?:pattern)\z`) without re-compiling per token
/// (`GGEN-4`).
pub struct CompiledRegexPattern {
    dfa: regex_automata::hybrid::dfa::DFA,
}

impl CompiledRegexPattern {
    /// Compiles `pattern` for full-token anchored matching (`\A(?:pattern)\z`).
    ///
    /// # Errors
    /// Returns an error message when `pattern` fails to compile as a regex.
    pub fn compile_full(pattern: &str) -> Result<Self, String> {
        use regex_automata::hybrid::dfa::{self, DFA};
        let anchored = format!(r"\A(?:{pattern})\z");
        let dfa = DFA::builder()
            .configure(dfa::Config::new().unicode_word_boundary(true))
            .build(&anchored)
            .map_err(|e| format!("invalid regex `{pattern}`: {e}"))?;
        Ok(Self { dfa })
    }

    /// Returns `true` iff `text` matches the entire compiled pattern (`\A(?:pattern)\z`).
    ///
    /// # Errors
    /// Returns an error message on DFA search failure.
    pub fn matches_full(&self, text: &str) -> Result<bool, String> {
        use regex_automata::Input;
        let mut cache = self.dfa.create_cache();
        let hit = self
            .dfa
            .try_search_fwd(&mut cache, &Input::new(text))
            .map_err(|e| format!("regex search error: {e}"))?;
        Ok(hit.is_some())
    }
}

/// Validates a `TextMate` / Oniguruma-compatible regex `pattern` via `regex-automata` hybrid DFA
/// and checks whether it matches `haystack` (if provided). Pure Rust & `wasm32`-clean (`GGEN-4`).
///
/// # Errors
/// Returns an error message when `pattern` fails to compile as a regex.
pub fn validate_regex_pattern(pattern: &str, haystack: Option<&str>) -> Result<bool, String> {
    use regex_automata::Input;
    use regex_automata::hybrid::dfa::{self, DFA};

    let dfa = DFA::builder()
        .configure(dfa::Config::new().unicode_word_boundary(true))
        .build(pattern)
        .map_err(|e| format!("invalid regex `{pattern}`: {e}"))?;
    let Some(text) = haystack else {
        return Ok(false);
    };
    let mut cache = dfa.create_cache();
    let hit = dfa
        .try_search_fwd(&mut cache, &Input::new(text))
        .map_err(|e| format!("regex search error on `{pattern}`: {e}"))?;
    Ok(hit.is_some())
}

const MAX_PORTABLE_REPEAT: u64 = 256;
const MAX_PORTABLE_NODES: usize = 2048;
const MAX_PORTABLE_NESTING: usize = 64;

const fn is_portable_escapeable_ascii(b: u8) -> bool {
    b < 128 && !b.is_ascii_alphanumeric() && b != b'<' && b != b'>'
}

const fn portable_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'A'..=b'F' => Some(b - b'A' + 10),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

fn parse_portable_escape_byte(bytes: &[u8], idx: usize) -> Option<(u8, usize)> {
    let &b = bytes.get(idx)?;
    match b {
        b'n' => Some((b'\n', idx + 1)),
        b'r' => Some((b'\r', idx + 1)),
        b't' => Some((b'\t', idx + 1)),
        b'f' => Some((0x0C, idx + 1)),
        b'v' => Some((0x0B, idx + 1)),
        b'a' => Some((0x07, idx + 1)),
        b'x' => {
            let hi = portable_hex_nibble(*bytes.get(idx + 1)?)?;
            let lo = portable_hex_nibble(*bytes.get(idx + 2)?)?;
            Some((hi * 16 + lo, idx + 3))
        }
        _ if is_portable_escapeable_ascii(b) => Some((b, idx + 1)),
        _ => None,
    }
}

fn emit_portable_byte(out: &mut String, b: u8, ci: bool) {
    use std::fmt::Write as _;
    if ci && b.is_ascii_alphabetic() {
        let up = b.to_ascii_uppercase() as char;
        let lo = b.to_ascii_lowercase() as char;
        let _ = write!(out, "[{up}{lo}]");
    } else if b < 128 {
        let _ = write!(out, "\\x{b:02x}");
    } else {
        out.push(char::from(b));
    }
}

fn emit_ascii_bitmap_ranges(out: &mut String, allowed: &[bool; 128]) {
    use std::fmt::Write as _;
    let mut b = 0usize;
    while b < 128 {
        if !allowed[b] {
            b += 1;
            continue;
        }
        let lo = b;
        while b + 1 < 128 && allowed[b + 1] {
            b += 1;
        }
        if lo == b {
            let _ = write!(out, "\\x{lo:02x}");
        } else {
            let _ = write!(out, "\\x{lo:02x}-\\x{b:02x}");
        }
        b += 1;
    }
}

struct PortableShorthand {
    ranges: &'static [(u8, u8)],
    ws: bool,
    non_ws: bool,
}

const fn portable_class_shorthand(b: u8) -> Option<PortableShorthand> {
    match b {
        b'd' => Some(PortableShorthand {
            ranges: &[(b'0', b'9')],
            ws: false,
            non_ws: false,
        }),
        b'D' => Some(PortableShorthand {
            ranges: &[(0, b'0' - 1), (b'9' + 1, 127)],
            ws: false,
            non_ws: false,
        }),
        b'w' => Some(PortableShorthand {
            ranges: &[(b'0', b'9'), (b'A', b'Z'), (b'_', b'_'), (b'a', b'z')],
            ws: false,
            non_ws: false,
        }),
        b'W' => Some(PortableShorthand {
            ranges: &[
                (0, b'0' - 1),
                (b'9' + 1, b'A' - 1),
                (b'Z' + 1, b'_' - 1),
                (b'_' + 1, b'a' - 1),
                (b'z' + 1, 127),
            ],
            ws: false,
            non_ws: false,
        }),
        b's' => Some(PortableShorthand {
            ranges: &[(9, 13), (32, 32)],
            ws: true,
            non_ws: false,
        }),
        b'S' => Some(PortableShorthand {
            ranges: &[(0, 8), (14, 31), (33, 127)],
            ws: false,
            non_ws: true,
        }),
        _ => None,
    }
}

fn portable_class_set_op(bytes: &[u8], idx: usize) -> bool {
    matches!(
        (bytes.get(idx), bytes.get(idx + 1)),
        (Some(b'-'), Some(b'-')) | (Some(b'&'), Some(b'&')) | (Some(b'~'), Some(b'~'))
    )
}

fn portable_class_range_hi(bytes: &[u8], pos: usize) -> Option<(u8, usize)> {
    let &b = bytes.get(pos)?;
    if b == b'\\' {
        let &nb = bytes.get(pos + 1)?;
        if portable_class_shorthand(nb).is_some() {
            return None;
        }
        parse_portable_escape_byte(bytes, pos + 1)
    } else if b == b'[' || portable_class_set_op(bytes, pos) || b >= 128 {
        None
    } else {
        Some((b, pos + 1))
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exact mirror of self-hosted eval_base.kayo character-class dialect"
)]
fn normalize_portable_class(
    pattern: &str,
    bytes: &[u8],
    start: usize,
    ci: bool,
) -> Result<(String, usize), String> {
    let len = bytes.len();
    let (neg, mut idx) = if bytes.get(start) == Some(&b'^') {
        (true, start + 1)
    } else {
        (false, start)
    };
    let mut first = true;
    let mut has_any_ascii = false;
    let mut ascii = [false; 128];
    let mut has_shorthand = false;
    let mut has_ws = false;
    let mut has_non_ws = false;
    let mut mb_chars = String::new();

    while idx < len {
        let b = bytes[idx];
        if (!first || has_any_ascii || !mb_chars.is_empty()) && b == b']' {
            if ci {
                let mut folded = ascii;
                for c in b'a'..=b'z' {
                    if ascii[usize::from(c)] {
                        folded[usize::from(c - 32)] = true;
                    }
                }
                for c in b'A'..=b'Z' {
                    if ascii[usize::from(c)] {
                        folded[usize::from(c + 32)] = true;
                    }
                }
                ascii = folded;
            }
            let mut cls = String::new();
            if neg {
                if has_shorthand {
                    let mut inv = [false; 128];
                    for (i, slot) in inv.iter_mut().enumerate() {
                        *slot = !ascii[i];
                    }
                    if inv.iter().any(|&v| v) {
                        cls.push('[');
                        emit_ascii_bitmap_ranges(&mut cls, &inv);
                        cls.push(']');
                    } else {
                        cls.push_str(r"[^\x00-\u{10FFFF}]");
                    }
                } else {
                    cls.push_str("[^");
                    emit_ascii_bitmap_ranges(&mut cls, &ascii);
                    cls.push_str(&mb_chars);
                    cls.push(']');
                }
            } else {
                let any_pos = ascii.iter().any(|&v| v);
                if !any_pos && mb_chars.is_empty() && !has_ws && !has_non_ws {
                    cls.push_str(r"[^\x00-\u{10FFFF}]");
                } else {
                    cls.push('[');
                    emit_ascii_bitmap_ranges(&mut cls, &ascii);
                    cls.push_str(&mb_chars);
                    if has_ws {
                        cls.push_str(r"\s");
                    }
                    if has_non_ws {
                        cls.push_str(r"\S");
                    }
                    cls.push(']');
                }
            }
            return Ok((cls, idx + 1));
        }
        if first && b == b']' {
            ascii[usize::from(b']')] = true;
            has_any_ascii = true;
            first = false;
            idx += 1;
        } else if first && b == b'-' {
            ascii[usize::from(b'-')] = true;
            has_any_ascii = true;
            idx += 1;
        } else if b == b'[' || portable_class_set_op(bytes, idx) {
            return Err(format!(
                "unsupported character class operator in token regex `{pattern}`"
            ));
        } else if b == b'\\' {
            let &nb = bytes
                .get(idx + 1)
                .ok_or_else(|| format!("unterminated escape in token regex `{pattern}`"))?;
            if let Some(sh) = portable_class_shorthand(nb) {
                if bytes.get(idx + 2) == Some(&b'-')
                    && bytes.get(idx + 3).is_some_and(|&c| c != b']')
                {
                    return Err(format!(
                        "invalid shorthand range in token regex `{pattern}`"
                    ));
                }
                for &(lo, hi) in sh.ranges {
                    for c in lo..=hi {
                        ascii[usize::from(c)] = true;
                    }
                }
                has_any_ascii = true;
                has_shorthand = true;
                has_ws |= sh.ws;
                has_non_ws |= sh.non_ws;
                first = false;
                idx += 2;
            } else {
                let (lo, after_lo) = parse_portable_escape_byte(bytes, idx + 1).ok_or_else(
                    || format!("unsupported escape in character class of `{pattern}`"),
                )?;
                if lo >= 128 {
                    if bytes.get(after_lo) == Some(&b'-')
                        && bytes.get(after_lo + 1).is_some_and(|&c| c != b']')
                    {
                        return Err(format!(
                            "unsupported non-ASCII range in character class of `{pattern}`"
                        ));
                    }
                    mb_chars.push(char::from(lo));
                    first = false;
                    idx = after_lo;
                } else if bytes.get(after_lo) == Some(&b'-')
                    && bytes.get(after_lo + 1).is_some_and(|&c| c != b']')
                {
                    if bytes.get(after_lo + 1) == Some(&b'-') {
                        return Err(format!(
                            "unsupported `--` operator in character class of `{pattern}`"
                        ));
                    }
                    let (hi, after_hi) = portable_class_range_hi(bytes, after_lo + 1)
                        .ok_or_else(|| format!("invalid class range in token regex `{pattern}`"))?;
                    if hi < lo || hi >= 128 {
                        return Err(format!("invalid class range in token regex `{pattern}`"));
                    }
                    for c in lo..=hi {
                        ascii[usize::from(c)] = true;
                    }
                    has_any_ascii = true;
                    first = false;
                    idx = after_hi;
                } else {
                    ascii[usize::from(lo)] = true;
                    has_any_ascii = true;
                    first = false;
                    idx = after_lo;
                }
            }
        } else if b >= 128 {
            let ch = pattern[idx..]
                .chars()
                .next()
                .ok_or_else(|| format!("invalid UTF-8 in token regex `{pattern}`"))?;
            let after_mb = idx + ch.len_utf8();
            if bytes.get(after_mb) == Some(&b'-')
                && bytes.get(after_mb + 1).is_some_and(|&c| c != b']')
            {
                return Err(format!(
                    "unsupported non-ASCII range in character class of `{pattern}`"
                ));
            }
            mb_chars.push(ch);
            first = false;
            idx = after_mb;
        } else {
            let after_lo = idx + 1;
            if bytes.get(after_lo) == Some(&b'-')
                && bytes.get(after_lo + 1).is_some_and(|&c| c != b']')
            {
                if bytes.get(after_lo + 1) == Some(&b'-') {
                    return Err(format!(
                        "unsupported `--` operator in character class of `{pattern}`"
                    ));
                }
                let (hi, after_hi) = portable_class_range_hi(bytes, after_lo + 1)
                    .ok_or_else(|| format!("invalid class range in token regex `{pattern}`"))?;
                if hi < b || hi >= 128 {
                    return Err(format!("invalid class range in token regex `{pattern}`"));
                }
                for c in b..=hi {
                    ascii[usize::from(c)] = true;
                }
                has_any_ascii = true;
                first = false;
                idx = after_hi;
            } else {
                ascii[usize::from(b)] = true;
                has_any_ascii = true;
                first = false;
                idx = after_lo;
            }
        }
    }
    Err(format!("unterminated character class in token regex `{pattern}`"))
}

enum PortableGroupHeader {
    Scoped(bool, bool, usize),
    Inline(bool, bool, usize),
}

fn parse_portable_named_group(bytes: &[u8], mut idx: usize, pattern: &str) -> Result<usize, String> {
    let mut saw = false;
    while let Some(&b) = bytes.get(idx) {
        if b == b'>' {
            if saw {
                return Ok(idx + 1);
            }
            return Err(format!("empty capture group name in token regex `{pattern}`"));
        }
        let ok = if saw {
            b.is_ascii_alphanumeric() || b == b'_'
        } else {
            b.is_ascii_alphabetic() || b == b'_'
        };
        if !ok {
            return Err(format!(
                "invalid capture group name in token regex `{pattern}`"
            ));
        }
        saw = true;
        idx += 1;
    }
    Err(format!(
        "unterminated capture group name in token regex `{pattern}`"
    ))
}

fn parse_portable_flags(
    bytes: &[u8],
    mut idx: usize,
    mut ci: bool,
    mut dot_nl: bool,
    pattern: &str,
) -> Result<PortableGroupHeader, String> {
    let mut neg = false;
    let mut saw_any = false;
    let mut saw_after_neg = false;
    while let Some(&b) = bytes.get(idx) {
        match b {
            b':' => {
                if saw_any && (!neg || saw_after_neg) {
                    return Ok(PortableGroupHeader::Scoped(ci, dot_nl, idx + 1));
                }
                return Err(format!("invalid group flags in token regex `{pattern}`"));
            }
            b')' => {
                if saw_any && (!neg || saw_after_neg) {
                    return Ok(PortableGroupHeader::Inline(ci, dot_nl, idx + 1));
                }
                return Err(format!("invalid inline flags in token regex `{pattern}`"));
            }
            b'-' if !neg => {
                neg = true;
                saw_after_neg = false;
            }
            b'i' => {
                ci = !neg;
                saw_any = true;
                saw_after_neg |= neg;
            }
            b's' => {
                dot_nl = !neg;
                saw_any = true;
                saw_after_neg |= neg;
            }
            b'u' if !neg => {
                saw_any = true;
            }
            _ => {
                return Err(format!(
                    "unsupported regex flag `{}` in token regex `{pattern}`",
                    char::from(b)
                ));
            }
        }
        idx += 1;
    }
    Err(format!("unterminated group header in token regex `{pattern}`"))
}

fn parse_portable_u64(bytes: &[u8], mut idx: usize) -> Option<(u64, bool, usize)> {
    let mut acc = 0u64;
    let mut saw = false;
    let mut overflow = false;
    while let Some(&b) = bytes.get(idx) {
        if b.is_ascii_digit() {
            let d = u64::from(b - b'0');
            if overflow || acc > MAX_PORTABLE_REPEAT {
                acc = MAX_PORTABLE_REPEAT;
                overflow = true;
            } else {
                let v = acc * 10 + d;
                if v > MAX_PORTABLE_REPEAT {
                    acc = MAX_PORTABLE_REPEAT;
                    overflow = true;
                } else {
                    acc = v;
                }
            }
            saw = true;
            idx += 1;
        } else {
            break;
        }
    }
    saw.then_some((acc, overflow, idx))
}

fn parse_portable_brace_quant(
    bytes: &[u8],
    idx: usize,
    pattern: &str,
) -> Result<(u64, Option<u64>, usize), String> {
    let (min_n, min_over, pos1) = parse_portable_u64(bytes, idx)
        .ok_or_else(|| format!("invalid brace quantifier in token regex `{pattern}`"))?;
    match bytes.get(pos1) {
        Some(&b'}') => {
            if min_over {
                Err(format!(
                    "repeat count exceeds portable limit ({MAX_PORTABLE_REPEAT}) in `{pattern}`"
                ))
            } else {
                Ok((min_n, Some(min_n), pos1 + 1))
            }
        }
        Some(&b',') => {
            let pos2 = pos1 + 1;
            if bytes.get(pos2) == Some(&b'}') {
                if min_over {
                    Err(format!(
                        "repeat count exceeds portable limit ({MAX_PORTABLE_REPEAT}) in `{pattern}`"
                    ))
                } else {
                    Ok((min_n, None, pos2 + 1))
                }
            } else {
                let (max_n, max_over, pos3) = parse_portable_u64(bytes, pos2)
                    .ok_or_else(|| format!("invalid brace quantifier in token regex `{pattern}`"))?;
                if bytes.get(pos3) != Some(&b'}') || min_over || max_over || max_n < min_n {
                    Err(format!(
                        "invalid or oversized brace quantifier in token regex `{pattern}`"
                    ))
                } else {
                    Ok((min_n, Some(max_n), pos3 + 1))
                }
            }
        }
        _ => Err(format!("invalid brace quantifier in token regex `{pattern}`")),
    }
}

/// Validates and normalizes `pattern` into the portable Kayo token-regex dialect shared
/// across Rust `CoreEval`, CST, Native, Lean 4, `semantics/kayo-regex`, and `eval_base.kayo`:
/// - ASCII-only `(?i)` case folding (preventing Unicode Kelvin/long-s mismatches),
/// - ASCII `\d`/`\D`/`\w`/`\W` and Unicode `White_Space` `\s`/`\S`,
/// - negated character classes with shorthands restricted to ASCII,
/// - rejects non-portable PCRE/Unicode-property constructs (`\p`, `[[:alpha:]]`, `\u`, `\x{`,
///   class set ops `--`/`&&`/`~~`, nested `[`, unsupported flags `(?m)`/`(?x)`/`(?U)`/`(?-u)`,
///   repeat counts `> 256`, cumulative quantifier-expansion budget `> 2048`, or
///   group/quantifier nesting depth `> 64`).
///
/// Note: `compile_token_dfa` additionally enforces an operational `MAX_DFA_STATES = 4096`
/// table-materialization cap when compiling a valid portable regex into a flat `[state * 256]`
/// `TokenDfa` (e.g., exponential subset-construction patterns like `(?:a|b)*a(?:a|b){12}`),
/// whereas lazy Antimirov derivative engines are bounded by evaluation fuel.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass portable token-regex validator and normalizer matching kayo-regex"
)]
fn normalize_portable_token_regex(pattern: &str) -> Result<String, String> {
    use std::fmt::Write as _;

    let nesting_err = || {
        format!(
            "group/quantifier nesting depth exceeds portable limit ({MAX_PORTABLE_NESTING}) in token regex `{pattern}`"
        )
    };
    let nodes_err = || {
        format!(
            "expanded node count exceeds portable limit ({MAX_PORTABLE_NODES}) in token regex `{pattern}`"
        )
    };

    let bytes = pattern.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len + 16);
    let mut idx = 0usize;
    let mut ci = false;
    let mut dot_nl = false;
    let mut last_nodes: Option<usize> = None;
    let mut last_depth: Option<usize> = None;
    let mut group_nodes: usize = 0;
    let mut group_max_depth: usize = 0;
    let mut stack: Vec<(bool, bool, usize, usize)> = Vec::new();

    while idx < len {
        let b = bytes[idx];
        match b {
            b'|' => {
                out.push('|');
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                last_nodes = None;
                last_depth = None;
                idx += 1;
            }
            b'(' => {
                if bytes.get(idx + 1) == Some(&b'?') {
                    if bytes.get(idx + 2) == Some(&b':') {
                        if stack.len() + 1 > MAX_PORTABLE_NESTING {
                            return Err(nesting_err());
                        }
                        stack.push((ci, dot_nl, group_nodes, group_max_depth));
                        group_nodes = 0;
                        group_max_depth = 0;
                        last_nodes = None;
                        last_depth = None;
                        out.push_str("(?:");
                        idx += 3;
                    } else if bytes.get(idx + 2) == Some(&b'P') && bytes.get(idx + 3) == Some(&b'<') {
                        if stack.len() + 1 > MAX_PORTABLE_NESTING {
                            return Err(nesting_err());
                        }
                        let next_idx = parse_portable_named_group(bytes, idx + 4, pattern)?;
                        stack.push((ci, dot_nl, group_nodes, group_max_depth));
                        group_nodes = 0;
                        group_max_depth = 0;
                        last_nodes = None;
                        last_depth = None;
                        out.push_str("(?:");
                        idx = next_idx;
                    } else if bytes.get(idx + 2) == Some(&b'<') {
                        if stack.len() + 1 > MAX_PORTABLE_NESTING {
                            return Err(nesting_err());
                        }
                        let next_idx = parse_portable_named_group(bytes, idx + 3, pattern)?;
                        stack.push((ci, dot_nl, group_nodes, group_max_depth));
                        group_nodes = 0;
                        group_max_depth = 0;
                        last_nodes = None;
                        last_depth = None;
                        out.push_str("(?:");
                        idx = next_idx;
                    } else {
                        match parse_portable_flags(bytes, idx + 2, ci, dot_nl, pattern)? {
                            PortableGroupHeader::Scoped(ci2, dot2, next_idx) => {
                                if stack.len() + 1 > MAX_PORTABLE_NESTING {
                                    return Err(nesting_err());
                                }
                                stack.push((ci, dot_nl, group_nodes, group_max_depth));
                                ci = ci2;
                                dot_nl = dot2;
                                group_nodes = 0;
                                group_max_depth = 0;
                                last_nodes = None;
                                last_depth = None;
                                out.push_str("(?:");
                                idx = next_idx;
                            }
                            PortableGroupHeader::Inline(ci2, dot2, next_idx) => {
                                ci = ci2;
                                dot_nl = dot2;
                                last_nodes = None;
                                last_depth = None;
                                idx = next_idx;
                            }
                        }
                    }
                } else {
                    if stack.len() + 1 > MAX_PORTABLE_NESTING {
                        return Err(nesting_err());
                    }
                    stack.push((ci, dot_nl, group_nodes, group_max_depth));
                    group_nodes = 0;
                    group_max_depth = 0;
                    last_nodes = None;
                    last_depth = None;
                    out.push_str("(?:");
                    idx += 1;
                }
            }
            b')' => {
                let (outer_ci, outer_dot, outer_nodes, outer_max_depth) = stack
                    .pop()
                    .ok_or_else(|| format!("unmatched `)` in token regex `{pattern}`"))?;
                let inner = group_nodes.max(1);
                let inner_depth = group_max_depth.max(1).saturating_add(1);
                if stack.len().saturating_add(inner_depth) > MAX_PORTABLE_NESTING {
                    return Err(nesting_err());
                }
                ci = outer_ci;
                dot_nl = outer_dot;
                group_nodes = outer_nodes.saturating_add(inner);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = outer_max_depth.max(inner_depth);
                last_nodes = Some(inner);
                last_depth = Some(inner_depth);
                out.push(')');
                idx += 1;
            }
            b'*' | b'+' | b'?' => {
                let (Some(unit), Some(d0)) = (last_nodes, last_depth) else {
                    return Err(format!(
                        "quantifier missing target atom in token regex `{pattern}`"
                    ));
                };
                let d1 = d0.saturating_add(1);
                if stack.len().saturating_add(d1) > MAX_PORTABLE_NESTING {
                    return Err(nesting_err());
                }
                out.push(char::from(b));
                let mut next_idx = idx + 1;
                if bytes.get(next_idx) == Some(&b'?') {
                    out.push('?');
                    next_idx += 1;
                }
                let q_nodes = unit.saturating_add(1);
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(d1);
                last_nodes = Some(q_nodes);
                last_depth = Some(d1);
                idx = next_idx;
            }
            b'{' => {
                let (Some(unit), Some(d0)) = (last_nodes, last_depth) else {
                    return Err(format!(
                        "brace quantifier missing target atom in token regex `{pattern}`"
                    ));
                };
                let d1 = d0.saturating_add(1);
                if stack.len().saturating_add(d1) > MAX_PORTABLE_NESTING {
                    return Err(nesting_err());
                }
                let (min_n, max_n, after_q) = parse_portable_brace_quant(bytes, idx + 1, pattern)?;
                let copies = match max_n {
                    None => usize::try_from(min_n + 1).unwrap_or(usize::MAX),
                    Some(m) => usize::try_from(m.max(min_n)).unwrap_or(usize::MAX),
                };
                if unit > MAX_PORTABLE_NODES
                    || (copies > 0 && unit.saturating_mul(copies) > MAX_PORTABLE_NODES)
                {
                    return Err(nodes_err());
                }
                match max_n {
                    None => {
                        let _ = write!(out, "{{{min_n},}}");
                    }
                    Some(m) if m == min_n => {
                        let _ = write!(out, "{{{min_n}}}");
                    }
                    Some(m) => {
                        let _ = write!(out, "{{{min_n},{m}}}");
                    }
                }
                let mut next_idx = after_q;
                if bytes.get(next_idx) == Some(&b'?') {
                    out.push('?');
                    next_idx += 1;
                }
                let expanded = unit.saturating_mul(copies.max(1));
                group_nodes = group_nodes.saturating_add(expanded);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(d1);
                last_nodes = Some(expanded);
                last_depth = Some(d1);
                idx = next_idx;
            }
            b'[' => {
                let (cls, after_c) = normalize_portable_class(pattern, bytes, idx + 1, ci)?;
                out.push_str(&cls);
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx = after_c;
            }
            b'\\' => {
                let &esc = bytes
                    .get(idx + 1)
                    .ok_or_else(|| format!("trailing `\\` in token regex `{pattern}`"))?;
                match esc {
                    b'A' => {
                        out.push_str(r"\A");
                        idx += 2;
                    }
                    b'z' => {
                        out.push_str(r"\z");
                        idx += 2;
                    }
                    b'b' => {
                        out.push_str(r"\b");
                        idx += 2;
                    }
                    b'B' => {
                        out.push_str(r"\B");
                        idx += 2;
                    }
                    b'd' => {
                        out.push_str("[0-9]");
                        idx += 2;
                    }
                    b'D' => {
                        out.push_str(r"[\x00-\x2f\x3a-\x7f]");
                        idx += 2;
                    }
                    b'w' => {
                        out.push_str("[0-9A-Za-z_]");
                        idx += 2;
                    }
                    b'W' => {
                        out.push_str(r"[\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]");
                        idx += 2;
                    }
                    b's' => {
                        out.push_str(r"\s");
                        idx += 2;
                    }
                    b'S' => {
                        out.push_str(r"\S");
                        idx += 2;
                    }
                    _ => {
                        let (eb, after_e) = parse_portable_escape_byte(bytes, idx + 1)
                            .ok_or_else(|| {
                                format!("unsupported escape `\\{}` in token regex `{pattern}`", char::from(esc))
                            })?;
                        emit_portable_byte(&mut out, eb, ci);
                        idx = after_e;
                    }
                }
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
            }
            b'.' => {
                if dot_nl {
                    out.push_str("(?s:.)");
                } else {
                    out.push('.');
                }
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx += 1;
            }
            b'^' => {
                out.push_str(r"\A");
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx += 1;
            }
            b'$' => {
                out.push_str(r"\z");
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx += 1;
            }
            _ if b < 128 => {
                emit_portable_byte(&mut out, b, ci);
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx += 1;
            }
            _ => {
                let ch = pattern[idx..]
                    .chars()
                    .next()
                    .ok_or_else(|| format!("invalid UTF-8 in token regex `{pattern}`"))?;
                out.push(ch);
                group_nodes = group_nodes.saturating_add(1);
                if group_nodes > MAX_PORTABLE_NODES {
                    return Err(nodes_err());
                }
                group_max_depth = group_max_depth.max(1);
                last_nodes = Some(1);
                last_depth = Some(1);
                idx += ch.len_utf8();
            }
        }
    }

    if !stack.is_empty() {
        return Err(format!("unclosed `(` in token regex `{pattern}`"));
    }
    Ok(out)
}

/// Validate `pattern` against the portable Kayo token-regex dialect without materializing a DFA.
///
/// # Errors
/// Returns an error message when `pattern` is empty or outside the portable token-regex dialect.
pub fn validate_portable_token_regex(pattern: &str) -> Result<(), String> {
    if pattern.is_empty() {
        return Err("empty token regex pattern".to_owned());
    }
    normalize_portable_token_regex(pattern).map(|_| ())
}

/// Validate `pattern` against the portable Kayo token-regex dialect and compile a lazy hybrid DFA.
///
/// Unlike [`compile_token_dfa`], this does not fail when the minimal explicit DFA exceeds
/// `MAX_DFA_STATES` (4096) — valid portable patterns such as `(?:a|b)*a(?:a|b){13}` execute in
/// linear time via `regex-automata`'s lazy hybrid DFA, keeping static-check and runtime parity
/// with the self-hosted Antimirov matcher (`semantics/kayo-regex` / `eval_base.kayo`).
///
/// # Errors
/// Returns an error message when `pattern` is empty or outside the portable token-regex dialect.
pub fn validate_token_regex_hybrid(pattern: &str) -> Result<(), String> {
    use regex_automata::hybrid::dfa::{self, DFA};

    if pattern.is_empty() {
        return Err("empty token regex pattern".to_owned());
    }
    let normalized = normalize_portable_token_regex(pattern)?;
    let anchored_pat = format!(r"\A(?:{normalized})\z");
    DFA::builder()
        .configure(dfa::Config::new().unicode_word_boundary(true))
        .build(&anchored_pat)
        .map(|_| ())
        .map_err(|e| format!("invalid token regex `{pattern}`: {e}"))
}

/// Maximum explicit DFA states permitted when materializing a flat [`TokenDfa`].
pub const MAX_TOKEN_DFA_STATES: usize = 4096;

enum CompiledTokenMatcher {
    Dfa(TokenDfa),
    Hybrid(Box<regex_automata::hybrid::dfa::DFA>),
}

impl CompiledTokenMatcher {
    fn compile(pattern: &str) -> Option<Self> {
        use regex_automata::hybrid::dfa::{self, DFA};

        if let Ok(dfa) = compile_token_dfa(pattern) {
            return Some(Self::Dfa(dfa));
        }
        let normalized = normalize_portable_token_regex(pattern).ok()?;
        let anchored = format!(r"\A(?:{normalized})\z");
        let exact = DFA::builder()
            .configure(dfa::Config::new().unicode_word_boundary(true))
            .build(&anchored)
            .ok()?;
        Some(Self::Hybrid(Box::new(exact)))
    }

    fn longest_prefix(&self, rest: &str) -> Option<usize> {
        use regex_automata::{Anchored, Input};

        match self {
            Self::Dfa(dfa) => dfa.longest_prefix(rest),
            Self::Hybrid(dfa) => {
                // Step byte-by-byte with `next_state` + `next_eoi_state` so token end is
                // evaluated as end-of-input (`$`, `\b`, `\B`) and non-ASCII `\b` quit bytes
                // preserve earlier accepting prefixes — matching `TokenDfa::longest_prefix`.
                let mut cache = dfa.create_cache();
                let mut sid = dfa
                    .start_state_forward(&mut cache, &Input::new("").anchored(Anchored::Yes))
                    .ok()?;
                let mut best: Option<usize> = None;
                for (i, &b) in rest.as_bytes().iter().enumerate() {
                    let Ok(next) = dfa.next_state(&mut cache, sid, b) else {
                        break;
                    };
                    if next.is_dead() || next.is_quit() {
                        break;
                    }
                    sid = next;
                    if let Ok(eoi) = dfa.next_eoi_state(&mut cache, sid)
                        && eoi.is_match()
                    {
                        best = Some(i + 1);
                    }
                }
                best
            }
        }
    }

    fn matches_exact(&self, tok: &str) -> bool {
        use regex_automata::{Anchored, Input};

        match self {
            Self::Dfa(dfa) => dfa.matches_exact(tok),
            Self::Hybrid(dfa) => {
                if tok.is_empty() {
                    return false;
                }
                let mut cache = dfa.create_cache();
                let Ok(mut sid) =
                    dfa.start_state_forward(&mut cache, &Input::new("").anchored(Anchored::Yes))
                else {
                    return false;
                };
                for &b in tok.as_bytes() {
                    let Ok(next) = dfa.next_state(&mut cache, sid, b) else {
                        return false;
                    };
                    if next.is_dead() || next.is_quit() {
                        return false;
                    }
                    sid = next;
                }
                dfa.next_eoi_state(&mut cache, sid)
                    .is_ok_and(|eoi| eoi.is_match())
            }
        }
    }
}

/// Compile a regex `pattern` into a deterministic, self-contained [`TokenDfa`].
///
/// # Errors
/// Returns an error message when `pattern` is not a valid portable token regex or exceeds the DFA
/// state cap.
pub fn compile_token_dfa(pattern: &str) -> Result<TokenDfa, String> {
    use regex_automata::hybrid::dfa::{self, DFA};
    use regex_automata::{Anchored, Input};

    const MAX_DFA_STATES: usize = MAX_TOKEN_DFA_STATES;
    // 4096 states * 256 byte classes * 4 bytes/entry <= 4.2 MiB; give 16 MiB headroom and forbid
    // silent cache clears so queued `LazyStateID`s can never be invalidated mid-BFS.
    const DFA_CACHE_CAPACITY: usize = 16 * 1024 * 1024;
    if pattern.is_empty() {
        return Err("empty token regex pattern".to_owned());
    }
    let normalized = normalize_portable_token_regex(pattern)?;
    let anchored_pat = format!(r"\A(?:{normalized})\z");
    let dfa = DFA::builder()
        .configure(
            dfa::Config::new()
                .unicode_word_boundary(true)
                .cache_capacity(DFA_CACHE_CAPACITY)
                .minimum_cache_clear_count(Some(0)),
        )
        .build(&anchored_pat)
        .map_err(|e| format!("invalid token regex `{pattern}`: {e}"))?;
    let mut cache = dfa.create_cache();
    let start_sid = dfa
        .start_state_forward(&mut cache, &Input::new("").anchored(Anchored::Yes))
        .map_err(|e| format!("failed to initialize token DFA for `{pattern}`: {e}"))?;

    let mut sid_to_idx: BTreeMap<regex_automata::hybrid::LazyStateID, u32> = BTreeMap::new();
    let mut queue: VecDeque<regex_automata::hybrid::LazyStateID> = VecDeque::new();
    let mut states: Vec<TokenDfaState> = Vec::new();

    sid_to_idx.insert(start_sid, 0);
    queue.push_back(start_sid);
    states.push(TokenDfaState {
        accept: false,
        transitions: Vec::new(),
    });

    while let Some(sid) = queue.pop_front() {
        let cur_idx = sid_to_idx[&sid] as usize;
        let eoi = dfa
            .next_eoi_state(&mut cache, sid)
            .map_err(|e| format!("DFA EOI failure for `{pattern}`: {e}"))?;
        if cache.clear_count() > 0 {
            return Err(format!(
                "token regex `{pattern}` exceeded DFA cache capacity ({DFA_CACHE_CAPACITY} bytes)"
            ));
        }
        let accept = eoi.is_match();

        let mut transitions: Vec<(u8, u8, u32)> = Vec::new();
        for b in 0u8..=255u8 {
            let next = dfa
                .next_state(&mut cache, sid, b)
                .map_err(|e| format!("DFA transition failure for `{pattern}`: {e}"))?;
            if cache.clear_count() > 0 {
                return Err(format!(
                    "token regex `{pattern}` exceeded DFA cache capacity ({DFA_CACHE_CAPACITY} bytes)"
                ));
            }
            if next.is_dead() || next.is_quit() {
                continue;
            }
            let next_idx = if let Some(&existing) = sid_to_idx.get(&next) {
                existing
            } else {
                if states.len() >= MAX_DFA_STATES {
                    return Err(format!(
                        "token regex `{pattern}` exceeds DFA state limit ({MAX_DFA_STATES})"
                    ));
                }
                let id = u32::try_from(states.len()).unwrap_or(u32::MAX);
                sid_to_idx.insert(next, id);
                states.push(TokenDfaState {
                    accept: false,
                    transitions: Vec::new(),
                });
                queue.push_back(next);
                id
            };
            if let Some(last) = transitions.last_mut()
                && last.2 == next_idx
                && last.1.checked_add(1) == Some(b)
            {
                last.1 = b;
            } else {
                transitions.push((b, b, next_idx));
            }
        }
        states[cur_idx] = TokenDfaState {
            accept,
            transitions,
        };
    }

    Ok(TokenDfa { start: 0, states })
}

/// Closed semantic decoder contract for lexical tokens across all backends (`CoreEval`, `CST`,
/// `Native`, `Lean`, `Symbolic`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenDecoder {
    /// Raw source string token.
    Str,
    /// Exact `"true"` / `"false"` boolean token.
    Bool,
    /// Signed/unsigned integer token with exact width range check.
    Int(IntWidth),
}

/// Maps a grammar token's declared [`TypeExpr`] to its closed [`TokenDecoder`].
#[must_use]
pub const fn token_decoder_for_type(ty: &TypeExpr) -> TokenDecoder {
    match ty {
        TypeExpr::Bool => TokenDecoder::Bool,
        TypeExpr::Int => TokenDecoder::Int(IntWidth::Int),
        TypeExpr::U8 => TokenDecoder::Int(IntWidth::U8),
        TypeExpr::U16 => TokenDecoder::Int(IntWidth::U16),
        TypeExpr::U32 => TokenDecoder::Int(IntWidth::U32),
        TypeExpr::U64 => TokenDecoder::Int(IntWidth::U64),
        TypeExpr::I64 => TokenDecoder::Int(IntWidth::I64),
        TypeExpr::U256 => TokenDecoder::Int(IntWidth::U256),
        _ => TokenDecoder::Str,
    }
}

/// Uniform typed token value decoder shared across `CoreEval` and CST construction.
#[must_use]
pub fn parse_token_val_for_type(ty: &TypeExpr, text: &str) -> Option<crate::lang::val::Val> {
    use crate::lang::val::Val;
    match token_decoder_for_type(ty) {
        TokenDecoder::Str => Some(Val::str(text)),
        TokenDecoder::Bool => match text {
            "true" => Some(Val::Bool(true)),
            "false" => Some(Val::Bool(false)),
            _ => None,
        },
        TokenDecoder::Int(_) => parse_int_token_for_type(ty, text),
    }
}

/// Uniform range-checked integer token parser shared across `CoreEval` and CST construction.
///
/// Exact 5-leg contract: optional single leading `'-'` or `'+'`, optional `"0x"`/`"0X"` hex
/// prefix, followed by non-empty unsigned digits (ignoring `'_'`). Double signs (`"--5"`,
/// `"-+5"`, `"0x-5"`) are rejected everywhere.
#[must_use]
pub fn parse_int_token_for_type(ty: &TypeExpr, text: &str) -> Option<crate::lang::val::Val> {
    use crate::lang::val::Val;
    use crate::lang::u256::KayoU256;

    let parsed = kayo_native_rt::KayoInt::parse_int_token(text)?;
    match ty {
        TypeExpr::Int => Some(Val::Z(parsed)),
        TypeExpr::U8 => u8::try_from(parsed)
            .ok()
            .map(|n| Val::Int(IntWidth::U8, i128::from(n))),
        TypeExpr::U16 => u16::try_from(parsed)
            .ok()
            .map(|n| Val::Int(IntWidth::U16, i128::from(n))),
        TypeExpr::U32 => u32::try_from(parsed)
            .ok()
            .map(|n| Val::Int(IntWidth::U32, i128::from(n))),
        TypeExpr::U64 => u64::try_from(parsed)
            .ok()
            .map(|n| Val::Int(IntWidth::U64, i128::from(n))),
        TypeExpr::I64 => i64::try_from(parsed)
            .ok()
            .map(|n| Val::Int(IntWidth::I64, i128::from(n))),
        TypeExpr::U256 => {
            if parsed.negative() {
                return None;
            }
            parsed.checked_words().map(|w| Val::U256(KayoU256(w)))
        }
        _ => None,
    }
}

/// Single-source-of-truth predicate for whether `grammar` declares a `#[skip]` block-comment DFA
/// matching `/* ... */` (used uniformly by `CoreEval`, `CST`, `Native`, and `Lean` for
/// unterminated `/*` rejection).
#[must_use]
pub fn grammar_has_slash_star_block_comment(grammar: &CoreGrammar) -> bool {
    grammar.tokens.iter().any(|t| {
        t.is_skip
            && grammar.token_dfas.get(&t.name).map_or_else(
                || token_matches_spec(t, "/* */") && !token_matches_spec(t, " "),
                |d| d.matches_exact("/* */") && !d.matches_exact(" "),
            )
    })
}

/// Span-free, deterministic `BLAKE3` content digest of a [`CoreGrammar`].
///
/// Used as the infallible key for compiled `LALR(1)` parse tables so two grammars sharing a
/// name never collide and `Span`-only shifts inside `guard` expressions never bust the cache.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GrammarDigest([u8; 32]);

impl GrammarDigest {
    /// Computes the canonical, span-free, alpha-invariant `BLAKE3` digest of `grammar`.
    #[must_use]
    pub fn of(grammar: &CoreGrammar) -> Self {
        Self(*crate::lang::core_hash::canon_core_grammar(grammar).as_bytes())
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

fn lr_table_cache_key(grammar: &CoreGrammar) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(GrammarDigest::of(grammar).as_bytes());
    // Include concrete rule capture variable names in the in-process `LrTable` cache key so
    // alpha-equivalent grammars with different capture names never alias `GrammarRhs` / `child_bindings`.
    for nt in &grammar.nonterms {
        h.update(b"\0nt:");
        h.update(nt.name.as_bytes());
        for rule in &nt.rules {
            h.update(b"\0r:");
            for item in &rule.items {
                match item {
                    GrammarItem::TokCap { var, .. }
                    | GrammarItem::NonTerm(var)
                    | GrammarItem::TypedNonTerm { var, .. }
                    | GrammarItem::ByteRead { var, .. } => {
                        h.update(var.as_bytes());
                        h.update(b",");
                    }
                    GrammarItem::TokVariant { vars, .. } => {
                        for v in vars {
                            h.update(v.as_bytes());
                            h.update(b",");
                        }
                    }
                    GrammarItem::Lit(_) => {}
                }
            }
        }
    }
    *h.finalize().as_bytes()
}

/// Formatter-policy digest (v2) of a user grammar: the v1 [`CoreGrammar::fmt_policy_blake3`]
/// digest plus the capture-name-aware [`LrTable`] cache key, so grammars that differ only in
/// capture names (and therefore in `GrammarRhs` bindings) never share `kayo fmt` clean-index
/// entries.
#[must_use]
pub fn grammar_fmt_policy_blake3(grammar: &CoreGrammar) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-grammar-fmt-policy:v2\0");
    h.update(grammar.fmt_policy_blake3().as_bytes());
    h.update(b"\0lr=");
    h.update(&lr_table_cache_key(grammar));
    h.finalize().to_hex().to_string()
}

/// Build or fetch a cached `LALR(1)` parse table for `grammar` keyed by its span-free
/// [`GrammarDigest`] plus concrete capture variable names.
///
/// Keying strictly by the grammar's structural content digest ensures mutated grammars always
/// rebuild their table while repeated parses against an unchanged grammar reuse the compiled
/// automaton in `O(1)` without ever falling back to grammar names.
#[must_use]
pub fn cached_lalr1_table(grammar: &CoreGrammar) -> Arc<LrTable> {
    static CACHE: OnceLock<Mutex<BTreeMap<[u8; 32], Arc<LrTable>>>> = OnceLock::new();
    if let Some(table) = &grammar.lr_table {
        return Arc::clone(table);
    }
    let key = lr_table_cache_key(grammar);
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Arc::clone(hit);
    }
    let built = Arc::new(build_lalr1_table(grammar));
    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 64 {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&built));
    }
    built
}

/// Symbol in a desugared CFG production.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum CfgSym {
    /// Terminal index into [`CfgGrammar::terms`] (`0` = EOF `$`).
    Term(usize),
    /// Nonterminal index into [`CfgGrammar::nonterms`] (`0` = augmented `$Start`, `1` = start NT).
    NonTerm(usize),
}

/// Terminal kind in a desugared CFG.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum CfgTerm {
    /// End-of-input sentinel `$`.
    Eof,
    /// Exact string literal keyword/operator/delimiter (e.g. `"fn"`, `"+"`, `"("`).
    Lit(String),
    /// Named lexical token class (e.g. `Num`, `Ident`, `StrLit`).
    Tok(String),
}

impl CfgTerm {
    /// Human-readable display form for diagnostics and ambiguity witnesses.
    #[must_use]
    pub fn display(&self) -> String {
        match self {
            Self::Eof => "$".to_owned(),
            Self::Lit(s) => format!("\"{s}\""),
            Self::Tok(t) => t.clone(),
        }
    }
}

/// Nonterminal metadata in a desugared CFG.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CfgNonTerm {
    /// Nonterminal name (user name or synthetic `__opt_*` / `__many0_*` / ...).
    pub name: String,
    /// Target AST type string (`""` for synthetic EBNF wrappers).
    pub ast_ty: String,
    /// Synthetic EBNF descriptor used so `check_ll1` handles left-recursive LR list sugar accurately.
    pub ebnf_kind: EbnfNtKind,
    /// `true` iff this synthetic `Sep0` helper wraps a trailing-optional separated list
    /// (`{X "sep"?}*` / `{X "sep"?}+`), so one trailing separator is grammatically legal (`FMT-30`).
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub trailing_sep: bool,
}

/// Marks whether a CFG nonterminal is user-defined or an EBNF desugaring helper.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum EbnfNtKind {
    /// Normal user-declared nonterminal (or `$Start`).
    User,
    /// Optional `X?`.
    Opt,
    /// Zero-or-more `X*` (left-recursive for LR, element sym stored).
    Many0(CfgSym),
    /// One-or-more `X+` (left-recursive for LR, element sym stored).
    Many1(CfgSym),
    /// Zero-or-more separated `X(sep)*` (delegates to `Sep1`).
    Sep0(usize),
    /// One-or-more separated `X(sep)+` (left-recursive for LR, `(elem, sep_term)` stored).
    Sep1(CfgSym, usize),
}

/// Semantic reduction action attached to each CFG production.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CfgAction {
    /// Augmented start production `$Start -> StartNt`.
    Accept,
    /// User-declared production `items => rhs`.
    UserRule {
        /// AST constructor or bracket pass-through variable.
        rhs: GrammarRhs,
        /// For `Ctor { args, .. }`: index into production RHS for each argument.
        /// For `BracketVar(_)`: single-element vec with the pass-through RHS slot.
        /// For `UnitCtor`: empty.
        arg_slots: Vec<usize>,
    },
    /// `Opt -> ε` (`Option::None`).
    OptNone,
    /// `Opt -> X` (`Option::Some(slot[0])`).
    OptSome,
    /// `List -> ε` (`[]`).
    ListEmpty,
    /// `List -> X` (`[slot[0]]`).
    ListSingle,
    /// `List -> List X` (push `slot[1]` onto list `slot[0]`).
    ListPush,
    /// `List -> List sep X` (push `slot[2]` onto list `slot[0]`).
    ListSepPush,
    /// `A -> B` pass-through (`slot[0]`).
    PassThrough,
}

/// Single CFG production in [`CfgGrammar`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CfgProd {
    /// LHS nonterminal index.
    pub lhs: usize,
    /// RHS symbol sequence.
    pub rhs: Vec<CfgSym>,
    /// Precedence level (`0` = unranked, `1` = tightest .. `N` = loosest).
    pub level: usize,
    /// Associativity for equal-level shift/reduce resolution.
    pub assoc: Assoc,
    /// Human-readable production label for conflict reports.
    pub label: String,
    /// Reduction action for runtime execution.
    pub action: CfgAction,
}

/// Complete desugared multi-nonterminal CFG.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CfgGrammar {
    /// Nonterminals (`0` = `$Start`, `1` = grammar start nonterminal).
    pub nonterms: Vec<CfgNonTerm>,
    /// Terminals (`0` = `$` EOF).
    pub terms: Vec<CfgTerm>,
    /// Lookup from literal text to terminal index.
    pub lit_to_term: BTreeMap<String, usize>,
    /// Lookup from token name to terminal index.
    pub tok_to_term: BTreeMap<String, usize>,
    /// Productions (`0` = `$Start -> StartNt`).
    pub prods: Vec<CfgProd>,
    /// Nullable flag per nonterminal.
    pub nullable: Vec<bool>,
    /// `FIRST(nt)` terminal indices per nonterminal.
    pub first: Vec<BTreeSet<usize>>,
    /// `FOLLOW(nt)` terminal indices per nonterminal.
    pub follow: Vec<BTreeSet<usize>>,
}

/// Action cell in an `LALR(1)` parse table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum LrAction {
    /// Shift token and push target state.
    Shift(usize),
    /// Reduce by production index.
    Reduce(usize),
    /// Accept input (`$Start` reduced at EOF).
    Accept,
    /// Explicit non-associative syntax error.
    NonAssocError,
}

/// Classification of a shift/reduce conflict resolved by `precedence { ... }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum ResolvedConflictKind {
    /// Tighter shift precedence level won over reduce production.
    ShiftWins,
    /// Tighter reduce precedence level won over shift lookahead.
    ReduceWins,
    /// Equal precedence level resolved to reduce via `left` associativity.
    LeftAssocReduce,
    /// Equal precedence level resolved to shift via `right` associativity.
    RightAssocShift,
    /// Equal precedence level resolved to syntax error via `non_assoc`.
    NonAssocReject,
}

impl ResolvedConflictKind {
    /// Stable short tag for coverage obligation identifiers.
    #[must_use]
    pub const fn tag(self) -> &'static str {
        match self {
            Self::ShiftWins => "shift",
            Self::ReduceWins => "reduce",
            Self::LeftAssocReduce => "left",
            Self::RightAssocShift => "right",
            Self::NonAssocReject => "non_assoc",
        }
    }

    /// Compact binary discriminant for `KLT2` static tables.
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::ShiftWins => 0,
            Self::ReduceWins => 1,
            Self::LeftAssocReduce => 2,
            Self::RightAssocShift => 3,
            Self::NonAssocReject => 4,
        }
    }

    /// Decodes a `KLT2` binary discriminant.
    #[must_use]
    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::ShiftWins),
            1 => Some(Self::ReduceWins),
            2 => Some(Self::LeftAssocReduce),
            3 => Some(Self::RightAssocShift),
            4 => Some(Self::NonAssocReject),
            _ => None,
        }
    }
}

/// One shift/reduce automaton cell resolved by explicit `precedence { ... }` rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ResolvedConflictCell {
    /// `LALR(1)` state index.
    pub state: usize,
    /// Lookahead terminal index.
    pub lookahead_term: usize,
    /// Competing reduction production index.
    pub reduce_prod: usize,
    /// Resolution outcome chosen by precedence/associativity.
    pub kind: ResolvedConflictKind,
}

/// Compiled `LALR(1)` automaton and parse table for a [`CfgGrammar`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LrTable {
    /// Desugared CFG.
    pub cfg: CfgGrammar,
    /// Number of `LALR(1)` states.
    pub state_count: usize,
    /// Action table: `actions[state][term_idx]`.
    pub actions: Vec<BTreeMap<usize, LrAction>>,
    /// Goto table: `gotos[state][nt_idx]`.
    pub gotos: Vec<BTreeMap<usize, usize>>,
    /// Unresolved shift/reduce and reduce/reduce conflicts.
    pub conflicts: Vec<String>,
    /// Shift/reduce conflict cells resolved by explicit `precedence { ... }` rules.
    pub resolved_conflicts: Vec<ResolvedConflictCell>,
    /// Per-state lexical determinism clashes (Van Wyk GPCE '07).
    pub lexical_clashes: Vec<String>,
    /// Whether the grammar satisfies `LL(1)`.
    pub is_ll1: bool,
    /// `true` when LR(0) state construction exceeded `MAX_STATES` (must fail closed).
    pub state_limit_exceeded: bool,
}

impl LrTable {
    /// Deterministic list of `(prod_idx, canonical_key)` for every user-declared grammar production.
    #[must_use]
    pub fn user_production_keys(&self, grammar_name: &str) -> Vec<(usize, String)> {
        self.cfg
            .prods
            .iter()
            .enumerate()
            .filter(|(_, p)| matches!(p.action, CfgAction::UserRule { .. }))
            .map(|(idx, p)| (idx, format!("grammar::{grammar_name}::{}", p.label)))
            .collect()
    }

    /// Canonical key for a terminal ID (`"lit:<text>"` or `"tok:<name>"`), `None` for `Eof`.
    #[must_use]
    pub fn term_class(&self, tid: usize) -> Option<String> {
        match self.cfg.terms.get(tid)? {
            CfgTerm::Eof => None,
            CfgTerm::Lit(s) => Some(format!("lit:{s}")),
            CfgTerm::Tok(n) => Some(format!("tok:{n}")),
        }
    }

    /// Exact `LALR(1)`-reachable adjacent terminal pairs `(prev, next)`:
    /// after shifting `prev` into state `s1`, every non-`Eof`, non-`NonAssocError` lookahead
    /// terminal `next` in `actions[s1]` can legally follow `prev` (covering `Term -> Term`,
    /// `Term -> FIRST(NT)`, `LAST(NT) -> Term`, and `LAST(NT1) -> FIRST(NT2)` while respecting
    /// `precedence` and `non_assoc`).
    #[must_use]
    pub fn lr_reachable_terminal_pairs(&self) -> Vec<(String, String)> {
        let mut pairs = BTreeSet::new();
        for row in &self.actions {
            for (&a_tid, &act) in row {
                let LrAction::Shift(s1) = act else {
                    continue;
                };
                let Some(a_cls) = self.term_class(a_tid) else {
                    continue;
                };
                if let Some(next_row) = self.actions.get(s1) {
                    for (&b_tid, &next_act) in next_row {
                        if matches!(next_act, LrAction::NonAssocError | LrAction::Accept) {
                            continue;
                        }
                        if let Some(b_cls) = self.term_class(b_tid) {
                            pairs.insert((a_cls.clone(), b_cls));
                        }
                    }
                }
            }
        }
        pairs.into_iter().collect()
    }

    /// Canonical coverage key for a resolved precedence/associativity conflict cell,
    /// grouped by `(reduce_prod_label, lookahead_class, kind)` so duplicate parser contexts
    /// for the same operator pair collapse to one obligation.
    #[must_use]
    pub fn resolved_conflict_key(
        &self,
        cell: ResolvedConflictCell,
        prod_label_override: Option<&str>,
    ) -> Option<String> {
        let la = self.term_class(cell.lookahead_term)?;
        let prod_label = prod_label_override
            .or_else(|| self.cfg.prods.get(cell.reduce_prod).map(|p| p.label.as_str()))
            .filter(|s| !s.is_empty())?;
        Some(format!(
            "lr_conflict::{prod_label}::{la}::{}",
            cell.kind.tag()
        ))
    }
}

/// Lower a [`CoreGrammar`] (single- or multi-nonterminal) into a [`CfgGrammar`].
#[must_use]
#[expect(clippy::too_many_lines, reason = "lowers single- and multi-nonterminal grammars + EBNF into CFG")]
pub fn lower_to_cfg(grammar: &CoreGrammar) -> CfgGrammar {
    let mut nonterms = vec![CfgNonTerm {
        name: "$Start".to_owned(),
        ast_ty: grammar.ast_ty.clone(),
        ebnf_kind: EbnfNtKind::User,
        trailing_sep: false,
    }];
    let mut nt_index: BTreeMap<String, usize> = BTreeMap::new();
    for nt in &grammar.nonterms {
        let idx = nonterms.len();
        nt_index.insert(nt.name.clone(), idx);
        nonterms.push(CfgNonTerm {
            name: nt.name.clone(),
            ast_ty: nt.ast_ty.clone(),
            ebnf_kind: EbnfNtKind::User,
            trailing_sep: false,
        });
    }

    let mut terms = vec![CfgTerm::Eof];
    let mut lit_to_term: BTreeMap<String, usize> = BTreeMap::new();
    let mut tok_to_term: BTreeMap<String, usize> = BTreeMap::new();

    let intern_lit = |lit: &str,
                      terms: &mut Vec<CfgTerm>,
                      lit_to_term: &mut BTreeMap<String, usize>|
     -> usize {
        if let Some(&idx) = lit_to_term.get(lit) {
            idx
        } else {
            let idx = terms.len();
            terms.push(CfgTerm::Lit(lit.to_owned()));
            lit_to_term.insert(lit.to_owned(), idx);
            idx
        }
    };
    let intern_tok = |tok: &str,
                      terms: &mut Vec<CfgTerm>,
                      tok_to_term: &mut BTreeMap<String, usize>|
     -> usize {
        if let Some(&idx) = tok_to_term.get(tok) {
            idx
        } else {
            let idx = terms.len();
            terms.push(CfgTerm::Tok(tok.to_owned()));
            tok_to_term.insert(tok.to_owned(), idx);
            idx
        }
    };

    let mut prods = vec![CfgProd {
        lhs: 0,
        rhs: vec![CfgSym::NonTerm(1)],
        level: 0,
        assoc: Assoc::Right,
        label: "$Start -> Start".to_owned(),
        action: CfgAction::Accept,
    }];

    // Cache synthetic EBNF helper nonterminals by key so identical `Param,*` share one nonterminal
    let mut synth_cache: BTreeMap<String, usize> = BTreeMap::new();
    let mut synth_prods: Vec<CfgProd> = Vec::new();

    for (nt_pos, nt) in grammar.nonterms.iter().enumerate() {
        let cur_nt = nt_pos + 1;
        for rule in &nt.rules {
            let mut rhs = Vec::with_capacity(rule.items.len());
            let mut var_slots: BTreeMap<&str, usize> = BTreeMap::new();
            for (slot, item) in rule.items.iter().enumerate() {
                match item {
                    GrammarItem::Lit(lit) => {
                        let tid = intern_lit(lit, &mut terms, &mut lit_to_term);
                        rhs.push(CfgSym::Term(tid));
                    }
                    GrammarItem::TokCap { tok_name, var } => {
                        let tid = intern_tok(tok_name, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::TokVariant {
                        enum_name,
                        variant,
                        vars,
                    } => {
                        let key = format!("{enum_name}::{variant}");
                        let tid = intern_tok(&key, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        if let Some(first_var) = vars.first() {
                            var_slots.insert(first_var.as_str(), slot);
                        }
                    }
                    GrammarItem::ByteRead { var, kind, .. } => {
                        let key = format!("Bytes::{kind:?}");
                        let tid = intern_tok(&key, &mut terms, &mut tok_to_term);
                        rhs.push(CfgSym::Term(tid));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::NonTerm(var) => {
                        rhs.push(CfgSym::NonTerm(cur_nt));
                        var_slots.insert(var.as_str(), slot);
                    }
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat,
                        ..
                    } => {
                        let base_sym = if let Some(&target_nt) = nt_index.get(nonterm) {
                            CfgSym::NonTerm(target_nt)
                        } else {
                            let tid = intern_tok(nonterm, &mut terms, &mut tok_to_term);
                            CfgSym::Term(tid)
                        };
                        let sym = lower_repeat(
                            nonterm,
                            base_sym,
                            repeat,
                            &mut nonterms,
                            &mut terms,
                            &mut lit_to_term,
                            &mut synth_cache,
                            &mut synth_prods,
                        );
                        rhs.push(sym);
                        var_slots.insert(var.as_str(), slot);
                    }
                }
            }

            let arg_slots = match &rule.rhs {
                GrammarRhs::Ctor { args, .. } => args
                    .iter()
                    .filter_map(|a| var_slots.get(a.as_str()).copied())
                    .collect(),
                GrammarRhs::BracketVar(v) => var_slots.get(v.as_str()).copied().into_iter().collect(),
                GrammarRhs::UnitCtor { .. } => Vec::new(),
            };

            prods.push(CfgProd {
                lhs: cur_nt,
                rhs,
                level: rule.level,
                assoc: rule.assoc,
                label: format_rule_label(&nt.name, rule),
                action: CfgAction::UserRule {
                    rhs: rule.rhs.clone(),
                    arg_slots,
                },
            });
        }
    }
    prods.extend(synth_prods);

    let (nullable, first) = compute_nullable_and_first(nonterms.len(), &prods);
    let follow = compute_follow(nonterms.len(), &prods, &nullable, &first);

    CfgGrammar {
        nonterms,
        terms,
        lit_to_term,
        tok_to_term,
        prods,
        nullable,
        first,
        follow,
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "EBNF lowering helper mutating CFG symbol tables"
)]
fn lower_repeat(
    base_name: &str,
    base_sym: CfgSym,
    repeat: &GrammarRepeat,
    nonterms: &mut Vec<CfgNonTerm>,
    terms: &mut Vec<CfgTerm>,
    lit_to_term: &mut BTreeMap<String, usize>,
    synth_cache: &mut BTreeMap<String, usize>,
    synth_prods: &mut Vec<CfgProd>,
) -> CfgSym {
    match repeat {
        GrammarRepeat::One => base_sym,
        GrammarRepeat::Opt => {
            let key = format!("__opt_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Opt,
                trailing_sep: false,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::OptNone,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {base_name}"),
                action: CfgAction::OptSome,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Many0 => {
            let key = format!("__many0_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Many0(base_sym),
                trailing_sep: false,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::ListEmpty,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(id), base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {key} {base_name}"),
                action: CfgAction::ListPush,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Many1 => {
            let key = format!("__many1_{base_name}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Many1(base_sym),
                trailing_sep: false,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {base_name}"),
                action: CfgAction::ListSingle,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(id), base_sym],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> {key} {base_name}"),
                action: CfgAction::ListPush,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Sep1(sep) => {
            let id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Sep0(sep) => {
            let sep1_id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            let key = format!("__sep0_{base_name}_{sep}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                ebnf_kind: EbnfNtKind::Sep0(sep1_id),
                trailing_sep: false,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::ListEmpty,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(sep1_id)],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> sep1"),
                action: CfgAction::PassThrough,
            });
            CfgSym::NonTerm(id)
        }
        GrammarRepeat::Sep1Trailing(sep) => {
            let sep1_id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            CfgSym::NonTerm(ensure_sep1_trailing(
                base_name,
                sep,
                sep1_id,
                nonterms,
                lit_to_term,
                synth_cache,
                synth_prods,
            ))
        }
        GrammarRepeat::Sep0Trailing(sep) => {
            let sep1_id = ensure_sep1(
                base_name,
                base_sym,
                sep,
                nonterms,
                terms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            let trailing_id = ensure_sep1_trailing(
                base_name,
                sep,
                sep1_id,
                nonterms,
                lit_to_term,
                synth_cache,
                synth_prods,
            );
            let key = format!("__sep0t_{base_name}_{sep}");
            if let Some(&id) = synth_cache.get(&key) {
                return CfgSym::NonTerm(id);
            }
            let id = nonterms.len();
            nonterms.push(CfgNonTerm {
                name: key.clone(),
                ast_ty: String::new(),
                // Same value shape as `Sep0`: a list delegating to the `Sep1` helper.
                ebnf_kind: EbnfNtKind::Sep0(sep1_id),
                trailing_sep: true,
            });
            synth_cache.insert(key.clone(), id);
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: Vec::new(),
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> ε"),
                action: CfgAction::ListEmpty,
            });
            synth_prods.push(CfgProd {
                lhs: id,
                rhs: vec![CfgSym::NonTerm(trailing_id)],
                level: 0,
                assoc: Assoc::Right,
                label: format!("{key} -> sep1t"),
                action: CfgAction::PassThrough,
            });
            CfgSym::NonTerm(id)
        }
    }
}

/// `__sep1t_X -> __sep1_X | __sep1_X SEP`. Both productions pass the child list through
/// unchanged (the trailing separator is dropped), so the accepted language is exactly
/// `X (SEP X)* SEP?`.
fn ensure_sep1_trailing(
    base_name: &str,
    sep: &str,
    sep1_id: usize,
    nonterms: &mut Vec<CfgNonTerm>,
    lit_to_term: &BTreeMap<String, usize>,
    synth_cache: &mut BTreeMap<String, usize>,
    synth_prods: &mut Vec<CfgProd>,
) -> usize {
    let key = format!("__sep1t_{base_name}_{sep}");
    if let Some(&id) = synth_cache.get(&key) {
        return id;
    }
    // `ensure_sep1` registered the separator terminal.
    let sep_tid = lit_to_term.get(sep).copied().unwrap_or_default();
    let id = nonterms.len();
    nonterms.push(CfgNonTerm {
        name: key.clone(),
        ast_ty: String::new(),
        ebnf_kind: EbnfNtKind::Sep0(sep1_id),
        trailing_sep: true,
    });
    synth_cache.insert(key.clone(), id);
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![CfgSym::NonTerm(sep1_id)],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> sep1"),
        action: CfgAction::PassThrough,
    });
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![CfgSym::NonTerm(sep1_id), CfgSym::Term(sep_tid)],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> sep1 \"{sep}\""),
        action: CfgAction::PassThrough,
    });
    id
}

#[expect(clippy::too_many_arguments, reason = "EBNF separated-list lowering helper")]
fn ensure_sep1(
    base_name: &str,
    base_sym: CfgSym,
    sep: &str,
    nonterms: &mut Vec<CfgNonTerm>,
    terms: &mut Vec<CfgTerm>,
    lit_to_term: &mut BTreeMap<String, usize>,
    synth_cache: &mut BTreeMap<String, usize>,
    synth_prods: &mut Vec<CfgProd>,
) -> usize {
    let key = format!("__sep1_{base_name}_{sep}");
    if let Some(&id) = synth_cache.get(&key) {
        return id;
    }
    let sep_tid = if let Some(&idx) = lit_to_term.get(sep) {
        idx
    } else {
        let idx = terms.len();
        terms.push(CfgTerm::Lit(sep.to_owned()));
        lit_to_term.insert(sep.to_owned(), idx);
        idx
    };
    let id = nonterms.len();
    nonterms.push(CfgNonTerm {
        name: key.clone(),
        ast_ty: String::new(),
        ebnf_kind: EbnfNtKind::Sep1(base_sym, sep_tid),
        trailing_sep: false,
    });
    synth_cache.insert(key.clone(), id);
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![base_sym],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> {base_name}"),
        action: CfgAction::ListSingle,
    });
    synth_prods.push(CfgProd {
        lhs: id,
        rhs: vec![CfgSym::NonTerm(id), CfgSym::Term(sep_tid), base_sym],
        level: 0,
        assoc: Assoc::Right,
        label: format!("{key} -> {key} \"{sep}\" {base_name}"),
        action: CfgAction::ListSepPush,
    });
    id
}

/// Format a human-readable, deterministic production label for coverage and diagnostics.
#[must_use]
pub fn format_rule_label(nt_name: &str, rule: &CoreGrammarRule) -> String {
    let lhs: Vec<String> = rule
        .items
        .iter()
        .map(|it| match it {
            GrammarItem::Lit(s) => format!("\"{s}\""),
            GrammarItem::TokCap { tok_name, .. } => tok_name.clone(),
            GrammarItem::TokVariant {
                enum_name, variant, ..
            } => format!("{enum_name}::{variant}"),
            GrammarItem::ByteRead { kind, .. } => format!("Bytes::{kind:?}"),
            GrammarItem::NonTerm(v) => v.clone(),
            GrammarItem::TypedNonTerm {
                nonterm, repeat, ..
            } => match repeat {
                GrammarRepeat::One => nonterm.clone(),
                GrammarRepeat::Opt => format!("{nonterm}?"),
                GrammarRepeat::Many0 => format!("{nonterm}*"),
                GrammarRepeat::Many1 => format!("{nonterm}+"),
                GrammarRepeat::Sep0(s) if s == "," => format!("{nonterm},*"),
                GrammarRepeat::Sep1(s) if s == "," => format!("{nonterm},+"),
                GrammarRepeat::Sep0(s) => format!("{nonterm}(\"{s}\")*"),
                GrammarRepeat::Sep1(s) => format!("{nonterm}(\"{s}\")+"),
                GrammarRepeat::Sep0Trailing(s) => format!("{{{nonterm} \"{s}\"?}}*"),
                GrammarRepeat::Sep1Trailing(s) => format!("{{{nonterm} \"{s}\"?}}+"),
            },
        })
        .collect();
    let rhs = match &rule.rhs {
        GrammarRhs::Ctor { variant, .. } | GrammarRhs::UnitCtor { variant, .. } => variant.clone(),
        GrammarRhs::BracketVar(v) => v.clone(),
    };
    format!("{nt_name}: {} => {rhs}", lhs.join(" "))
}

fn compute_nullable_and_first(
    nt_count: usize,
    prods: &[CfgProd],
) -> (Vec<bool>, Vec<BTreeSet<usize>>) {
    let mut nullable = vec![false; nt_count];
    let mut first: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nt_count];
    loop {
        let mut changed = false;
        for p in prods {
            let mut all_null = true;
            for &sym in &p.rhs {
                match sym {
                    CfgSym::Term(t) => {
                        if first[p.lhs].insert(t) {
                            changed = true;
                        }
                        all_null = false;
                        break;
                    }
                    CfgSym::NonTerm(nt) => {
                        let to_add: Vec<usize> = first[nt].iter().copied().collect();
                        for t in to_add {
                            if first[p.lhs].insert(t) {
                                changed = true;
                            }
                        }
                        if !nullable[nt] {
                            all_null = false;
                            break;
                        }
                    }
                }
            }
            if all_null && !nullable[p.lhs] {
                nullable[p.lhs] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (nullable, first)
}

fn compute_follow(
    nt_count: usize,
    prods: &[CfgProd],
    nullable: &[bool],
    first: &[BTreeSet<usize>],
) -> Vec<BTreeSet<usize>> {
    let mut follow: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nt_count];
    follow[0].insert(0); // EOF in FOLLOW($Start)
    if nt_count > 1 {
        follow[1].insert(0); // EOF in FOLLOW(Start)
    }
    loop {
        let mut changed = false;
        for p in prods {
            for (idx, &sym) in p.rhs.iter().enumerate() {
                let CfgSym::NonTerm(target) = sym else {
                    continue;
                };
                let mut suffix_null = true;
                for &next in &p.rhs[idx + 1..] {
                    match next {
                        CfgSym::Term(t) => {
                            if follow[target].insert(t) {
                                changed = true;
                            }
                            suffix_null = false;
                            break;
                        }
                        CfgSym::NonTerm(nt) => {
                            let to_add: Vec<usize> = first[nt].iter().copied().collect();
                            for t in to_add {
                                if follow[target].insert(t) {
                                    changed = true;
                                }
                            }
                            if !nullable[nt] {
                                suffix_null = false;
                                break;
                            }
                        }
                    }
                }
                if suffix_null {
                    let parent_follow: Vec<usize> = follow[p.lhs].iter().copied().collect();
                    for t in parent_follow {
                        if follow[target].insert(t) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    follow
}

fn first_of_seq(
    seq: &[CfgSym],
    nullable: &[bool],
    first: &[BTreeSet<usize>],
) -> (bool, BTreeSet<usize>) {
    let mut out = BTreeSet::new();
    let mut all_null = true;
    for &sym in seq {
        match sym {
            CfgSym::Term(t) => {
                out.insert(t);
                all_null = false;
                break;
            }
            CfgSym::NonTerm(nt) => {
                out.extend(first[nt].iter().copied());
                if !nullable[nt] {
                    all_null = false;
                    break;
                }
            }
        }
    }
    (all_null, out)
}

fn first_of_sym(sym: CfgSym, first: &[BTreeSet<usize>]) -> BTreeSet<usize> {
    match sym {
        CfgSym::Term(t) => BTreeSet::from([t]),
        CfgSym::NonTerm(nt) => first[nt].clone(),
    }
}

/// Exact `N`-nonterminal `LL(1)` check (handling synthetic left-recursive EBNF list helpers
/// via their equivalent right-recursive LL(1) condition).
#[must_use]
pub fn check_cfg_ll1(cfg: &CfgGrammar) -> bool {
    let mut by_lhs: Vec<Vec<usize>> = vec![Vec::new(); cfg.nonterms.len()];
    for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
        by_lhs[p.lhs].push(pidx);
    }

    for (nt_idx, nt) in cfg.nonterms.iter().enumerate().skip(1) {
        match nt.ebnf_kind {
            EbnfNtKind::Many0(elem) | EbnfNtKind::Many1(elem) => {
                if matches!(elem, CfgSym::NonTerm(e) if cfg.nullable[e]) {
                    return false;
                }
                let elem_first = first_of_sym(elem, &cfg.first);
                if elem_first.intersection(&cfg.follow[nt_idx]).next().is_some() {
                    return false;
                }
            }
            EbnfNtKind::Sep1(_, sep_tid) => {
                // When `__sep1` is shared with a `__sep1t` trailing-sep wrapper
                // (`__sep1t -> __sep1 | __sep1 sep`), `sep_tid` enters `FOLLOW(__sep1)` purely
                // through `__sep1t`. Check whether any non-`trailing_sep` occurrence of `__sep1`
                // can be followed by `sep_tid` (`__sep1t` itself is checked in the arm below).
                let has_non_trailing_sep_follow = cfg.prods.iter().skip(1).any(|p| {
                    if p.lhs == nt_idx
                        || cfg
                            .nonterms
                            .get(p.lhs)
                            .is_some_and(|parent| parent.trailing_sep)
                    {
                        return false;
                    }
                    p.rhs.iter().enumerate().any(|(k, sym)| {
                        if *sym != CfgSym::NonTerm(nt_idx) {
                            return false;
                        }
                        let (suff_null, suff_first) =
                            first_of_seq(&p.rhs[k + 1..], &cfg.nullable, &cfg.first);
                        suff_first.contains(&sep_tid)
                            || (suff_null && cfg.follow[p.lhs].contains(&sep_tid))
                    })
                });
                if has_non_trailing_sep_follow {
                    return false;
                }
            }
            EbnfNtKind::Sep0(sep1_id) if nt.trailing_sep => {
                // `__sep1t -> __sep1 | __sep1 sep` is LL(1)-equivalent (right-recursive
                // `Elem (sep (Elem ... | ε))?`) iff `Elem` is non-nullable (otherwise `sep`
                // followed by `ε` vs `Elem =>* ε` is ambiguous), `FIRST(Elem) ∩ FOLLOW(nt) == ∅`,
                // and `sep_tid ∉ FOLLOW(nt)`.
                if let Some(EbnfNtKind::Sep1(elem, sep_tid)) =
                    cfg.nonterms.get(sep1_id).map(|s| s.ebnf_kind)
                {
                    if matches!(elem, CfgSym::NonTerm(e) if cfg.nullable[e]) {
                        return false;
                    }
                    let elem_first = first_of_sym(elem, &cfg.first);
                    if cfg.follow[nt_idx].contains(&sep_tid)
                        || elem_first.intersection(&cfg.follow[nt_idx]).next().is_some()
                    {
                        return false;
                    }
                }
            }
            EbnfNtKind::User | EbnfNtKind::Opt | EbnfNtKind::Sep0(_) => {
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                for &pidx in &by_lhs[nt_idx] {
                    let p = &cfg.prods[pidx];
                    if matches!(p.rhs.first(), Some(&CfgSym::NonTerm(lhs)) if lhs == nt_idx) {
                        return false;
                    }
                    let (p_null, mut predict) =
                        first_of_seq(&p.rhs, &cfg.nullable, &cfg.first);
                    if p_null {
                        predict.extend(cfg.follow[nt_idx].iter().copied());
                    }
                    for t in predict {
                        if !seen.insert(t) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lr0Item {
    prod_idx: usize,
    dot: usize,
}

fn lr0_closure_vec(
    kernel: &[Lr0Item],
    prods_by_lhs: &[Vec<usize>],
    prods: &[CfgProd],
    expanded_nt: &mut [bool],
) -> Vec<Lr0Item> {
    expanded_nt.fill(false);
    let mut items = Vec::with_capacity(kernel.len() + 16);
    items.extend_from_slice(kernel);
    let mut idx = 0;
    while idx < items.len() {
        let it = items[idx];
        idx += 1;
        if let Some(&CfgSym::NonTerm(nt)) = prods[it.prod_idx].rhs.get(it.dot)
            && !expanded_nt[nt]
        {
            expanded_nt[nt] = true;
            for &q in &prods_by_lhs[nt] {
                items.push(Lr0Item {
                    prod_idx: q,
                    dot: 0,
                });
            }
        }
    }
    items.sort_unstable();
    items.dedup();
    items
}

#[inline]
fn bitset_or(dst: &mut [u64], src: &[u64]) -> bool {
    let mut changed = false;
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        let next = *d | s;
        if next != *d {
            *d = next;
            changed = true;
        }
    }
    changed
}

/// Canonical `LR(0)` automaton shared by [`build_lalr1_table`] and [`build_slr1_table`].
struct Lr0Automaton {
    prods_by_lhs: Vec<Vec<usize>>,
    /// Closed item sets, each sorted & deduplicated (binary-searchable).
    states: Vec<Vec<Lr0Item>>,
    transitions: Vec<BTreeMap<CfgSym, usize>>,
    state_limit_exceeded: bool,
}

fn build_lr0_automaton(cfg: &CfgGrammar) -> Lr0Automaton {
    const MAX_STATES: usize = 2048;

    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); cfg.nonterms.len()];
    for (pidx, p) in cfg.prods.iter().enumerate() {
        prods_by_lhs[p.lhs].push(pidx);
    }

    let mut expanded_nt = vec![false; cfg.nonterms.len()];
    let k0 = vec![Lr0Item {
        prod_idx: 0,
        dot: 0,
    }];
    let s0 = lr0_closure_vec(&k0, &prods_by_lhs, &cfg.prods, &mut expanded_nt);
    let mut states: Vec<Vec<Lr0Item>> = vec![s0];
    let mut state_map: HashMap<Vec<Lr0Item>, usize> = HashMap::new();
    state_map.insert(k0, 0);
    let mut transitions: Vec<BTreeMap<CfgSym, usize>> = vec![BTreeMap::new()];
    let mut queue = VecDeque::from([0usize]);

    let mut state_limit_exceeded = false;
    while let Some(sid) = queue.pop_front() {
        let mut by_sym: BTreeMap<CfgSym, Vec<Lr0Item>> = BTreeMap::new();
        for &it in &states[sid] {
            if let Some(&sym) = cfg.prods[it.prod_idx].rhs.get(it.dot) {
                by_sym.entry(sym).or_default().push(Lr0Item {
                    prod_idx: it.prod_idx,
                    dot: it.dot + 1,
                });
            }
        }
        let mut trans = BTreeMap::new();
        for (sym, mut kernel) in by_sym {
            kernel.sort_unstable();
            kernel.dedup();
            let target = if let Some(&existing) = state_map.get(&kernel) {
                existing
            } else if states.len() < MAX_STATES {
                let next_id = states.len();
                let closed = lr0_closure_vec(&kernel, &prods_by_lhs, &cfg.prods, &mut expanded_nt);
                state_map.insert(kernel, next_id);
                states.push(closed);
                transitions.push(BTreeMap::new());
                queue.push_back(next_id);
                next_id
            } else {
                state_limit_exceeded = true;
                break;
            };
            trans.insert(sym, target);
        }
        transitions[sid] = trans;
        if state_limit_exceeded {
            break;
        }
    }

    Lr0Automaton {
        prods_by_lhs,
        states,
        transitions,
        state_limit_exceeded,
    }
}

/// `SLR(1)` class verdict for a grammar (see [`build_slr1_table`]).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Slr1Verdict {
    /// Number of `LR(0)` states (identical to the `LALR(1)` table's state count).
    pub state_count: usize,
    /// Unresolved conflicts, worded exactly like [`LrTable::conflicts`].
    pub conflicts: Vec<String>,
    /// `LR(0)` construction hit the state cap; the verdict is then not a proof.
    pub state_limit_exceeded: bool,
}

impl Slr1Verdict {
    /// `true` iff the grammar is conflict-free under `SLR(1)` (with the same precedence /
    /// associativity resolution the `LALR(1)` builder applies).
    #[must_use]
    pub fn is_slr1(&self) -> bool {
        self.conflicts.is_empty() && !self.state_limit_exceeded
    }
}

/// `SLR(1)` oracle for the self-hosted checker in `eval_base.kayo`: the same `LR(0)` automaton
/// as [`build_lalr1_table`], but reductions are placed on every terminal in `FOLLOW(lhs)` instead
/// of the exact `LALR(1)` lookaheads. Shift/reduce cells are resolved by the identical
/// precedence/associativity rule, so `SLR(1)`-ok implies `LALR(1)`-ok. Used by grammar-class
/// reporting and the `LALR`/`SLR` parity gate only; parsing always uses the `LALR(1)` table.
#[must_use]
pub fn build_slr1_table(grammar: &CoreGrammar) -> Slr1Verdict {
    let cfg = lower_to_cfg(grammar);
    let lr0 = build_lr0_automaton(&cfg);
    let mut conflicts = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |msg: String| {
        if seen.insert(msg.clone()) {
            conflicts.push(msg);
        }
    };

    for (sid, items) in lr0.states.iter().enumerate() {
        let mut reduces: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for it in items {
            let p = &cfg.prods[it.prod_idx];
            if it.dot == p.rhs.len() {
                for &la in &cfg.follow[p.lhs] {
                    reduces.entry(la).or_default().push(it.prod_idx);
                }
            }
        }
        for (la, mut r_prods) in reduces {
            r_prods.sort_unstable();
            r_prods.dedup();
            if r_prods.contains(&0) && la == 0 {
                if let Some(msg) = accept_reduce_conflict(&cfg, &r_prods) {
                    push(msg);
                }
                continue;
            }
            if r_prods.len() > 1 {
                let names: Vec<&str> = r_prods
                    .iter()
                    .map(|&i| cfg.prods[i].label.as_str())
                    .collect();
                push(format!(
                    "reduce/reduce on {}: {}",
                    cfg.terms[la].display(),
                    names.join(" vs ")
                ));
            }
            if !lr0.transitions[sid].contains_key(&CfgSym::Term(la)) {
                continue;
            }
            let shift_prec = compute_state_shift_precedence(items, la, &cfg.prods);
            for &rp in &r_prods {
                let p = &cfg.prods[rp];
                let resolved = p.level > 0
                    && shift_prec.is_some_and(|s| {
                        s.scope == p.lhs && (p.level != s.level || p.assoc == s.assoc)
                    });
                if !resolved {
                    push(shift_reduce_conflict_message(&cfg, la, p, shift_prec));
                }
            }
        }
    }
    for msg in grammar_sealing_conflicts(&cfg) {
        push(msg);
    }

    Slr1Verdict {
        state_count: lr0.states.len(),
        conflicts,
        state_limit_exceeded: lr0.state_limit_exceeded,
    }
}

/// Build the complete `LALR(1)` automaton, action/goto table, conflict list, and `LL(1)` check
/// for `grammar`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "complete LALR(1) LR(0)-core construction, lookahead propagation, and precedence-aware action table"
)]
pub fn build_lalr1_table(grammar: &CoreGrammar) -> LrTable {
    let cfg = lower_to_cfg(grammar);
    let is_ll1 = check_cfg_ll1(&cfg);

    // 1. Build LR(0) state collection & transitions (keyed by sorted kernel items)
    let Lr0Automaton {
        prods_by_lhs,
        states,
        transitions,
        state_limit_exceeded,
    } = build_lr0_automaton(&cfg);

    let num_terms = cfg.terms.len();
    let words = num_terms.div_ceil(64).max(1);

    // Precompute flat item indices & FIRST(beta) bitset for every (prod_idx, dot)
    let mut item_base: Vec<usize> = Vec::with_capacity(cfg.prods.len());
    let mut total_items = 0usize;
    for p in &cfg.prods {
        item_base.push(total_items);
        total_items += p.rhs.len() + 1;
    }
    let mut suffix_nullable: Vec<bool> = vec![false; total_items];
    let mut suffix_first_bits: Vec<u64> = vec![0u64; total_items * words];
    for (pidx, p) in cfg.prods.iter().enumerate() {
        let base = item_base[pidx];
        for dot in 0..p.rhs.len() {
            if matches!(p.rhs[dot], CfgSym::NonTerm(_)) {
                let (suf_null, suf_first) =
                    first_of_seq(&p.rhs[dot + 1..], &cfg.nullable, &cfg.first);
                let gidx = base + dot;
                suffix_nullable[gidx] = suf_null;
                let dst = &mut suffix_first_bits[gidx * words..(gidx + 1) * words];
                for t in suf_first {
                    dst[t / 64] |= 1u64 << (t % 64);
                }
            }
        }
    }

    let mut lookaheads: Vec<Vec<u64>> = states
        .iter()
        .map(|st| vec![0u64; st.len() * words])
        .collect();
    if let Ok(idx0) = states[0].binary_search(&Lr0Item {
        prod_idx: 0,
        dot: 0,
    }) {
        lookaheads[0][idx0 * words] |= 1u64; // `$` EOF (term 0)
    }

    let mut in_worklist = vec![false; states.len()];
    let mut worklist = VecDeque::with_capacity(states.len());
    in_worklist[0] = true;
    worklist.push_back(0usize);

    let mut local_in_queue: Vec<bool> = Vec::new();
    let mut local_queue: VecDeque<usize> = VecDeque::new();
    let mut scratch = vec![0u64; words];

    while let Some(sid) = worklist.pop_front() {
        in_worklist[sid] = false;
        let n_items = states[sid].len();
        local_in_queue.clear();
        local_in_queue.resize(n_items, false);
        local_queue.clear();
        for i in 0..n_items {
            let slice = &lookaheads[sid][i * words..(i + 1) * words];
            if slice.iter().any(|&w| w != 0) {
                local_in_queue[i] = true;
                local_queue.push_back(i);
            }
        }

        // In-state closure propagation
        while let Some(li) = local_queue.pop_front() {
            local_in_queue[li] = false;
            let it = states[sid][li];
            let p = &cfg.prods[it.prod_idx];
            if let Some(&CfgSym::NonTerm(nt)) = p.rhs.get(it.dot) {
                let gidx = item_base[it.prod_idx] + it.dot;
                let suf_slice = &suffix_first_bits[gidx * words..(gidx + 1) * words];
                scratch.copy_from_slice(suf_slice);
                if suffix_nullable[gidx] {
                    let cur = &lookaheads[sid][li * words..(li + 1) * words];
                    for (d, &s) in scratch.iter_mut().zip(cur.iter()) {
                        *d |= s;
                    }
                }
                if scratch.iter().all(|&w| w == 0) {
                    continue;
                }
                for &q in &prods_by_lhs[nt] {
                    let target = Lr0Item {
                        prod_idx: q,
                        dot: 0,
                    };
                    if let Ok(tli) = states[sid].binary_search(&target) {
                        let dst = &mut lookaheads[sid][tli * words..(tli + 1) * words];
                        if bitset_or(dst, &scratch) && !local_in_queue[tli] {
                            local_in_queue[tli] = true;
                            local_queue.push_back(tli);
                        }
                    }
                }
            }
        }

        // Cross-state goto/shift propagation
        for li in 0..n_items {
            let it = states[sid][li];
            let Some(&sym) = cfg.prods[it.prod_idx].rhs.get(it.dot) else {
                continue;
            };
            let Some(&next_sid) = transitions[sid].get(&sym) else {
                continue;
            };
            let src = &lookaheads[sid][li * words..(li + 1) * words];
            if src.iter().all(|&w| w == 0) {
                continue;
            }
            scratch.copy_from_slice(src);
            let next_it = Lr0Item {
                prod_idx: it.prod_idx,
                dot: it.dot + 1,
            };
            if let Ok(nli) = states[next_sid].binary_search(&next_it) {
                let dst = &mut lookaheads[next_sid][nli * words..(nli + 1) * words];
                if bitset_or(dst, &scratch) && !in_worklist[next_sid] {
                    in_worklist[next_sid] = true;
                    worklist.push_back(next_sid);
                }
            }
        }
    }

    // 3. Build action & goto tables with item-level precedence/associativity conflict resolution
    let mut actions: Vec<BTreeMap<usize, LrAction>> = vec![BTreeMap::new(); states.len()];
    let mut gotos: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); states.len()];
    let mut conflicts = Vec::new();
    let mut seen_conflicts = BTreeSet::new();
    let mut resolved_conflicts = Vec::new();

    // Dense rank per nonterminal's declared precedence levels so adjacent-tier checks work even
    // if a grammar uses non-contiguous level integers.
    let mut nt_level_ranks: BTreeMap<usize, BTreeMap<usize, usize>> = BTreeMap::new();
    {
        let mut by_nt: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for p in &cfg.prods {
            if p.level > 0 {
                by_nt.entry(p.lhs).or_default().insert(p.level);
            }
        }
        for (nt, lvls) in by_nt {
            let ranks = lvls
                .into_iter()
                .enumerate()
                .map(|(rank, lvl)| (lvl, rank))
                .collect();
            nt_level_ranks.insert(nt, ranks);
        }
    }

    for sid in 0..states.len() {
        // Fill shifts and gotos
        for (&sym, &target) in &transitions[sid] {
            match sym {
                CfgSym::Term(tid) => {
                    actions[sid].insert(tid, LrAction::Shift(target));
                }
                CfgSym::NonTerm(nt) => {
                    gotos[sid].insert(nt, target);
                }
            }
        }

        // Collect reductions per lookahead terminal
        let mut reduces: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (li, &it) in states[sid].iter().enumerate() {
            if it.dot == cfg.prods[it.prod_idx].rhs.len() {
                let bits = &lookaheads[sid][li * words..(li + 1) * words];
                for (wi, &word_val) in bits.iter().enumerate() {
                    let mut w = word_val;
                    while w != 0 {
                        let tz = w.trailing_zeros() as usize;
                        let la = wi * 64 + tz;
                        reduces.entry(la).or_default().push(it.prod_idx);
                        w &= w - 1;
                    }
                }
            }
        }

        for (la, mut r_prods) in reduces {
            r_prods.sort_unstable();
            r_prods.dedup();
            if r_prods.contains(&0) && la == 0 {
                if let Some(msg) = accept_reduce_conflict(&cfg, &r_prods)
                    && seen_conflicts.insert(msg.clone())
                {
                    conflicts.push(msg);
                }
                actions[sid].insert(0, LrAction::Accept);
                continue;
            }
            if r_prods.len() > 1 {
                let names: Vec<&str> = r_prods
                    .iter()
                    .map(|&i| cfg.prods[i].label.as_str())
                    .collect();
                let msg = format!(
                    "reduce/reduce on {}: {}",
                    cfg.terms[la].display(),
                    names.join(" vs ")
                );
                if seen_conflicts.insert(msg.clone()) {
                    conflicts.push(msg);
                }
            }

            if let Some(&LrAction::Shift(shift_target)) = actions[sid].get(&la) {
                let shift_prec = compute_state_shift_precedence(&states[sid], la, &cfg.prods);
                for &rp in &r_prods {
                    let r_lvl = cfg.prods[rp].level;
                    let r_assoc = cfg.prods[rp].assoc;
                    if r_lvl > 0
                        && let Some(ShiftPrec {
                            scope: s_scope,
                            level: s_lvl,
                            assoc: s_assoc,
                        }) = shift_prec
                        && s_scope == cfg.prods[rp].lhs
                        && (r_lvl != s_lvl || r_assoc == s_assoc)
                    {
                        let load_bearing = nt_level_ranks
                            .get(&s_scope)
                            .and_then(|ranks| Some(ranks.get(&r_lvl)?.abs_diff(*ranks.get(&s_lvl)?)))
                            .is_some_and(|gap| gap <= 1);
                        match r_lvl.cmp(&s_lvl) {
                            std::cmp::Ordering::Less => {
                                // Tighter reduce level wins
                                actions[sid].insert(la, LrAction::Reduce(rp));
                                if load_bearing {
                                    resolved_conflicts.push(ResolvedConflictCell {
                                        state: sid,
                                        lookahead_term: la,
                                        reduce_prod: rp,
                                        kind: ResolvedConflictKind::ReduceWins,
                                    });
                                }
                            }
                            std::cmp::Ordering::Greater => {
                                // Tighter shift level wins
                                actions[sid].insert(la, LrAction::Shift(shift_target));
                                if load_bearing {
                                    resolved_conflicts.push(ResolvedConflictCell {
                                        state: sid,
                                        lookahead_term: la,
                                        reduce_prod: rp,
                                        kind: ResolvedConflictKind::ShiftWins,
                                    });
                                }
                            }
                            std::cmp::Ordering::Equal => {
                                // Equal precedence level: resolve by associativity
                                match r_assoc {
                                    Assoc::Left => {
                                        actions[sid].insert(la, LrAction::Reduce(rp));
                                        resolved_conflicts.push(ResolvedConflictCell {
                                            state: sid,
                                            lookahead_term: la,
                                            reduce_prod: rp,
                                            kind: ResolvedConflictKind::LeftAssocReduce,
                                        });
                                    }
                                    Assoc::Right => {
                                        actions[sid].insert(la, LrAction::Shift(shift_target));
                                        resolved_conflicts.push(ResolvedConflictCell {
                                            state: sid,
                                            lookahead_term: la,
                                            reduce_prod: rp,
                                            kind: ResolvedConflictKind::RightAssocShift,
                                        });
                                    }
                                    Assoc::NonAssoc => {
                                        actions[sid].insert(la, LrAction::NonAssocError);
                                        resolved_conflicts.push(ResolvedConflictCell {
                                            state: sid,
                                            lookahead_term: la,
                                            reduce_prod: rp,
                                            kind: ResolvedConflictKind::NonAssocReject,
                                        });
                                    }
                                }
                            }
                        }
                    } else {
                        let msg =
                            shift_reduce_conflict_message(&cfg, la, &cfg.prods[rp], shift_prec);
                        if seen_conflicts.insert(msg.clone()) {
                            conflicts.push(msg);
                        }
                    }
                }
            } else if let Some(&first_rp) = r_prods.first() {
                actions[sid].insert(la, LrAction::Reduce(first_rp));
            }
        }
    }
    for msg in grammar_sealing_conflicts(&cfg) {
        if seen_conflicts.insert(msg.clone()) {
            conflicts.push(msg);
        }
    }

    resolved_conflicts.sort_unstable();
    resolved_conflicts.dedup();
    let lexical_clashes = check_state_lexical_determinism(grammar, &cfg, &actions);

    LrTable {
        cfg,
        state_count: states.len(),
        actions,
        gotos,
        conflicts,
        resolved_conflicts,
        lexical_clashes,
        is_ll1,
        state_limit_exceeded,
    }
}

/// Van Wyk & Schwerdfeger (GPCE '07) static per-state lexical determinism check:
/// verifies that no LR state activates two distinct token classes with identical patterns.
fn check_state_lexical_determinism(
    grammar: &CoreGrammar,
    cfg: &CfgGrammar,
    actions: &[BTreeMap<usize, LrAction>],
) -> Vec<String> {
    let spec_by_name: BTreeMap<&str, &CoreTokenSpec> = grammar
        .tokens
        .iter()
        .filter(|t| !t.is_skip)
        .map(|t| (t.name.as_str(), t))
        .collect();
    let mut clashes = Vec::new();
    let mut seen = BTreeSet::new();
    for (sid, row) in actions.iter().enumerate() {
        let mut active_pats: BTreeMap<&str, &str> = BTreeMap::new();
        for &tid in row.keys() {
            if let CfgTerm::Tok(tname) = &cfg.terms[tid]
                && let Some(spec) = spec_by_name.get(tname.as_str())
                && let Some(&prev) = active_pats.get(spec.pattern.as_str())
                && prev != tname.as_str()
            {
                let msg = format!(
                    "lexical clash in LR state {sid}: tokens `{prev}` and `{tname}` share identical pattern `{}`",
                    spec.pattern
                );
                if seen.insert((prev.to_owned(), tname.clone())) {
                    clashes.push(msg);
                }
            } else if let CfgTerm::Tok(tname) = &cfg.terms[tid]
                && let Some(spec) = spec_by_name.get(tname.as_str())
            {
                active_pats.insert(spec.pattern.as_str(), tname.as_str());
            }
        }
    }
    clashes
}

/// Precedence of a shift: levels come from one nonterminal's `precedence { ... }` block, so they
/// are only comparable with a reduce production of the same `scope` (its LHS nonterminal).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ShiftPrec {
    scope: usize,
    level: usize,
    assoc: Assoc,
}

/// Returns the precedence every item shifting `term_idx` in `state` agrees on, or `None` when
/// any such item is unranked or two items disagree on `(scope, level, assoc)`.
fn compute_state_shift_precedence(
    state: &[Lr0Item],
    term_idx: usize,
    prods: &[CfgProd],
) -> Option<ShiftPrec> {
    let mut prec: Option<ShiftPrec> = None;
    for &it in state {
        let p = &prods[it.prod_idx];
        if p.rhs.get(it.dot) == Some(&CfgSym::Term(term_idx)) {
            if p.level == 0 {
                return None;
            }
            let this = ShiftPrec {
                scope: p.lhs,
                level: p.level,
                assoc: p.assoc,
            };
            match prec {
                None => prec = Some(this),
                Some(existing) if existing == this => {}
                Some(_) => return None,
            }
        }
    }
    prec
}

fn shift_reduce_conflict_message(
    cfg: &CfgGrammar,
    la: usize,
    reduce: &CfgProd,
    shift_prec: Option<ShiftPrec>,
) -> String {
    match shift_prec {
        Some(s) if reduce.level > 0 && s.scope != reduce.lhs => format!(
            "shift/reduce on {} against rule `{}` (precedence across nonterminals `{}`/`{}`)",
            cfg.terms[la].display(),
            reduce.label,
            cfg.nonterms[reduce.lhs].name,
            cfg.nonterms[s.scope].name
        ),
        _ => format!(
            "shift/reduce on {} against rule `{}` (missing precedence)",
            cfg.terms[la].display(),
            reduce.label
        ),
    }
}

/// Reports an EOF cell where `Accept` would mask a reduction by another production.
fn accept_reduce_conflict(cfg: &CfgGrammar, r_prods: &[usize]) -> Option<String> {
    let others: Vec<&str> = r_prods
        .iter()
        .filter(|&&i| i != 0)
        .map(|&i| cfg.prods[i].label.as_str())
        .collect();
    (!others.is_empty()).then(|| format!("reduce/reduce on $: accept vs {}", others.join(" vs ")))
}

/// Table-independent sealing refusals: unit-derivation cycles and precedence on terminal-free
/// rules. Both are reported as conflicts so no table built from such a grammar is certified.
#[must_use]
pub fn grammar_sealing_conflicts(cfg: &CfgGrammar) -> Vec<String> {
    let mut out = Vec::new();
    for cycle in unit_derivation_cycles(cfg) {
        let names: Vec<&str> = cycle.iter().map(|&nt| cfg.nonterms[nt].name.as_str()).collect();
        out.push(format!(
            "grammar-derivation-cycle: `{}` derive themselves through nullable-context unit productions",
            names.join("`, `")
        ));
    }
    for p in &cfg.prods {
        if p.level > 0 && !p.rhs.iter().any(|s| matches!(s, CfgSym::Term(_))) {
            out.push(format!(
                "precedence-on-terminal-free-rule: rule `{}` has a precedence level but no terminal",
                p.label
            ));
        }
    }
    out
}

/// Nonterminal sets that can derive themselves (`A ⇒+ A`).
///
/// Builds the unit-derivation graph, with an edge `A -> B` for every production `A -> α B β`
/// whose `α` and `β` are nullable, and returns each strongly connected component (Tarjan) that
/// has more than one nonterminal or a self-loop, as ascending nonterminal indices.
#[must_use]
pub fn unit_derivation_cycles(cfg: &CfgGrammar) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let n = cfg.nonterms.len();
    let nullable_sym =
        |s: &CfgSym| matches!(*s, CfgSym::NonTerm(nt) if cfg.nullable.get(nt).copied().unwrap_or(false));
    let mut adj_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for p in &cfg.prods {
        if p.lhs >= n {
            continue;
        }
        let prefix_nullable: Vec<bool> = std::iter::once(true)
            .chain(p.rhs.iter().scan(true, |acc, s| {
                *acc = *acc && nullable_sym(s);
                Some(*acc)
            }))
            .collect();
        let mut suffix_nullable = true;
        for i in (0..p.rhs.len()).rev() {
            if let CfgSym::NonTerm(b) = p.rhs[i]
                && b < n
                && prefix_nullable[i]
                && suffix_nullable
            {
                adj_sets[p.lhs].insert(b);
            }
            suffix_nullable = suffix_nullable && nullable_sym(&p.rhs[i]);
        }
    }
    let adj: Vec<Vec<usize>> = adj_sets.into_iter().map(|s| s.into_iter().collect()).collect();

    let mut index = vec![UNVISITED; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0usize;
    let mut out = Vec::new();
    for root in 0..n {
        if index[root] != UNVISITED {
            continue;
        }
        index[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root] = true;
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some(frame) = call.last_mut() {
            let v = frame.0;
            if let Some(&w) = adj[v].get(frame.1) {
                frame.1 += 1;
                if index[w] == UNVISITED {
                    index[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            call.pop();
            if let Some(&(parent, _)) = call.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                if comp.len() > 1 || adj[v].contains(&v) {
                    comp.sort_unstable();
                    out.push(comp);
                }
            }
        }
    }
    out.sort();
    out
}

type DerivedTable = Vec<Vec<BTreeMap<Vec<String>, BTreeSet<(usize, usize)>>>>;

/// Bounded shortest-string ambiguity witness search across all `N` nonterminals.
///
/// Enumerates derivations up to `max_len` tokens bottom-up and returns the shortest token
/// string admitting >= 2 distinct derivations from any nonterminal (preferring the start
/// nonterminal when possible).
#[must_use]
pub fn find_ambiguity_witness_cfg(cfg: &CfgGrammar, max_len: usize) -> Option<String> {
    let nt_count = cfg.nonterms.len();
    // `derived[nt][len]` maps concrete token string -> set of `(prod_idx, split_sig)`
    let mut derived: DerivedTable = vec![vec![BTreeMap::new(); max_len + 1]; nt_count];
    let mut first_sub_witness: Option<String> = None;

    // Seed terminal-only (and epsilon) productions
    for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
        if p.rhs.len() <= max_len && p.rhs.iter().all(|s| matches!(s, CfgSym::Term(_))) {
            let toks: Vec<String> = p
                .rhs
                .iter()
                .map(|s| match s {
                    CfgSym::Term(t) => cfg.terms[*t].display(),
                    CfgSym::NonTerm(_) => unreachable!(),
                })
                .collect();
            let set = derived[p.lhs][toks.len()].entry(toks.clone()).or_default();
            set.insert((pidx, 0));
            if set.len() >= 2 {
                let s = toks.join(" ");
                if p.lhs == 1 {
                    return Some(s);
                }
                if first_sub_witness.is_none() {
                    first_sub_witness = Some(format!("({}) {}", cfg.nonterms[p.lhs].name, s));
                }
            }
        }
    }

    for target_len in 0..=max_len {
        let mut newly_added: Vec<(usize, Vec<String>, usize, usize)> = Vec::new();
        for (pidx, p) in cfg.prods.iter().enumerate().skip(1) {
            if p.rhs.iter().all(|s| matches!(s, CfgSym::Term(_))) {
                continue;
            }
            let mut acc_toks = Vec::new();
            enumerate_cfg_splits(
                pidx,
                p,
                0,
                target_len,
                cfg,
                &derived,
                &mut acc_toks,
                &mut newly_added,
                0,
            );
        }
        for (lhs, toks, pidx, split_sig) in newly_added {
            let set = derived[lhs][toks.len()].entry(toks.clone()).or_default();
            set.insert((pidx, split_sig));
            if set.len() >= 2 {
                let s = toks.join(" ");
                if lhs == 1 {
                    return Some(s);
                }
                if first_sub_witness.is_none() {
                    first_sub_witness = Some(format!("({}) {}", cfg.nonterms[lhs].name, s));
                }
            }
        }
    }

    first_sub_witness
}

#[expect(clippy::too_many_arguments, reason = "bounded DP split enumerator for CFG ambiguity witness")]
fn enumerate_cfg_splits(
    pidx: usize,
    prod: &CfgProd,
    pos: usize,
    rem_len: usize,
    cfg: &CfgGrammar,
    derived: &DerivedTable,
    acc_toks: &mut Vec<String>,
    out: &mut Vec<(usize, Vec<String>, usize, usize)>,
    sig: usize,
) {
    if out.len() >= 512 {
        return;
    }
    if pos == prod.rhs.len() {
        if rem_len == 0 {
            out.push((prod.lhs, acc_toks.clone(), pidx, sig));
        }
        return;
    }
    match prod.rhs[pos] {
        CfgSym::Term(tid) => {
            if rem_len == 0 {
                return;
            }
            acc_toks.push(cfg.terms[tid].display());
            enumerate_cfg_splits(
                pidx,
                prod,
                pos + 1,
                rem_len - 1,
                cfg,
                derived,
                acc_toks,
                out,
                sig.wrapping_mul(31).wrapping_add(tid + 1),
            );
            acc_toks.pop();
        }
        CfgSym::NonTerm(nt) => {
            let start_len = usize::from(!cfg.nullable[nt]);
            for sub_len in start_len..=rem_len {
                let Some(bucket) = derived[nt].get(sub_len) else {
                    continue;
                };
                for sub_toks in bucket.keys().take(12) {
                    let prev_len = acc_toks.len();
                    acc_toks.extend(sub_toks.iter().cloned());
                    enumerate_cfg_splits(
                        pidx,
                        prod,
                        pos + 1,
                        rem_len - sub_len,
                        cfg,
                        derived,
                        acc_toks,
                        out,
                        sig.wrapping_mul(31).wrapping_add(sub_len + 7),
                    );
                    acc_toks.truncate(prev_len);
                    if out.len() >= 512 {
                        return;
                    }
                }
            }
        }
    }
}

/// Longest-first literal punctuation and separators shared by public grammar lexers.
#[must_use]
pub fn symbolic_literals(grammar: &CoreGrammar) -> Vec<String> {
    let mut sym_lits: Vec<String> = Vec::new();
    let mut seen = BTreeSet::new();
    for nt in &grammar.nonterms {
        for r in &nt.rules {
            for it in &r.items {
                match it {
                    GrammarItem::Lit(lit) => {
                        if !lit.is_empty()
                            && !lit.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && seen.insert(lit.clone())
                        {
                            sym_lits.push(lit.clone());
                        }
                    }
                    GrammarItem::TypedNonTerm {
                        repeat:
                            GrammarRepeat::Sep0(sep)
                            | GrammarRepeat::Sep1(sep)
                            | GrammarRepeat::Sep0Trailing(sep)
                            | GrammarRepeat::Sep1Trailing(sep),
                        ..
                    } if !sep.is_empty() && seen.insert(sep.clone()) => {
                        sym_lits.push(sep.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    sym_lits.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    sym_lits
}

/// Pure-Rust maximal-munch lexer for any [`CoreGrammar`] (`G_lex(src: Str) -> List<Str>`).
///
/// Automatically skips whitespace (`#[skip]`) and line/block comments (`//...`, `/*...*/`),
/// recognizes string literals, hex literals, decimal numbers, identifiers, and longest-match
/// literal punctuation/operators declared in `grammar.nonterms`.
#[must_use]
pub fn lex_grammar_source(grammar: &CoreGrammar, src: &str) -> Vec<String> {
    let sym_lits = symbolic_literals(grammar);
    let line_comments = !sym_lits.iter().any(|lit| lit == "//");
    let block_comments = !sym_lits.iter().any(|lit| lit == "/*");
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `// ...` (only when `"//"` is not a declared grammar literal)
        if line_comments && bytes[i..].starts_with(b"//") {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment `/* ... */` (only when `"/*"` is not a declared grammar literal)
        if block_comments && bytes[i..].starts_with(b"/*") {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        // String literal `"..."`
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Hex literal `0x...`
        if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let start = i;
            i += 2;
            while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Decimal integer literal
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // A declared literal can extend an identifier with punctuation.
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if let Some(lit) = sym_lits.iter().find(|lit| src[start..].starts_with(lit.as_str())) {
                i = i.max(start + lit.len());
            }
            out.push(src[start..i].to_owned());
            continue;
        }
        // Longest matching operator / delimiter literal from grammar
        let rest = &src[i..];
        if let Some(matched) = sym_lits.iter().find(|lit| rest.starts_with(lit.as_str())) {
            out.push(matched.clone());
            i += matched.len();
            continue;
        }
        // Single-char fallback (advance by 1 UTF-8 char)
        if let Some(ch) = rest.chars().next() {
            out.push(ch.to_string());
            i += ch.len_utf8();
        } else {
            break;
        }
    }

    out
}

/// Error encountered while skipping grammar trivia (e.g. an unterminated block comment).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TriviaError {
    /// A block comment starting at byte `offset` reached EOF without a closing `*/`.
    UnterminatedBlockComment {
        /// Zero-based byte offset of the opening `/*`.
        offset: usize,
    },
}

impl fmt::Display for TriviaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnterminatedBlockComment { .. } => f.write_str("unterminated block comment"),
        }
    }
}

impl std::error::Error for TriviaError {}

/// Advance `pos` past leading trivia declared by `grammar` (`#[skip]` tokens, or implicit ASCII
/// whitespace when `grammar` declares zero `#[skip]` tokens).
///
/// Always executes the compiled `#[skip]` DFAs (zero pattern string-sniffing) and rejects an
/// unclosed `/*` whenever [`grammar_has_slash_star_block_comment`] holds — matching `CST`,
/// `Native`, and `Lean` identically.
///
/// # Errors
/// Returns [`TriviaError::UnterminatedBlockComment`] if a skipped `/*` block comment reaches EOF
/// without a closing `*/`.
pub fn try_skip_grammar_trivia_for_grammar(
    grammar: &CoreGrammar,
    src: &str,
    mut pos: usize,
) -> Result<usize, TriviaError> {
    let bytes = src.as_bytes();
    let has_explicit_skip = grammar.tokens.iter().any(|t| t.is_skip);
    let trivia_specs: Vec<&CoreTokenSpec> = grammar
        .tokens
        .iter()
        .filter(|spec| spec.is_skip)
        .collect();

    while pos < bytes.len() {
        if !src.is_char_boundary(pos) {
            return Ok(pos);
        }
        let rest = &src[pos..];
        let mut best_len = 0usize;
        for spec in &trivia_specs {
            let len = grammar
                .token_dfas
                .get(&spec.name)
                .map_or_else(|| match_token_prefix(spec, rest), |dfa| dfa.longest_prefix(rest));
            if let Some(len) = len
                && rest.is_char_boundary(len)
            {
                best_len = best_len.max(len);
            }
        }
        if best_len > 0 {
            pos += best_len;
            continue;
        }
        if !has_explicit_skip && bytes[pos].is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if has_explicit_skip
            && rest.starts_with("/*")
            && grammar_has_slash_star_block_comment(grammar)
        {
            return Err(TriviaError::UnterminatedBlockComment { offset: pos });
        }
        break;
    }
    Ok(pos)
}

/// Advance `pos` past leading ASCII whitespace and `//` / `/* ... */` comments, returning
/// [`TriviaError::UnterminatedBlockComment`] if a `/*` comment is unterminated.
///
/// # Errors
/// Returns [`TriviaError::UnterminatedBlockComment`] when `/*` reaches EOF without `*/`.
pub fn try_skip_grammar_trivia(src: &str, mut pos: usize) -> Result<usize, TriviaError> {
    let bytes = src.as_bytes();
    while pos < bytes.len() {
        let b = bytes[pos];
        if b.is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'/' {
            pos += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'*' {
            let start = pos;
            pos += 2;
            while pos + 1 < bytes.len() && !(bytes[pos] == b'*' && bytes[pos + 1] == b'/') {
                pos += 1;
            }
            if pos + 1 >= bytes.len() {
                return Err(TriviaError::UnterminatedBlockComment { offset: start });
            }
            pos += 2;
            continue;
        }
        break;
    }
    Ok(pos)
}

/// Match the longest prefix of `rest` accepted by `spec.pattern` using a compiled deterministic
/// [`TokenDfa`], returning its byte length.
#[must_use]
pub fn match_token_prefix(spec: &CoreTokenSpec, rest: &str) -> Option<usize> {
    use std::cell::RefCell;

    if rest.is_empty() {
        return None;
    }
    let pat = spec.pattern.as_str();
    if pat.is_empty() {
        return None;
    }

    thread_local! {
        static TOKEN_DFA_CACHE: RefCell<BTreeMap<String, Option<CompiledTokenMatcher>>> =
            const { RefCell::new(BTreeMap::new()) };
    }

    TOKEN_DFA_CACHE.with(|cell| {
        let mut map = cell.borrow_mut();
        if map.len() > 256 && !map.contains_key(pat) {
            map.clear();
        }
        let entry = map
            .entry(pat.to_owned())
            .or_insert_with(|| CompiledTokenMatcher::compile(pat));
        entry.as_ref().and_then(|m| m.longest_prefix(rest))
    })
}

/// Van Wyk & Schwerdfeger (GPCE '07) Context-Aware `LR(1)` scanner:
/// scans the next token from `src[pos..]` considering ONLY terminals valid in `table.actions[state]`.
///
/// Returns `(term_id, token_text, tok_start_byte, tok_end_byte)` so both AST parsing and lossless
/// `Cst<T>` / `Span` provenance share one single scanner.
#[must_use]
pub fn scan_next_token_context_aware(
    grammar: &CoreGrammar,
    table: &LrTable,
    state: usize,
    src: &str,
    pos: usize,
) -> Option<(usize, String, usize, usize)> {
    let tok_start = try_skip_grammar_trivia_for_grammar(grammar, src, pos).ok()?;
    if tok_start >= src.len() {
        return Some((0usize, String::new(), tok_start, tok_start));
    }
    if !src.is_char_boundary(tok_start) {
        return None;
    }
    let rest = &src[tok_start..];
    let state_acts = &table.actions[state];

    // 1. Longest valid active literal in `state_acts` (word-boundary enforced for keyword literals)
    let mut best_lit: Option<(usize, usize)> = None;
    for &tid in state_acts.keys() {
        if let CfgTerm::Lit(lit) = &table.cfg.terms[tid]
            && !lit.is_empty()
            && rest.starts_with(lit.as_str())
        {
            let ends_word = lit
                .as_bytes()
                .last()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
            if ends_word
                && rest
                    .as_bytes()
                    .get(lit.len())
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
            {
                continue;
            }
            if best_lit.is_none_or(|(_, bl)| lit.len() > bl) {
                best_lit = Some((tid, lit.len()));
            }
        }
    }

    // 2. Longest valid active lexical token class in `state_acts` (in declaration order)
    let mut best_tok: Option<(usize, usize)> = None;
    for spec in &grammar.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if !state_acts.contains_key(&tid) {
            continue;
        }
        let len = grammar
            .token_dfas
            .get(&spec.name)
            .map_or_else(|| match_token_prefix(spec, rest), |dfa| dfa.longest_prefix(rest));
        if let Some(len) = len
            && rest.is_char_boundary(len)
            && best_tok.is_none_or(|(_, bl)| len > bl)
        {
            let valid = match token_decoder_for_type(&spec.ty) {
                TokenDecoder::Str => true,
                TokenDecoder::Bool => matches!(&rest[..len], "true" | "false"),
                TokenDecoder::Int(_) => parse_int_token_for_type(&spec.ty, &rest[..len]).is_some(),
            };
            if valid {
                best_tok = Some((tid, len));
            }
        }
    }

    // 3. Maximal munch within `valid_terms(state)` with Van Wyk keyword priority on ties
    let (chosen_tid, chosen_len) = match (best_lit, best_tok) {
        (Some((lt, ll)), Some((tt, tl))) => {
            if ll >= tl {
                (lt, ll)
            } else {
                (tt, tl)
            }
        }
        (Some(l), None) => l,
        (None, Some(t)) => t,
        (None, None) => return None,
    };

    let tok_end = tok_start + chosen_len;
    if !src.is_char_boundary(tok_end) {
        return None;
    }
    Some((
        chosen_tid,
        src[tok_start..tok_end].to_owned(),
        tok_start,
        tok_end,
    ))
}

/// Match a single lexed token string against a [`CoreTokenSpec`] pattern using the exact compiled
/// DFA (falling back to legacy pattern heuristics only if regex compilation fails — `GGEN-1`).
#[must_use]
pub fn token_matches_spec(spec: &CoreTokenSpec, tok: &str) -> bool {
    use std::cell::RefCell;

    if tok.is_empty() {
        return false;
    }
    let pat = spec.pattern.as_str();
    if !pat.is_empty() {
        thread_local! {
            static TOKEN_EXACT_CACHE: RefCell<BTreeMap<String, Option<CompiledTokenMatcher>>> =
                const { RefCell::new(BTreeMap::new()) };
        }
        let exact_hit = TOKEN_EXACT_CACHE.with(|cell| {
            let mut map = cell.borrow_mut();
            if map.len() > 256 && !map.contains_key(pat) {
                map.clear();
            }
            let entry = map
                .entry(pat.to_owned())
                .or_insert_with(|| CompiledTokenMatcher::compile(pat));
            entry.as_ref().map(|m| m.matches_exact(tok))
        });
        if let Some(matched) = exact_hit {
            return matched;
        }
    }
    let pat = spec.pattern.as_str();
    if pat.starts_with("//") {
        return tok.starts_with("//");
    }
    if pat.starts_with("/*") || pat.starts_with("/\\*") {
        return tok.starts_with("/*") && tok.ends_with("*/");
    }
    if pat.starts_with('"') {
        return tok.len() >= 2 && tok.starts_with('"') && tok.ends_with('"');
    }
    if pat.starts_with("0x") {
        return tok.len() > 2
            && (tok.starts_with("0x") || tok.starts_with("0X"))
            && tok[2..]
                .bytes()
                .all(|b| b.is_ascii_hexdigit() || b == b'_');
    }
    if pat.starts_with("[0-9]") {
        // Digit-led patterns include decimal points, exponents and suffixes.
        return match_token_prefix(spec, tok) == Some(tok.len());
    }
    if pat.contains("[A-Z]") && !pat.contains("a-zA-Z") {
        let mut bs = tok.bytes();
        let Some(first) = bs.next() else {
            return false;
        };
        return first.is_ascii_uppercase()
            && bs.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    }
    if pat.contains("a-zA-Z") {
        let mut bs = tok.bytes();
        let Some(first) = bs.next() else {
            return false;
        };
        return (first.is_ascii_alphabetic() || first == b'_')
            && bs.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    }
    tok == pat
}

#[cfg(test)]
mod tests {
    use super::{
        GrammarDigest, TriviaError, cached_lalr1_table, try_skip_grammar_trivia,
        try_skip_grammar_trivia_for_grammar,
    };
    use crate::lang::core_ir::{Assoc, Expr, GrammarItem, GrammarRhs, TypeExpr};
    use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule, CoreNonTerm, CoreTokenSpec, GrammarSourceKind};

    use crate::lang::elaborate_spec;

    fn num_tok() -> GrammarItem {
        GrammarItem::TokCap {
            tok_name: "Num".to_owned(),
            var: "n".to_owned(),
        }
    }

    fn rule(level: usize, items: Vec<GrammarItem>) -> CoreGrammarRule {
        CoreGrammarRule {
            bindings: std::collections::BTreeMap::default(),
            level,
            assoc: Assoc::Left,
            items,
            rhs: GrammarRhs::UnitCtor {
                enum_name: "Ast".to_owned(),
                variant: "Unit".to_owned(),
            },
            guard: None,
        }
    }

    fn manual_grammar(nonterms: Vec<(&str, Vec<CoreGrammarRule>)>) -> CoreGrammar {
        CoreGrammar {
            name: "Sealing".to_owned(),
            source_kind: GrammarSourceKind::Str,
            ast_ty: "Ast".to_owned(),
            tokens: vec![CoreTokenSpec {
                name: "Num".to_owned(),
                ty: TypeExpr::Int,
                pattern: "[0-9]+".to_owned(),
                scope: "number".to_owned(),
                is_skip: false,
            }],
            nonterms: nonterms
                .into_iter()
                .map(|(name, rules)| CoreNonTerm {
                    name: name.to_owned(),
                    params: Vec::new(),
                    ast_ty: "Ast".to_owned(),
                    rules,
                })
                .collect(),
            token_dfas: std::collections::BTreeMap::new(),
            lr_table: None,
            format: None,
            runtime_cache: crate::lang::cst_runtime::CoreGrammarCache::default(),
        }
    }

    fn cfg_from(nt_count: usize, prods: Vec<(usize, Vec<super::CfgSym>, usize)>) -> super::CfgGrammar {
        let prods: Vec<super::CfgProd> = prods
            .into_iter()
            .map(|(lhs, rhs, level)| super::CfgProd {
                lhs,
                rhs,
                level,
                assoc: Assoc::Left,
                label: format!("p{lhs}"),
                action: super::CfgAction::PassThrough,
            })
            .collect();
        let (nullable, first) = super::compute_nullable_and_first(nt_count, &prods);
        super::CfgGrammar {
            nonterms: (0..nt_count)
                .map(|i| super::CfgNonTerm {
                    name: format!("N{i}"),
                    ast_ty: String::new(),
                    ebnf_kind: super::EbnfNtKind::User,
                    trailing_sep: false,
                })
                .collect(),
            terms: vec![super::CfgTerm::Eof, super::CfgTerm::Lit("x".to_owned())],
            lit_to_term: std::collections::BTreeMap::new(),
            tok_to_term: std::collections::BTreeMap::new(),
            prods,
            nullable,
            first,
            follow: vec![std::collections::BTreeSet::new(); nt_count],
        }
    }

    #[test]
    fn eof_accept_never_masks_a_reduce_reduce_conflict() {
        let g = manual_grammar(vec![(
            "E",
            vec![rule(0, vec![num_tok()]), rule(0, vec![GrammarItem::NonTerm("x".to_owned())])],
        )]);
        let table = super::build_lalr1_table(&g);
        assert!(
            table.conflicts.iter().any(|c| c.starts_with("reduce/reduce on $: accept vs")),
            "{:?}",
            table.conflicts
        );
        assert!(
            table.conflicts.iter().any(|c| c.starts_with("grammar-derivation-cycle")),
            "{:?}",
            table.conflicts
        );
        let slr = super::build_slr1_table(&g);
        assert!(slr.conflicts.iter().any(|c| c.starts_with("reduce/reduce on $: accept vs")));
    }

    #[test]
    fn unit_derivation_cycles_follow_nullable_context() {
        use super::CfgSym::{NonTerm, Term};
        // N1 -> N2 ; N2 -> N3 N4 ; N3 -> N1 | x ; N4 -> ε | x  =>  {N1, N2, N3} cycle.
        let cfg = cfg_from(
            5,
            vec![
                (0, vec![NonTerm(1)], 0),
                (1, vec![NonTerm(2)], 0),
                (2, vec![NonTerm(3), NonTerm(4)], 0),
                (3, vec![NonTerm(1)], 0),
                (3, vec![Term(1)], 0),
                (4, vec![], 0),
                (4, vec![Term(1)], 0),
            ],
        );
        assert_eq!(super::unit_derivation_cycles(&cfg), vec![vec![1, 2, 3]]);
        // A terminal in the context breaks the cycle.
        let acyclic = cfg_from(
            3,
            vec![
                (0, vec![NonTerm(1)], 0),
                (1, vec![Term(1), NonTerm(2)], 0),
                (2, vec![NonTerm(1)], 0),
                (2, vec![Term(1)], 0),
            ],
        );
        assert!(super::unit_derivation_cycles(&acyclic).is_empty());
        let self_loop = cfg_from(
            2,
            vec![(0, vec![NonTerm(1)], 0), (1, vec![NonTerm(1)], 0), (1, vec![Term(1)], 0)],
        );
        assert_eq!(super::unit_derivation_cycles(&self_loop), vec![vec![1]]);
    }

    #[test]
    fn precedence_on_terminal_free_rule_is_refused() {
        use super::CfgSym::{NonTerm, Term};
        let cfg = cfg_from(
            2,
            vec![
                (0, vec![NonTerm(1)], 0),
                (1, vec![NonTerm(1), NonTerm(1)], 1),
                (1, vec![Term(1)], 0),
            ],
        );
        let refusals = super::grammar_sealing_conflicts(&cfg);
        assert!(
            refusals.iter().any(|c| c.starts_with("precedence-on-terminal-free-rule")),
            "{refusals:?}"
        );
    }

    fn typed_nonterm(var: &str, nonterm: &str) -> GrammarItem {
        GrammarItem::TypedNonTerm {
            var: var.to_owned(),
            nonterm: nonterm.to_owned(),
            args: Vec::new(),
            repeat: crate::lang::core_ir::GrammarRepeat::One,
        }
    }

    #[test]
    fn fmt_policy_v2_distinguishes_capture_names() {
        let with_var = |var: &str| {
            manual_grammar(vec![(
                "S",
                vec![rule(
                    0,
                    vec![GrammarItem::TokCap {
                        tok_name: "Num".to_owned(),
                        var: var.to_owned(),
                    }],
                )],
            )])
        };
        let (a, b) = (with_var("n"), with_var("m"));
        assert_eq!(super::grammar_fmt_policy_blake3(&a), super::grammar_fmt_policy_blake3(&with_var("n")));
        assert_ne!(super::grammar_fmt_policy_blake3(&a), super::grammar_fmt_policy_blake3(&b));
        assert_ne!(super::grammar_fmt_policy_blake3(&a), a.fmt_policy_blake3());
    }

    #[test]
    fn precedence_levels_never_compare_across_nonterminals() {
        // `S -> Y "!" Num | X ; Y -> Num (level 1) ; X -> Num "!" (level 1)`: after `Num`, the
        // reduce `Y -> Num` and the shift `X -> Num · "!"` carry equal levels from different
        // nonterminals' precedence blocks, which must not resolve the conflict.
        let g = manual_grammar(vec![
            (
                "S",
                vec![
                    rule(
                        0,
                        vec![typed_nonterm("y", "Y"), GrammarItem::Lit("!".to_owned()), num_tok()],
                    ),
                    rule(0, vec![typed_nonterm("x", "X")]),
                ],
            ),
            ("Y", vec![rule(1, vec![num_tok()])]),
            ("X", vec![rule(1, vec![num_tok(), GrammarItem::Lit("!".to_owned())])]),
        ]);
        let table = super::build_lalr1_table(&g);
        assert!(
            table
                .conflicts
                .iter()
                .any(|c| c.contains("precedence across nonterminals")),
            "{:?}",
            table.conflicts
        );
        assert!(table.resolved_conflicts.is_empty());
    }

    #[test]
    fn numeric_token_unparsing_requires_a_full_pattern_match() {
        let mut token = CoreTokenSpec {
            name: "Number".to_owned(),
            ty: TypeExpr::Str,
            pattern: r"[0-9]+\.[0-9]+(?:[eE][+-]?[0-9]+)?(?:f32|f64)?".to_owned(),
            scope: "number".to_owned(),
            is_skip: false,
        };
        assert!(super::token_matches_spec(&token, "0.0f32"));
        assert!(super::token_matches_spec(&token, "1.2e-3f64"));
        assert!(!super::token_matches_spec(&token, "0.0f32x"));
        assert!(!super::token_matches_spec(&token, "123"));
        token.pattern = "[0-9]+".to_owned();
        assert!(super::token_matches_spec(&token, "123"));
        assert!(!super::token_matches_spec(&token, "1.0"));
    }

    #[test]
    fn grammar_honors_skip_tokens_so_double_slash_operator_is_not_eaten_as_comment() {
        let src = r#"
tokens FloorLex {
    #[skip] Ws  = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}

enum DivExpr {
    Lit(Int),
    FloorDiv(DivExpr, DivExpr),
}

grammar FloorGrammar : FloorLex <-> DivExpr {
    Num(n)     <-> DivExpr::Lit(n);
    a "//" b   <-> DivExpr::FloorDiv(a, b);

    precedence {
        left DivExpr::FloorDiv;
    }
}
"#;
        let core = elaborate_spec(src).expect("elaborate FloorGrammar");
        let cst = crate::lang::cst::parse_grammar_cst_resilient(&core.grammars[0], "10 // 3");
        assert!(cst.is_ok(), "grammar with // operator should parse");
        assert_eq!(cst.arena.full_text(), "10 // 3");

        let hash_skip_src = r##"
tokens HashLex {
    #[skip] Ws          = "[ \t\r\n]+",
    #[skip] HashComment = "#[^\n]*",
            Num : Int   = "[0-9]+",
}

enum HExpr {
    Lit(Int),
    Add(HExpr, HExpr),
}

grammar HashG : HashLex <-> HExpr {
    HExpr {
        Num(n)  <-> HExpr::Lit(n);
        a "+" b <-> HExpr::Add(a, b);
        precedence {
            left HExpr::Add;
        }
    }
}
"##;
        let core = elaborate_spec(hash_skip_src).expect("elaborate HashG");
        let cst = crate::lang::cst::parse_grammar_cst_resilient(
            &core.grammars[0],
            "# lead\n 1 + # mid\n 2",
        );
        assert!(
            cst.is_ok(),
            "custom #[skip] HashComment must be skipped cleanly"
        );
        assert_eq!(cst.arena.full_text(), "# lead\n 1 + # mid\n 2");
    }

    #[test]
    fn unterminated_block_comment_errors_instead_of_consuming_to_eof() {
        assert_eq!(
            try_skip_grammar_trivia("  /* unterminated", 0),
            Err(TriviaError::UnterminatedBlockComment { offset: 2 })
        );
        assert_eq!(try_skip_grammar_trivia("  /* ok */ x", 0), Ok(11));

        let src = r#"
tokens CommentLex {
    #[skip] Ws           = "[ \t\r\n]+",
    #[skip] BlockComment = "/\\*(?:[^*]|\\*+[^*/])*\\*+/",
            Num : Int    = "[0-9]+",
}

enum E {
    Lit(Int),
    Add(E, E),
}

grammar CommentG : CommentLex <-> E {
    Num(n)  <-> E::Lit(n);
    a "+" b <-> E::Add(a, b);

    precedence {
        left E::Add;
    }
}

test ok_comment {
    CommentG_parse_str("1 /* ok */ + 2")
}
"#;
        let core = elaborate_spec(src).expect("elaborate CommentG");
        let grammar = &core.grammars[0];
        assert_eq!(
            try_skip_grammar_trivia_for_grammar(grammar, " /* unclosed", 0),
            Err(TriviaError::UnterminatedBlockComment { offset: 1 })
        );
        assert!(
            crate::lang::cst::parse_ast_with_spans(grammar, "1 /* ok */ + 2").is_some(),
            "closed block comment should parse"
        );
        assert!(
            crate::lang::cst::parse_ast_with_spans(grammar, "1 + /* unterminated").is_none(),
            "unterminated block comment must fail parse cleanly"
        );
    }

    #[test]
    fn grammar_digest_is_span_free_and_never_collides_by_name() {
        use crate::lang::Span;
        let make_grammar = |lit: &str, _guard_span: Span| CoreGrammar {
            name: "SameName".to_owned(),
            source_kind: GrammarSourceKind::Str,
            ast_ty: "Ast".to_owned(),
            tokens: vec![CoreTokenSpec {
                name: "Ws".to_owned(),
                ty: TypeExpr::Unit,
                pattern: "[ \\t\\r\\n]+".to_owned(),
                scope: "whitespace".to_owned(),
                is_skip: true,
            }],
            nonterms: vec![CoreNonTerm {
                name: "Start".to_owned(),
                params: Vec::new(),
                ast_ty: "Ast".to_owned(),
                rules: vec![CoreGrammarRule { bindings:std::collections::BTreeMap::default(),
                    level: 0,
                    assoc: Assoc::Left,
                    items: vec![GrammarItem::Lit(lit.to_owned())],
                    rhs: GrammarRhs::UnitCtor {
                        enum_name: "Ast".to_owned(),
                        variant: "Unit".to_owned(),
                    },
                    guard: Some(Expr::Bool(true, crate::lang::core_ir::CoreTy::Bool)),
                }],
            }],
            token_dfas: std::collections::BTreeMap::new(),
            lr_table: None,
            format: None,
            runtime_cache: crate::lang::cst_runtime::CoreGrammarCache::default(),
        };

        let g1 = make_grammar("alpha", Span::new(1, 5, 1, 2));
        let g1_shifted = make_grammar("alpha", Span::new(99, 103, 10, 4));
        let g2 = make_grammar("beta", Span::new(1, 5, 1, 2));

        assert_eq!(
            GrammarDigest::of(&g1),
            GrammarDigest::of(&g1_shifted),
            "Span shifts in guard expressions must not change GrammarDigest"
        );
        assert_ne!(
            GrammarDigest::of(&g1),
            GrammarDigest::of(&g2),
            "distinct grammars sharing a name must have distinct GrammarDigests"
        );

        let t1 = cached_lalr1_table(&g1);
        let t2 = cached_lalr1_table(&g2);
        assert_ne!(
            t1.cfg.terms, t2.cfg.terms,
            "cached LALR tables for same-named grammars must never collide"
        );
    }

    #[test]
    fn p1_2_p1_4_p1_6_p2_9_unparse_dfa_reseal_utf8_and_ll1_regressions() {
        let src = r#"
enum NumAst { TwoDigit(Int), Hex4(U64), Items(List<Int>) }
tokens NumLex {
    #[skip] Ws = "[ \t\r\n]+",
    TwoDig: Int = "[1-9][0-9]",
    Hex4Tok: U64 = "0x[0-9a-fA-F]{4}",
}
grammar NumG : NumLex <-> NumAst {
    NumAst {
        TwoDig(n) <-> NumAst::TwoDigit(n);
        Hex4Tok(h) <-> NumAst::Hex4(h);
        "[" xs:{TwoDig ","?}+ "]" <-> NumAst::Items(xs);
    }
}
"#;
        let core = elaborate_spec(src).expect("elaborate NumG");
        let g = core.grammars.iter().find(|g| g.name == "NumG").expect("NumG");

        // P1-2: Numeric unparse MUST validate formatted text against the token's compiled DFA!
        assert_eq!(
            crate::lang::cst::unparse_token_val(g, "TwoDig", &crate::lang::val::Val::Z(42.into())),
            Some("42".to_owned())
        );
        assert_eq!(
            crate::lang::cst::unparse_token_val(g, "TwoDig", &crate::lang::val::Val::Z(5.into())),
            None,
            "P1-2: single-digit 5 must be rejected by [1-9][0-9] DFA"
        );
        assert_eq!(
            crate::lang::cst::unparse_token_val(g, "TwoDig", &crate::lang::val::Val::Z((-12).into())),
            None,
            "P1-2: negative -12 must be rejected by [1-9][0-9] DFA"
        );
        assert!(
            crate::lang::cst::is_hex_token_spec(g, &g.tokens[2]),
            "P1-2: fixed-width 0x[0-9a-fA-F]{{4}} must be recognized as hex"
        );

        // P2-9: `check_cfg_ll1` accepts trailing-separator `__sep1t` list grammars (`[10, 20,]`).
        let table = cached_lalr1_table(g);
        assert!(
            super::check_cfg_ll1(&table.cfg),
            "P2-9: trailing-separator Sep1Trailing grammar should pass check_cfg_ll1"
        );

        // P1-6: non-UTF-8-boundary byte offset must NEVER panic in trivia skip or scanner!
        let utf8_src = "é42";
        assert!(!utf8_src.is_char_boundary(1));
        assert!(try_skip_grammar_trivia_for_grammar(g, utf8_src, 1).is_ok());
        assert!(super::scan_next_token_context_aware(g, &table, 0, utf8_src, 1).is_none());

        // P1-4a: `reseal_delta` mutating a grammar's token pattern refreshes `token_dfas` & `lr_table`.
        let resealed = core
            .reseal_delta(|draft| {
                draft.grammars[0].tokens[1].pattern = "[1-9][0-9][0-9]".to_owned();
            })
            .expect("reseal_delta grammar mutation");
        let g_new = &resealed.grammars[0];
        assert_eq!(
            crate::lang::cst::unparse_token_val(
                g_new,
                "TwoDig",
                &crate::lang::val::Val::Z(42.into()),
            ),
            None,
            "P1-4a: reseal_delta must refresh token_dfas so 42 no longer matches [1-9][0-9][0-9]"
        );
        assert_eq!(
            crate::lang::cst::unparse_token_val(
                g_new,
                "TwoDig",
                &crate::lang::val::Val::Z(123.into()),
            ),
            Some("123".to_owned())
        );

        // P1-4b: `verify_core` rejects duplicate enum declarations.
        let dup_res = core.try_reseal(|draft| {
            let clone_e = draft.enums[0].clone();
            draft.enums.push(clone_e);
        });
        assert!(
            dup_res.is_err(),
            "P1-4b: duplicate enum declaration must be refused by verify_core"
        );
    }

    #[test]
    fn nullable_dfa_and_trailing_sep_ll1_regressions() {
        let nullable_dfa = super::compile_token_dfa("a*").expect("compile nullable DFA");
        assert!(
            !nullable_dfa.matches_exact(""),
            "nullable DFA must reject empty string to stay in parity with Native/Lean/Symbolic"
        );
        assert!(nullable_dfa.matches_exact("aaa"));

        // Shared `(Elem, ",")` used by BOTH non-trailing `Sep1` and trailing `Sep1Trailing`
        // must still be recognized as LL(1).
        let shared_src = r#"
enum Elem { Id(Str) }
enum Root { Call(List<Elem>), Arr(List<Elem>) }
tokens SharedLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar SharedG: SharedLex <-> Root {
    Root {
        "(" xs:{Elem ","}+ ")" <-> Root::Call(xs);
        "[" xs:{Elem ","?}+ "]" <-> Root::Arr(xs);
    }
    Elem {
        Id(x) <-> Elem::Id(x);
    }
}
"#;
        let parsed = crate::lang::parser::parse_program(shared_src).expect("parse shared");
        let core = crate::lang::check_and_elaborate(&parsed).expect("elaborate shared");
        let table = cached_lalr1_table(&core.grammars[0]);
        assert!(
            table.is_ll1,
            "shared Sep1 + Sep1Trailing on non-nullable Elem must pass check_cfg_ll1"
        );

        // Trailing-separator list over a nullable element (`OptElem -> Id?`) is ambiguous
        // (`[ , ]` = 1 elem + trailing comma vs 2 elems) and must NOT be classified LL(1).
        let null_elem_src = r#"
enum OptElem { Maybe(Option<Str>) }
enum Root { Arr(List<OptElem>) }
tokens NullLex {
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}
grammar NullTrailingG: NullLex <-> Root {
    Root {
        "[" xs:{OptElem ","?}+ "]" <-> Root::Arr(xs);
    }
    OptElem {
        x:Id? <-> OptElem::Maybe(x);
    }
}
"#;
        let p2 = crate::lang::parser::parse_program(null_elem_src).expect("parse null_elem");
        let c2 = crate::lang::check_and_elaborate(&p2).expect("elaborate null_elem");
        let t2 = cached_lalr1_table(&c2.grammars[0]);
        assert!(
            !t2.is_ll1,
            "Sep1Trailing over nullable OptElem must be rejected by check_cfg_ll1"
        );

        // Unseparated `Many0` and `Many1` over a nullable element are infinitely ambiguous and
        // must also be rejected by `check_cfg_ll1`.
        for (quant, label) in [("*", "Many0"), ("+", "Many1")] {
            let null_many_src = format!(
                r#"
enum OptElem {{ Maybe(Option<Str>) }}
enum Root {{ Seq(List<OptElem>) }}
tokens NullManyLex {{
    #[skip] Ws = "[ \t\r\n]+",
    Id: Str = "[a-z]+",
}}
grammar NullManyG: NullManyLex <-> Root {{
    Root {{
        "[" xs:OptElem{quant} "]" <-> Root::Seq(xs);
    }}
    OptElem {{
        x:Id? <-> OptElem::Maybe(x);
    }}
}}
"#
            );
            let pm = crate::lang::parser::parse_program(&null_many_src).expect("parse null many");
            let cm = crate::lang::check_and_elaborate(&pm).expect("elaborate null many");
            let tm = cached_lalr1_table(&cm.grammars[0]);
            assert!(
                !tm.is_ll1,
                "{label} over nullable OptElem must be rejected by check_cfg_ll1"
            );
        }
    }

    #[test]
    fn compile_token_dfa_high_byte_class_and_state_cap_never_panic() {
        use super::{compile_token_dfa, validate_portable_token_regex};

        // High byte-class pattern near the 4096-state cap (3072 states) compiles cleanly.
        let near_cap = "[acegikmoqsuwyACEGIKMOQSUWY02468!#%&*,.:;=@^~]*a[ -~]{10}";
        let dfa = compile_token_dfa(near_cap).expect("3072-state high-alphabet DFA should compile");
        assert!(dfa.matches_exact("a0123456789"));
        assert!(!dfa.matches_exact("a012345678"));

        // High byte-class pattern above the 4096-state cap must fail cleanly with Err, never panic
        // on stale lazy-DFA state IDs after a cache clear.
        let over_cap = "[acegikmoqsuwyACEGIKMOQSUWY02468!#%&*,.:;=@^~]*a[ -~]{11}";
        let err = compile_token_dfa(over_cap).expect_err("over-4096-state DFA must return Err");
        assert!(
            err.contains("exceeds DFA state limit") || err.contains("exceeded DFA cache"),
            "unexpected error: {err}"
        );

        // Nested quantifier patterns that previously triggered lazy-DFA cache clears must never panic.
        for pat in [
            "(?:a{1,15}){1,100}",
            "(?:a{1,12}){1,127}",
            "(?:[abc]{1,15}){1,100}",
            "(?:a{1,20}){1,80}",
            "(?:a{1,25}){1,60}",
            "(?:a|b)*a(?:a|b){12}",
        ] {
            assert!(
                validate_portable_token_regex(pat).is_ok(),
                "expected `{pat}` to pass portable validation"
            );
            let _ = compile_token_dfa(pat);
        }
    }

    #[test]
    fn validate_portable_token_regex_accepts_portable_and_rejects_non_portable() {
        use super::validate_portable_token_regex;

        assert!(validate_portable_token_regex("[0-9]+").is_ok());
        assert!(validate_portable_token_regex("a{256}{4}").is_ok());
        assert!(validate_portable_token_regex("((a*)*)").is_ok());
        assert!(validate_portable_token_regex("").is_err());
        assert!(validate_portable_token_regex(r"\p{L}+").is_err());
        assert!(validate_portable_token_regex("a{257}").is_err());
        assert!(validate_portable_token_regex("(?:a*){256}{4}(?:b*){256}{4}").is_err());
    }
}

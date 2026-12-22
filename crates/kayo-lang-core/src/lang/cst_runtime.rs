#![forbid(unsafe_code)]
//! Compiled high-throughput runtime tables for [`CoreGrammar`] CST parsing & generic formatting.
//!
//! Built once lazily per [`CoreGrammar`] and cached on [`CoreGrammarCache`] (`OnceLock` — zero
//! BLAKE3 re-hashing, zero `Mutex` locks, zero `serde_json` on hot paths):
//! - Dense flat `[state * 256 + byte]` `FastDfa` tables (from `CoreGrammar.token_dfas`),
//! - Dense `O(1)` `actions` and `gotos` arrays (replacing `BTreeMap` lookups in LR shift/reduce),
//! - Per-state `lex_class` equivalence IDs (eliminating 3–6× redundant re-lexing across LR reductions),
//! - Zero-Drop Trivia Conservation (`split_raw_trivia_items`: every non-whitespace byte in a skipped
//!   gap is preserved as comment trivia — never silently dropped for `#`, `--`, `;`, or any DSL),
//! - Precomputed `merge_hazards` (for lexer-aware maximal-munch guard in formatting),
//! - Structural `is_recursive_list` & `default_sep` on [`GrammarProdMeta`], and
//! - FIRST-set `sync_terms` for declaration-level resilient recovery fallback.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::sync::{Arc, OnceLock};

use crate::lang::val::Val;
use crate::lang::core_ir::{CoreGrammar, GrammarItem, GrammarRhs, TypeExpr};
use crate::lang::cst::{EbnfListKind, GrammarProdMeta, PrecArity};
use crate::lang::fmt::generic::CompiledFormatPolicy;
use crate::lang::grammar_lr::{
    CfgAction, CfgSym, CfgTerm, EbnfNtKind, LrAction, LrTable, ResolvedConflictKind, TokenDfa,
    cached_lalr1_table, compile_token_dfa, parse_int_token_for_type,
};
use crate::lang::syntax_tree::{
    ARENA_FLAG_HAS_COMMENT, ARENA_FLAG_HAS_LEAD_BLANK, ARENA_FLAG_HAS_LEAD_COMMENT,
    ARENA_FLAG_HAS_LINE_COMMENT, ARENA_FLAG_HAS_NEWLINE, ARENA_FLAG_HAS_TRAIL_COMMENT,
    ARENA_FLAG_HAS_TRAIL_NL, ARENA_NO_LR_STATE, ArenaTrivia,
};
use crate::lang::trivia::TriviaKind;

/// Slice descriptor of leading or trailing [`ArenaTrivia`] pushed into [`SyntaxArena::trivia`].
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ArenaTriviaSpan {
    pub(crate) start: u32,
    pub(crate) len: u32,
    pub(crate) byte_start: u32,
    pub(crate) byte_len: u32,
    pub(crate) flags: u8,
}

/// Dense `[state * 256 + byte]` byte-level DFA with 1-byte `start_bytes` fast-reject.
/// Dense `[state * 256 + byte]` byte-level DFA with 1-byte `start_bytes` fast-reject and compact
/// `u16` state indices (`u16::MAX` = dead, halving L1/L2 cache footprint).
#[derive(Debug, Clone)]
pub(crate) struct FastDfa {
    start: u16,
    accept: Vec<bool>,
    trans: Vec<u16>,
    pub(crate) start_bytes: [bool; 256],
}

impl FastDfa {
    pub(crate) fn from_token_dfa(dfa: &TokenDfa) -> Self {
        let n = dfa.states.len();
        let mut accept = Vec::with_capacity(n);
        let mut trans = vec![u16::MAX; n * 256];
        for (si, st) in dfa.states.iter().enumerate() {
            accept.push(st.accept);
            let base = si * 256;
            for &(lo, hi, next) in &st.transitions {
                let next16 = u16::try_from(next).unwrap_or(u16::MAX);
                for b in lo..=hi {
                    trans[base + usize::from(b)] = next16;
                }
            }
        }
        let mut start_bytes = [false; 256];
        if (dfa.start as usize) < n {
            let base = (dfa.start as usize) * 256;
            for b in 0..256 {
                start_bytes[b] = trans[base + b] != u16::MAX;
            }
        }
        Self {
            start: u16::try_from(dfa.start).unwrap_or(0),
            accept,
            trans,
            start_bytes,
        }
    }

    /// Returns `true` if no transition in this DFA consumes any non-ASCII byte (`>= 0x80`).
    #[inline]
    pub(crate) fn is_ascii_only(&self) -> bool {
        let num_states = self.accept.len();
        for st in 0..num_states {
            let row = &self.trans[st * 256 + 128..(st + 1) * 256];
            if row.iter().any(|&next| next != u16::MAX) {
                return false;
            }
        }
        true
    }

    /// Returns a 256-entry table marking every byte that has at least one live transition in this DFA.
    pub(crate) fn active_bytes(&self) -> [bool; 256] {
        let mut out = [false; 256];
        let num_states = self.accept.len();
        for st in 0..num_states {
            let row = &self.trans[st * 256..(st + 1) * 256];
            for (b, &next) in row.iter().enumerate() {
                if next != u16::MAX {
                    out[b] = true;
                }
            }
        }
        out
    }

    /// Returns `true` if stepping `bytes` from `self.start` stays in a live (non-dead) DFA state.
    #[inline]
    pub(crate) fn is_live_prefix(&self, bytes: &[u8]) -> bool {
        let Some(&first) = bytes.first() else {
            return false;
        };
        if !self.start_bytes[usize::from(first)] {
            return false;
        }
        let mut st = usize::from(self.start);
        for &b in bytes {
            let next = self.trans[st * 256 + usize::from(b)];
            if next == u16::MAX {
                return false;
            }
            st = usize::from(next);
        }
        true
    }

    /// Returns the longest non-empty byte prefix of `bytes` accepted by this DFA.
    #[inline]
    pub(crate) fn longest_prefix(&self, bytes: &[u8]) -> Option<usize> {
        let first = *bytes.first()?;
        if !self.start_bytes[usize::from(first)] {
            return None;
        }
        let mut st = usize::from(self.start);
        let mut best = None;
        for (idx, &b) in bytes.iter().enumerate() {
            let next = self.trans[st * 256 + usize::from(b)];
            if next == u16::MAX {
                break;
            }
            st = usize::from(next);
            if self.accept[st] {
                best = Some(idx + 1);
            }
        }
        best
    }

    /// Returns `true` iff any non-dead DFA state transitions on `b'\n'` into a live state that
    /// still has at least one outgoing transition (distinguishing multi-line block comments like
    /// `/* */`, `(* *)`, `{- -}`, `<!-- -->` from newline-consuming line comments like
    /// `//[^\n]*\n?` where `\n` enters a sink accepting state with no outgoing transitions —
    /// `FMT-30a`).
    #[inline]
    pub(crate) fn accepts_interior_newline(&self) -> bool {
        let num_states = self.accept.len();
        let bi = usize::from(b'\n');
        (0..num_states).any(|st| {
            let next = self.trans[st * 256 + bi];
            if next == u16::MAX {
                return false;
            }
            let row = usize::from(next) * 256;
            self.trans[row..row + 256].iter().any(|&t| t != u16::MAX)
        })
    }

    /// Synthesizes a short, readable, valid UTF-8 token accepted by this DFA that is NOT in
    /// `forbidden` (used by Purdom '72 grammar-driven sentence generation).
    pub(crate) fn find_shortest_accepted(
        &self,
        forbidden: &BTreeSet<String>,
    ) -> Option<String> {
        use std::collections::VecDeque;

        const PREFERRED_BYTES: &[u8] = b"a0_\"x1b2c3A9-+.!#$%&'()*,/:;<=>?@[\\]^`{|}~BCDEFGHIJKLMNOPQRSTUVWXYZdefghijklmnopqrstuvwyz45678 \t\n\r";
        if self.accept.is_empty() {
            return None;
        }
        // Prefer readable lowercase/digit/quote/punctuation ASCII bytes so generated sentences
        // are human-readable and avoid control characters, falling back to full UTF-8 bytes when
        // a token matches non-ASCII characters (e.g. Greek letters or Unicode arrows).
        let mut queue: VecDeque<(u16, Vec<u8>)> = VecDeque::new();
        let mut visits = vec![0u8; self.accept.len()];
        queue.push_back((self.start, Vec::new()));

        let mut expansions = 0usize;
        while let Some((st, bytes)) = queue.pop_front() {
            if expansions >= 2048 {
                break;
            }
            expansions += 1;
            if !bytes.is_empty()
                && self.accept[usize::from(st)]
                && let Ok(s) = std::str::from_utf8(&bytes)
                && !forbidden.contains(s)
                && self.longest_prefix(s.as_bytes()) == Some(s.len())
            {
                return Some(s.to_owned());
            }
            if bytes.len() >= 64 {
                continue;
            }
            let row = usize::from(st) * 256;
            let mut pushed = false;
            for &b in PREFERRED_BYTES {
                let next = self.trans[row + usize::from(b)];
                if next != u16::MAX && visits[usize::from(next)] < 32 {
                    visits[usize::from(next)] += 1;
                    let mut nb = bytes.clone();
                    nb.push(b);
                    queue.push_back((next, nb));
                    pushed = true;
                }
            }
            if !pushed {
                for b in 0x80u8..=0xFFu8 {
                    let next = self.trans[row + usize::from(b)];
                    if next != u16::MAX && visits[usize::from(next)] < 8 {
                        visits[usize::from(next)] += 1;
                        let mut nb = bytes.clone();
                        nb.push(b);
                        queue.push_back((next, nb));
                    }
                }
            }
        }
        None
    }

    /// Synthesizes a short non-empty printable ASCII prefix that enters a live, NON-accepting
    /// DFA state (e.g. `"\"a"`, `"/*"`, `"0x"`, `"1."`), for universal negative lexer testing.
    /// Prefers length >= 2 prefixes when reachable so multi-character incomplete tokens like
    /// `"0x"` or `"0."` are not shadowed by single-digit `"0"`.
    pub(crate) fn find_non_accepting_prefix(&self) -> Option<String> {
        use std::collections::VecDeque;

        const PREFERRED_BYTES: &[u8] = b"\"/*01x.a-({<!#$%&'+=:;?@\\^_|~";
        if self.accept.is_empty() {
            return None;
        }
        let mut queue: VecDeque<(u16, Vec<u8>)> = VecDeque::new();
        let mut seen = vec![false; self.accept.len()];
        seen[usize::from(self.start)] = true;
        queue.push_back((self.start, Vec::new()));

        let mut len1_fallback: Option<String> = None;
        let mut expansions = 0usize;
        while let Some((st, bytes)) = queue.pop_front() {
            if expansions >= 256 {
                break;
            }
            expansions += 1;
            if !bytes.is_empty()
                && !self.accept[usize::from(st)]
                && let Ok(s) = std::str::from_utf8(&bytes)
            {
                if bytes.len() >= 2 {
                    return Some(s.to_owned());
                }
                if len1_fallback.is_none() {
                    len1_fallback = Some(s.to_owned());
                }
            }
            if bytes.len() >= 8 {
                continue;
            }
            let row = usize::from(st) * 256;
            for b in PREFERRED_BYTES
                .iter()
                .copied()
                .chain(0x21u8..=0x7Eu8)
                .chain(0x80u8..=0xFFu8)
            {
                let next = self.trans[row + usize::from(b)];
                if next != u16::MAX && !seen[usize::from(next)] {
                    seen[usize::from(next)] = true;
                    let mut nb = bytes.clone();
                    nb.push(b);
                    queue.push_back((next, nb));
                }
            }
        }
        len1_fallback
    }
}

/// Compact `Copy` LR action returned by [`CompiledGrammarRuntime::action`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackedAction {
    Error,
    Accept,
    Shift(u32),
    Reduce(u32),
}

/// Compact 4-byte encoded action stored in flat dense `actions` table (`0` = Error, `1` = Accept,
/// `2..0x8000_0000` = Shift(s + 2), `>= 0x8000_0000` = Reduce(p)).
const ACT_ERROR: u32 = 0;
const ACT_ACCEPT: u32 = 1;
const ACT_REDUCE_BIT: u32 = 0x8000_0000;

/// Inline-stored active literal candidate (zero heap indirection for literals `<= 16` bytes!).
#[derive(Debug, Clone)]
pub(crate) struct InlineLit {
    pub(crate) bytes: [u8; 16],
    pub(crate) len: u8,
    pub(crate) ends_word: bool,
    pub(crate) tid: u16,
    pub(crate) overflow: Option<Box<str>>,
}

impl InlineLit {
    #[inline]
    fn as_bytes(&self) -> &[u8] {
        if let Some(ov) = &self.overflow {
            ov.as_bytes()
        } else {
            &self.bytes[..usize::from(self.len)]
        }
    }
}

/// Per-`lex_class` deduplicated scanning table with `O(1)` first-byte literal buckets and
/// `O(1)` first-byte active-token bitmask (eliminates scanning irrelevant literals & DFAs!).
#[derive(Debug, Clone)]
pub(crate) struct LexClassTable {
    /// `(start, len)` slice inside `lits` for ASCII first byte `0..128` (longest-first per byte).
    lit_buckets: [(u16, u16); 128],
    lits: Vec<InlineLit>,
    /// Bit `k` set iff `tok_dfas[k]` is BOTH active in this lex class AND accepts byte `b` first.
    tok_mask_by_byte: [u32; 256],
    /// Fallback indices for grammars with > 32 token classes.
    extra_toks: Vec<u16>,
}

/// Compiled `#[skip]` comment DFA used by both `skip_trivia_fast` and Zero-Drop trivia splitting.
#[derive(Debug, Clone)]
pub(crate) struct SkipCommentDfa {
    pub(crate) dfa: FastDfa,
    pub(crate) is_block: bool,
}

/// Compiled active lexical token class for context-aware scanning.
#[derive(Debug, Clone)]
pub(crate) struct CompiledTokDfa {
    pub(crate) tid: u16,
    pub(crate) dfa: FastDfa,
}

/// Pre-indexed `Val` constructor kind per terminal ID.
#[derive(Debug, Clone)]
pub(crate) enum TokenValKind {
    Eof,
    Str,
    Bool,
    Int(TypeExpr),
}

/// Compiled runtime bundle built once per [`CoreGrammar`].
#[derive(Debug)]
pub(crate) struct CompiledGrammarRuntime {
    pub(crate) table: Arc<LrTable>,
    pub(crate) num_terms: usize,
    pub(crate) num_nonterms: usize,
    pub(crate) actions: Vec<u32>,
    pub(crate) gotos: Vec<u16>,
    pub(crate) lex_classes: Vec<LexClassTable>,
    pub(crate) tok_dfas: Vec<CompiledTokDfa>,
    pub(crate) lex_class: Vec<u32>,
    /// Per state `f`: interned class of every terminal valid in any state that can precede `f`
    /// in a non-consuming reduce chain (`Pred*(f)`, including `f`), indexing `lex_classes`.
    pub(crate) chain_class: Vec<u32>,
    /// Per state: `chain_class[f] != lex_class[f]`.
    pub(crate) chain_widens: Vec<bool>,
    /// Interned class of every non-empty literal and every lexical token in the grammar.
    pub(crate) universal_class: u32,
    pub(crate) has_implicit_ws_skip: bool,
    pub(crate) has_ws_skip: bool,
    pub(crate) ws_skips: Vec<FastDfa>,
    pub(crate) comment_skips: Vec<SkipCommentDfa>,
    pub(crate) comment_start_bytes: [bool; 256],
    pub(crate) token_val_kinds: Vec<TokenValKind>,
    pub(crate) prod_meta: Arc<Vec<GrammarProdMeta>>,
    pub(crate) merge_hazards: BTreeSet<String>,
    /// Fast 256-entry prefilter: `true` iff `b` starts any string in `merge_hazards`.
    hazard_start_bytes: [bool; 256],
    /// Fast 256-entry prefilter: `true` iff `b` starts any `tok_dfas` regex token.
    tok_start_bytes: [bool; 256],
    pub(crate) sync_terms: BTreeSet<usize>,
    /// Canonical resolved precedence/associativity conflict keys `(key, kind)`.
    pub(crate) resolved_conflict_keys: Vec<(String, ResolvedConflictKind)>,
    /// Lookup from `(lr_state, lookahead_tid)` to index in `resolved_conflict_keys`.
    pub(crate) resolved_conflict_map: BTreeMap<(u32, u16), usize>,
    /// Precomputed exact LR(0) kernel-item owner nonterminal per LR state for `lr_error::<G>::<NT>`.
    pub(crate) state_error_nt: Vec<String>,
    /// Parallel to `comment_skips`: `true` iff the comment DFA can start with ASCII space or tab.
    pub(crate) comment_overlaps_ws: Vec<bool>,
    /// `true` iff byte `b` is accepted as a 1-byte literal or lexical token anywhere in the grammar.
    pub(crate) single_byte_valid_in_grammar: [bool; 256],
    /// Precomputed unshadowed non-accepting DFA prefix token/comment names.
    pub(crate) non_accepting_prefix_allowed: BTreeSet<String>,
    /// Precomputed LALR(1)-formable multi-character merge hazards (excluding `NonAssocError`).
    pub(crate) formable_merge_hazards_set: BTreeSet<String>,
}

impl CompiledGrammarRuntime {
    /// Builds the compiled runtime tables once from `g` and its cached [`LrTable`].
    #[must_use]
    pub(crate) fn build(g: &CoreGrammar) -> Arc<Self> {
        let table = cached_lalr1_table(g);
        Self::build_from_table(g, table)
    }

    /// Builds the compiled runtime tables from an already-constructed (or AOT-loaded) [`LrTable`].
    #[must_use]
    pub(crate) fn build_from_table(g: &CoreGrammar, table: Arc<LrTable>) -> Arc<Self> {
        let num_states = table.actions.len();
        let num_terms = table.cfg.terms.len();
        let num_nonterms = table.cfg.nonterms.len();

        let (actions, gotos) = build_dense_lr_tables(&table, num_states, num_terms, num_nonterms);
        let (has_implicit_ws_skip, has_ws_skip, ws_skips, comment_skips, comment_start_bytes) =
            build_skip_classifiers(g);
        let tok_dfas = build_active_tok_dfas(g, &table);
        let LexTables {
            lex_classes,
            lex_class,
            chain_class,
            chain_widens,
            universal_class,
        } = build_per_state_lex_tables(&table, &tok_dfas, num_states, None);
        let token_val_kinds = build_token_val_kinds(g, &table);
        let prod_meta = Arc::new(build_prod_meta(g, &table));
        let merge_hazards = build_merge_hazards(g, &table);
        let hazard_start_bytes = build_hazard_start_bytes(&merge_hazards);
        let tok_start_bytes = build_tok_start_bytes(&tok_dfas);
        let sync_terms = build_sync_terms(&table);
        let (resolved_conflict_keys, resolved_conflict_map) =
            build_resolved_conflict_index(&table, &prod_meta);
        let state_error_nt = build_state_error_nt(&table);
        let comment_overlaps_ws = build_comment_overlaps_ws(&ws_skips, &comment_skips);
        let single_byte_valid_in_grammar = build_single_byte_valid(&table, &tok_dfas);
        let non_accepting_prefix_allowed =
            compute_non_accepting_prefix_tokens(&table, &tok_dfas, &comment_skips);
        let formable_merge_hazards_set =
            compute_formable_merge_hazards(&table, &tok_dfas, &merge_hazards);

        Arc::new(Self {
            table,
            num_terms,
            num_nonterms,
            actions,
            gotos,
            lex_classes,
            tok_dfas,
            lex_class,
            chain_class,
            chain_widens,
            universal_class,
            has_implicit_ws_skip,
            has_ws_skip,
            ws_skips,
            comment_skips,
            comment_start_bytes,
            token_val_kinds,
            prod_meta,
            merge_hazards,
            hazard_start_bytes,
            tok_start_bytes,
            sync_terms,
            resolved_conflict_keys,
            resolved_conflict_map,
            state_error_nt,
            comment_overlaps_ws,
            single_byte_valid_in_grammar,
            non_accepting_prefix_allowed,
            formable_merge_hazards_set,
        })
    }

    /// Reconstructs a [`CompiledGrammarRuntime`] directly from precompiled AOT static parts
    /// (zero elaboration and zero LALR(1) table construction at startup — `FMT-21`).
    ///
    /// `chain_terms` carries the serialized per-state chain terminal sets (`KLT4`); `None`
    /// (`KLT3`) recomputes them from `table` with [`build_chain_class_terms`].
    #[must_use]
    #[expect(clippy::too_many_lines, reason = "rebuilds dense LR runtime tables and caches from static KLT4 parts")]
    pub(crate) fn from_static_parts(
        table: Arc<LrTable>,
        skip_dfas: Vec<(TokenDfa, String, String, bool)>,
        active_tok_dfas: Vec<(u16, TokenDfa)>,
        prod_meta: Vec<GrammarProdMeta>,
        merge_hazards: BTreeSet<String>,
        chain_terms: Option<Vec<Vec<u16>>>,
    ) -> Arc<Self> {
        let num_states = table.actions.len();
        let num_terms = table.cfg.terms.len();
        let num_nonterms = table.cfg.nonterms.len();
        let (actions, gotos) = build_dense_lr_tables(&table, num_states, num_terms, num_nonterms);

        let has_implicit_ws_skip = skip_dfas.is_empty();
        let mut has_ws_skip = false;
        let mut ws_skips = Vec::new();
        let mut comment_skips = Vec::new();
        let mut comment_start_bytes = [false; 256];
        for (dfa, name, scope, is_block_hint) in skip_dfas {
            let fast = FastDfa::from_token_dfa(&dfa);
            if dfa_accepts_only_ws(&fast) {
                if ws_fast_path_is_sound(&fast) {
                    has_ws_skip = true;
                }
                ws_skips.push(fast);
            } else {
                let is_block = is_block_hint
                    || scope == "block_comment"
                    || name.to_ascii_lowercase().contains("block")
                    || fast.accepts_interior_newline();
                for (b, flag) in fast.start_bytes.iter().enumerate() {
                    if *flag {
                        comment_start_bytes[b] = true;
                    }
                }
                comment_skips.push(SkipCommentDfa {
                    dfa: fast,
                    is_block,
                });
            }
        }
        if comment_start_bytes[usize::from(b' ')]
            || comment_start_bytes[usize::from(b'\t')]
            || comment_start_bytes[usize::from(b'\r')]
            || comment_start_bytes[usize::from(b'\n')]
        {
            has_ws_skip = false;
        }

        let tok_dfas: Vec<CompiledTokDfa> = active_tok_dfas
            .into_iter()
            .map(|(tid, dfa)| CompiledTokDfa {
                tid,
                dfa: FastDfa::from_token_dfa(&dfa),
            })
            .collect();
        let LexTables {
            lex_classes,
            lex_class,
            chain_class,
            chain_widens,
            universal_class,
        } = build_per_state_lex_tables(&table, &tok_dfas, num_states, chain_terms);
        let token_val_kinds = table
            .cfg
            .terms
            .iter()
            .map(|t| match t {
                CfgTerm::Eof => TokenValKind::Eof,
                _ => TokenValKind::Str,
            })
            .collect();
        let hazard_start_bytes = build_hazard_start_bytes(&merge_hazards);
        let tok_start_bytes = build_tok_start_bytes(&tok_dfas);
        let sync_terms = build_sync_terms(&table);
        let prod_meta = Arc::new(prod_meta);
        let (resolved_conflict_keys, resolved_conflict_map) =
            build_resolved_conflict_index(&table, &prod_meta);
        let state_error_nt = build_state_error_nt(&table);
        let comment_overlaps_ws = build_comment_overlaps_ws(&ws_skips, &comment_skips);
        let single_byte_valid_in_grammar = build_single_byte_valid(&table, &tok_dfas);
        let non_accepting_prefix_allowed =
            compute_non_accepting_prefix_tokens(&table, &tok_dfas, &comment_skips);
        let formable_merge_hazards_set =
            compute_formable_merge_hazards(&table, &tok_dfas, &merge_hazards);

        Arc::new(Self {
            table,
            num_terms,
            num_nonterms,
            actions,
            gotos,
            lex_classes,
            tok_dfas,
            lex_class,
            chain_class,
            chain_widens,
            universal_class,
            has_implicit_ws_skip,
            has_ws_skip,
            ws_skips,
            comment_skips,
            comment_start_bytes,
            token_val_kinds,
            prod_meta,
            merge_hazards,
            hazard_start_bytes,
            tok_start_bytes,
            sync_terms,
            resolved_conflict_keys,
            resolved_conflict_map,
            state_error_nt,
            comment_overlaps_ws,
            single_byte_valid_in_grammar,
            non_accepting_prefix_allowed,
            formable_merge_hazards_set,
        })
    }

    /// Exact lexer-backed maximal-munch merge oracle (`FMT-25` Law 2): checks whether emitting
    /// Sound Pass-0 static merge-freedom matrix (`stride * stride`, indexed by `prev_tid * stride + next_tid`).
    ///
    /// A `true` cell mathematically guarantees [`Self::tokens_merge_under_lexer`] returns `false`
    /// for EVERY `(prev, next, next2, adjacent_raw)` realizing `(prev_tid, next_tid)` under this
    /// grammar's compiled lexical/comment/hazard tables, letting Pass 2 return `false` in 1 L1 load.
    #[must_use]
    #[expect(clippy::too_many_lines, reason = "Pass-0 static merge-safety matrix prover over Lit/Tok pairs")]
    pub(crate) fn build_pair_merge_safe_matrix(&self) -> Vec<bool> {
        struct TokMergeInfo {
            is_ascii: bool,
            overlaps_comment_start: bool,
            byte_in_any_matching_dfa: [bool; 256],
        }
        let terms = &self.table.cfg.terms;
        let stride = terms.len();
        let mut safe = vec![false; stride.saturating_mul(stride)];
        if stride == 0 {
            return safe;
        }
        let is_ascii_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';

        // 1. Any byte appearing at index >= 1 of ANY merge hazard.
        let mut hazard_tail_bytes = [false; 256];
        for h in &self.merge_hazards {
            for &b in h.as_bytes().iter().skip(1) {
                hazard_tail_bytes[usize::from(b)] = true;
            }
        }

        // 2. Per-Tok-DFA conservative reachability info.
        let tok_active_bytes: Vec<[bool; 256]> = self
            .tok_dfas
            .iter()
            .map(|td| td.dfa.active_bytes())
            .collect();
        let mut tok_info_by_tid: Vec<Option<TokMergeInfo>> = (0..stride).map(|_| None).collect();
        for td in &self.tok_dfas {
            let tid = usize::from(td.tid);
            if tid >= stride {
                continue;
            }
            let is_ascii = td.dfa.is_ascii_only();
            let overlaps_comment_start = (0..256)
                .any(|b| td.dfa.start_bytes[b] && self.comment_start_bytes[b]);
            let mut byte_in_any_matching_dfa = [false; 256];
            for (other_idx, other) in self.tok_dfas.iter().enumerate() {
                let shares_start = (0..256)
                    .any(|b| td.dfa.start_bytes[b] && other.dfa.start_bytes[b]);
                if shares_start {
                    let ab = &tok_active_bytes[other_idx];
                    for b in 0..256 {
                        if ab[b] {
                            byte_in_any_matching_dfa[b] = true;
                        }
                    }
                }
            }
            tok_info_by_tid[tid] = Some(TokMergeInfo {
                is_ascii,
                overlaps_comment_start,
                byte_in_any_matching_dfa,
            });
        }

        for p in 0..stride {
            let row = p * stride;
            match &terms[p] {
                CfgTerm::Lit(ps) if !ps.is_empty() && ps.is_ascii() => {
                    let pb = ps.as_bytes();
                    let pb0 = usize::from(pb[0]);
                    let pbl = pb[pb.len() - 1];
                    let p_hazard_or_comment_or_tok = self.hazard_start_bytes[pb0]
                        || self.hazard_start_bytes[usize::from(pbl)]
                        || self.comment_start_bytes[pb0]
                        || self.tok_start_bytes[pb0];
                    if p_hazard_or_comment_or_tok {
                        continue;
                    }
                    let p_ends_word = is_ascii_word(pbl);
                    for n in 0..stride {
                        match &terms[n] {
                            CfgTerm::Lit(ns) if !ns.is_empty() && ns.is_ascii() => {
                                let nb0 = ns.as_bytes()[0];
                                if !(p_ends_word && is_ascii_word(nb0)) {
                                    safe[row + n] = true;
                                }
                            }
                            CfgTerm::Tok(_) if !p_ends_word => {
                                safe[row + n] = true;
                            }
                            _ => {}
                        }
                    }
                }
                CfgTerm::Tok(_) => {
                    let Some(info) = tok_info_by_tid[p].as_ref() else {
                        continue;
                    };
                    if !info.is_ascii || info.overlaps_comment_start {
                        continue;
                    }
                    for n in 0..stride {
                        if let CfgTerm::Lit(ns) = &terms[n]
                            && !ns.is_empty()
                            && ns.is_ascii()
                        {
                            let nb0 = ns.as_bytes()[0];
                            if !is_ascii_word(nb0)
                                && !hazard_tail_bytes[usize::from(nb0)]
                                && !info.byte_in_any_matching_dfa[usize::from(nb0)]
                            {
                                safe[row + n] = true;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        safe
    }

    /// `prev` and `next` with zero spaces (optionally followed by `next2`) would merge into a
    /// different literal, regex `Tok` (e.g. `1` + `.` + `0` -> `FloatLit` `1.0`), Unicode word,
    /// or comment opener (`//`, `/*`, `(*`, `{-`, `--`, ...).
    #[inline]
    #[must_use]
    #[expect(clippy::too_many_lines, reason = "exact 3-stage lexer merge check (word, hazard, comment, single-pass Tok DFA)")]
    pub(crate) fn tokens_merge_under_lexer(
        &self,
        prev: &str,
        next: &str,
        next2: Option<&str>,
    ) -> bool {
        let p_bytes = prev.as_bytes();
        let n_bytes = next.as_bytes();
        if p_bytes.is_empty() || n_bytes.is_empty() {
            return false;
        }
        let pl = p_bytes[p_bytes.len() - 1];
        let nf = n_bytes[0];
        if pl.is_ascii() && nf.is_ascii() {
            let is_ascii_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
            if is_ascii_word(pl) && is_ascii_word(nf) {
                return true;
            }
        } else if let (Some(pc), Some(nc)) = (prev.chars().last(), next.chars().next())
            && (pc.is_alphanumeric() || pc == '_')
            && (nc.is_alphanumeric() || nc == '_')
        {
            return true;
        }

        let first_b = usize::from(p_bytes[0]);
        let check_hazard =
            self.hazard_start_bytes[first_b] || self.hazard_start_bytes[usize::from(pl)];
        let check_comment = self.comment_start_bytes[first_b];
        let check_tok = self.tok_start_bytes[first_b];
        if !check_hazard && !check_comment && !check_tok {
            return false;
        }

        let p_len = p_bytes.len();
        let n_len = n_bytes.len();
        let third_bytes = next2.filter(|s| !s.is_empty()).map(str::as_bytes);

        // 1. Multi-char literal merge hazards (2-token AND 3-token like `<` + `-` + `>` -> `<->`,
        //    guarded by 1-byte `hazard_start_bytes` prefilter).
        if check_hazard {
            let mut stack = [0u8; 48];
            if p_len + n_len <= stack.len() {
                stack[..p_len].copy_from_slice(p_bytes);
                stack[p_len..p_len + n_len].copy_from_slice(n_bytes);
                if let Ok(s) = std::str::from_utf8(&stack[..p_len + n_len])
                    && self.merge_hazards.contains(s)
                {
                    return true;
                }
                if let Some(tb) = third_bytes
                    && p_len + n_len + tb.len() <= stack.len()
                {
                    stack[p_len + n_len..p_len + n_len + tb.len()].copy_from_slice(tb);
                    if let Ok(s3) = std::str::from_utf8(&stack[..p_len + n_len + tb.len()])
                        && self.merge_hazards.contains(s3)
                    {
                        return true;
                    }
                }
            } else {
                let joined_owned = format!("{prev}{next}");
                if self.merge_hazards.contains(joined_owned.as_str()) {
                    return true;
                }
                if let Some(n2) = next2.filter(|s| !s.is_empty()) {
                    let joined3 = format!("{prev}{next}{n2}");
                    if self.merge_hazards.contains(joined3.as_str()) {
                        return true;
                    }
                }
            }
            let pair = [pl, nf];
            if let Ok(s) = std::str::from_utf8(&pair)
                && self.merge_hazards.contains(s)
            {
                return true;
            }
        }

        // 2. Exact comment-opener check against the grammar's own compiled `comment_skips` DFAs
        //    (covers both 2-token and 3-token openers like `/*`, `(*`, `{-`, `<!--`).
        if check_comment && self.comment_opens_across(p_bytes, n_bytes, third_bytes) {
            return true;
        }

        // 3. Single-pass zero-copy regex `Tok` DFA merge check (handles both 2-token and 3-token
        //    merges like `1` + `.` + `0` and `x.0` + `.` + `1` -> `FloatLit` regardless of
        //    whether `prev` & `next` were adjacent in raw source — `FMT-29c`).
        if check_tok {
            for td in &self.tok_dfas {
                if !td.dfa.start_bytes[first_b] {
                    continue;
                }
                let mut state = td.dfa.start;
                for &b in p_bytes {
                    state = td.dfa.trans[usize::from(state) * 256 + usize::from(b)];
                    if state == u16::MAX {
                        break;
                    }
                }
                if state == u16::MAX {
                    continue;
                }
                for &b in n_bytes {
                    state = td.dfa.trans[usize::from(state) * 256 + usize::from(b)];
                    if state == u16::MAX {
                        break;
                    }
                    if td.dfa.accept[usize::from(state)] {
                        return true;
                    }
                }
                if state != u16::MAX
                    && let Some(tb) = third_bytes
                {
                    for &b in tb {
                        state = td.dfa.trans[usize::from(state) * 256 + usize::from(b)];
                        if state == u16::MAX {
                            break;
                        }
                        if td.dfa.accept[usize::from(state)] {
                            return true;
                        }
                    }
                }
            }
        }

        // 4. Context-free maximal munch over every literal and token of the grammar: any
        //    candidate that extends `prev` into `next` (including partial overlaps such as `<` +
        //    `=>=` scanning `<=>`) is a merge. Only the length is compared, so a keyword/`Ident`
        //    tie at `prev`'s own extent is not a merge.
        if check_hazard || check_tok {
            return self.universal_scan_extends(prev, next, next2);
        }
        false
    }

    /// Returns `true` when scanning `prev ++ next (++ next2)` in [`Self::universal_class`] yields
    /// a token whose extent differs from `prev.len()`.
    fn universal_scan_extends(&self, prev: &str, next: &str, next2: Option<&str>) -> bool {
        let third = next2.filter(|s| !s.is_empty()).unwrap_or("");
        let total = prev.len() + next.len() + third.len();
        let mut stack = [0u8; 96];
        let joined_owned: String;
        let joined: &str = if total <= stack.len() {
            stack[..prev.len()].copy_from_slice(prev.as_bytes());
            stack[prev.len()..prev.len() + next.len()].copy_from_slice(next.as_bytes());
            stack[prev.len() + next.len()..total].copy_from_slice(third.as_bytes());
            let Ok(s) = std::str::from_utf8(&stack[..total]) else {
                return true;
            };
            s
        } else {
            joined_owned = format!("{prev}{next}{third}");
            joined_owned.as_str()
        };
        self.scan_token_in_class(self.universal_class, joined, 0)
            .is_some_and(|(_, end)| end != prev.len())
    }

    /// Returns `true` when gluing `p_bytes ++ n_bytes` (and optionally `++ third`) makes a
    /// `#[skip]` comment DFA consume past `p_bytes` from `p_bytes`' first byte, or leaves a live
    /// block-comment prefix open (`/*`, `(*`, `{-`, `<!--`).
    fn comment_opens_across(&self, p_bytes: &[u8], n_bytes: &[u8], third: Option<&[u8]>) -> bool {
        let p_len = p_bytes.len();
        let total2 = p_len + n_bytes.len();
        let total3 = total2 + third.map_or(0, <[u8]>::len);
        let mut stack = [0u8; 96];
        let mut heap: Vec<u8> = Vec::new();
        let buf: &mut [u8] = if total3 <= stack.len() {
            &mut stack[..total3]
        } else {
            heap.resize(total3, 0);
            heap.as_mut_slice()
        };
        buf[..p_len].copy_from_slice(p_bytes);
        buf[p_len..total2].copy_from_slice(n_bytes);
        if let Some(tb) = third {
            buf[total2..total3].copy_from_slice(tb);
        }
        let opens = |joined: &[u8]| {
            self.comment_skips.iter().any(|c| {
                c.dfa.longest_prefix(joined).is_some_and(|m| m > p_len)
                    || (c.is_block && c.dfa.is_live_prefix(joined))
            })
        };
        opens(&buf[..total2]) || (third.is_some() && opens(&buf[..total3]))
    }

    /// Exact chain-aware maximal-munch merge oracle (`FMT-32`).
    ///
    /// `prev` was shifted as terminal `prev_tid` in LR state `prev_state`, but before the shift it
    /// may have been scanned in any state of its non-consuming reduce chain. Gluing
    /// `prev ++ next (++ next2)` merges iff:
    /// - the two boundary characters are both word characters, or
    /// - a `#[skip]` comment opens at `prev`'s first byte, or
    /// - scanning in `chain_class[prev_state]` no longer returns exactly `(prev_tid, prev.len())`
    ///   at `prev`'s first byte.
    ///
    /// `chain_class[prev_state]` is a superset of the class of every state on any chain ending in
    /// `prev_state`, and the scanner's tie-break order is a fixed total order, so a `false` result
    /// means every chain state re-lexes the glued output identically.
    ///
    /// The result depends only on `(prev_state, prev_tid, prev, next, next2)` and never on the
    /// input spacing, so `List<Option<Int> >` and `List<Option<Int>>` decide identically.
    ///
    /// Falls back to the state-independent [`Self::tokens_merge_under_lexer`] when the state is
    /// unknown ([`ARENA_NO_LR_STATE`], including lex-switched tokens) or `prev` has no real
    /// terminal.
    #[must_use]
    pub(crate) fn tokens_merge_in_chain(
        &self,
        prev_state: u16,
        prev_tid: u16,
        prev: &str,
        next: &str,
        next2: Option<&str>,
    ) -> bool {
        let state = usize::from(prev_state);
        if prev_state == ARENA_NO_LR_STATE || state >= self.chain_class.len() {
            return self.tokens_merge_under_lexer(prev, next, next2);
        }
        self.tokens_merge_in_class(self.chain_class[state], prev_tid, prev, next, next2)
    }

    fn tokens_merge_in_class(
        &self,
        class: u32,
        prev_tid: u16,
        prev: &str,
        next: &str,
        next2: Option<&str>,
    ) -> bool {
        if prev_tid == u16::MAX || usize::from(prev_tid) >= self.num_terms {
            return self.tokens_merge_under_lexer(prev, next, next2);
        }
        let (Some(pc), Some(nc)) = (prev.chars().last(), next.chars().next()) else {
            return false;
        };
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        if is_word(pc) && is_word(nc) {
            return true;
        }
        let third = next2.filter(|s| !s.is_empty());
        let p_bytes = prev.as_bytes();
        if self.comment_start_bytes[usize::from(p_bytes[0])]
            && self.comment_opens_across(p_bytes, next.as_bytes(), third.map(str::as_bytes))
        {
            return true;
        }
        let total = prev.len() + next.len() + third.map_or(0, str::len);
        let mut stack = [0u8; 96];
        let joined_owned: String;
        let joined: &str = if total <= stack.len() {
            stack[..prev.len()].copy_from_slice(p_bytes);
            stack[prev.len()..prev.len() + next.len()].copy_from_slice(next.as_bytes());
            if let Some(n2) = third {
                stack[prev.len() + next.len()..total].copy_from_slice(n2.as_bytes());
            }
            let Ok(s) = std::str::from_utf8(&stack[..total]) else {
                return true;
            };
            s
        } else {
            joined_owned = format!("{prev}{next}{}", third.unwrap_or(""));
            joined_owned.as_str()
        };
        self.scan_token_in_class(class, joined, 0) != Some((usize::from(prev_tid), prev.len()))
    }

    /// Returns the resolved precedence/associativity conflict key triggered by `(state, tid)`, if any.
    #[inline]
    pub(crate) fn resolved_conflict_at(&self, state: usize, tid: usize) -> Option<&str> {
        if self.resolved_conflict_map.is_empty() {
            return None;
        }
        let s = u32::try_from(state).ok()?;
        let t = u16::try_from(tid).ok()?;
        let &idx = self.resolved_conflict_map.get(&(s, t))?;
        self.resolved_conflict_keys
            .get(idx)
            .map(|(k, _)| k.as_str())
    }

    /// Returns all positive precedence/associativity conflict keys (excluding `NonAssocReject`,
    /// which requires syntax-error refusal cases rather than valid parses).
    #[must_use]
    pub(crate) fn positive_resolved_conflict_keys(&self) -> Vec<String> {
        self.resolved_conflict_keys
            .iter()
            .filter(|(_, kind)| *kind != ResolvedConflictKind::NonAssocReject)
            .map(|(k, _)| k.clone())
            .collect()
    }

    /// Synthesizes shortest concrete token-sequence skeletons via BFS over the compiled LALR(1)
    /// automaton reaching each requested positive resolved conflict key.
    ///
    /// Returns `conflict_key -> "<prefix tokens> · <lookahead>"` so `--next` gives agents
    /// concrete syntactic recipes rather than opaque LR state numbers.
    #[must_use]
    #[expect(clippy::too_many_lines, reason = "computes shortest NT expansions, LR BFS state prefixes, and conflict skeletons")]
    pub(crate) fn synthesize_lr_conflict_skeletons(
        &self,
        wanted_keys: &BTreeSet<String>,
    ) -> BTreeMap<String, String> {
        use std::collections::VecDeque;

        if wanted_keys.is_empty() || self.resolved_conflict_map.is_empty() {
            return BTreeMap::new();
        }
        let cfg = &self.table.cfg;
        let num_nts = cfg.nonterms.len();
        let num_states = self.table.actions.len();

        let fmt_term = |tid: usize| -> String {
            match cfg.terms.get(tid) {
                Some(CfgTerm::Lit(s)) => s.clone(),
                Some(CfgTerm::Tok(name)) => format!("<{name}>"),
                Some(CfgTerm::Eof) | None => "$".to_owned(),
            }
        };

        // 1. Shortest readable terminal expansion per nonterminal (Bellman-Ford fixpoint).
        //    Penalize literal `"$"` slightly so `<Ident>` / `<IntLit>` win over `"$"` when tied!
        let seq_cost = |toks: &[String]| -> usize {
            toks.len() * 10
                + toks
                    .iter()
                    .filter(|t| t.as_str() == "$" || t.as_str() == "_")
                    .count()
                    * 5
        };
        let mut min_nt: Vec<Option<Vec<String>>> = vec![None; num_nts];
        for _ in 0..num_nts.clamp(1, 32) {
            let mut changed = false;
            for prod in &cfg.prods {
                let mut seq = Vec::new();
                let mut possible = true;
                for sym in &prod.rhs {
                    match *sym {
                        CfgSym::Term(t) => seq.push(fmt_term(t)),
                        CfgSym::NonTerm(nt) => {
                            if let Some(sub) = min_nt.get(nt).and_then(Option::as_ref) {
                                seq.extend(sub.iter().cloned());
                            } else {
                                possible = false;
                                break;
                            }
                        }
                    }
                    if seq.len() > 24 {
                        possible = false;
                        break;
                    }
                }
                if possible {
                    let better = min_nt[prod.lhs]
                        .as_ref()
                        .is_none_or(|cur| seq_cost(&seq) < seq_cost(cur));
                    if better {
                        min_nt[prod.lhs] = Some(seq);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // 2. BFS from LR state 0 over shift & goto edges to find shortest prefix per state.
        let mut prefix: Vec<Option<Vec<String>>> = vec![None; num_states];
        let mut queue: VecDeque<usize> = VecDeque::new();
        if num_states > 0 {
            prefix[0] = Some(Vec::new());
            queue.push_back(0);
        }
        while let Some(st) = queue.pop_front() {
            let Some(cur_path) = prefix[st].clone() else {
                continue;
            };
            if cur_path.len() >= 18 {
                continue;
            }
            // Shift edges (cost +1 token)
            for tid in 0..self.num_terms {
                if let PackedAction::Shift(next_st) = self.action(st, tid) {
                    let ns = next_st as usize;
                    if ns < num_states && prefix[ns].is_none() {
                        let mut np = cur_path.clone();
                        np.push(fmt_term(tid));
                        prefix[ns] = Some(np);
                        queue.push_back(ns);
                    }
                }
            }
            // Goto edges (expanding NT via shortest concrete terminal sequence)
            for nt in 0..self.num_nonterms {
                if let Some(ns) = self.goto(st, nt)
                    && ns < num_states
                    && prefix[ns].is_none()
                    && let Some(nt_toks) = min_nt.get(nt).and_then(Option::as_ref)
                    && cur_path.len() + nt_toks.len() <= 20
                {
                    let mut np = cur_path.clone();
                    np.extend(nt_toks.iter().cloned());
                    prefix[ns] = Some(np);
                    queue.push_back(ns);
                }
            }
        }

        // 3. Map each requested conflict key to its shortest reachable `(prefix · lookahead)`.
        let mut out: BTreeMap<String, String> = BTreeMap::new();
        for (&(st_u32, tid_u16), &kidx) in &self.resolved_conflict_map {
            let Some((key, kind)) = self.resolved_conflict_keys.get(kidx) else {
                continue;
            };
            if *kind == ResolvedConflictKind::NonAssocReject || !wanted_keys.contains(key) {
                continue;
            }
            let st = st_u32 as usize;
            let Some(pref) = prefix.get(st).and_then(Option::as_ref) else {
                continue;
            };
            let look = fmt_term(usize::from(tid_u16));
            let rendered = if pref.is_empty() {
                format!("· {look}")
            } else {
                format!("{} · {look}", pref.join(" "))
            };
            let replace = out
                .get(key)
                .is_none_or(|existing| rendered.len() < existing.len());
            if replace {
                out.insert(key.clone(), rendered);
            }
        }
        out
    }

    /// Returns the exact set of user nonterminal classes reachable from `state_error_nt`
    /// across LALR(1) states that can actually observe a syntax/lex error (`state 0`, any
    /// shift-entered state, or any GOTO-entered state lacking an action for a lookahead on
    /// which an entering reduction can fire).
    #[must_use]
    pub(crate) fn reachable_lr_error_nt_classes(&self) -> Vec<String> {
        let num_states = self.table.actions.len();
        let mut can_error = shift_entered_states(&self.table);
        for (prod_idx, prod) in self.table.cfg.prods.iter().enumerate() {
            for (s_start, gotos) in self.table.gotos.iter().enumerate() {
                let Some(&target) = gotos.get(&prod.lhs) else {
                    continue;
                };
                if target >= num_states || can_error[target] {
                    continue;
                }
                let mut cur = s_start;
                let mut reached = true;
                for sym in &prod.rhs {
                    let next = match *sym {
                        CfgSym::Term(t) => match self.table.actions[cur].get(&t) {
                            Some(&LrAction::Shift(ns)) => Some(ns),
                            _ => None,
                        },
                        CfgSym::NonTerm(nt) => self.table.gotos[cur].get(&nt).copied(),
                    };
                    if let Some(ns) = next
                        && ns < num_states
                    {
                        cur = ns;
                    } else {
                        reached = false;
                        break;
                    }
                }
                if reached
                    && self.table.actions[cur].iter().any(|(&la, act)| {
                        *act == LrAction::Reduce(prod_idx)
                            && !self.table.actions[target].contains_key(&la)
                            && term_not_subsumed_by_row(self, la, target)
                    })
                {
                    can_error[target] = true;
                }
            }
        }
        let mut out = BTreeSet::new();
        for (st, nt) in self.state_error_nt.iter().enumerate() {
            if !nt.is_empty() && can_error.get(st).copied().unwrap_or(false) {
                out.insert(nt.clone());
            }
        }
        out.into_iter().collect()
    }

    /// Maps a raw `NonAssocReject` conflict key (`lr_conflict::<Op>::lit:<tok>::non_assoc`)
    /// to its linear `O(k)` per-operator equivalence class (`<Op>`), avoiding `O(k²)` blowup
    /// across operators sharing the same `non_assoc` precedence level.
    fn non_assoc_operator_class(raw_key: &str) -> &str {
        let stripped = raw_key.strip_prefix("lr_conflict::").unwrap_or(raw_key);
        stripped
            .split_once("::lit:")
            .or_else(|| stripped.split_once("::tok:"))
            .map_or(stripped, |(op, _)| op)
    }

    /// Returns deduplicated `O(k)` per-operator `NonAssocReject` classes from live cells in the
    /// compiled LALR(1) table (negative associativity refusal obligations).
    #[must_use]
    pub(crate) fn non_assoc_conflict_keys(&self) -> Vec<String> {
        let mut out = BTreeSet::new();
        for &idx in self.resolved_conflict_map.values() {
            if let Some((k, kind)) = self.resolved_conflict_keys.get(idx)
                && *kind == ResolvedConflictKind::NonAssocReject
            {
                out.insert(Self::non_assoc_operator_class(k).to_owned());
            }
        }
        out.into_iter().collect()
    }

    /// Returns precomputed token/comment names whose DFA has a reachable live non-accepting
    /// prefix state that is NOT shadowed by a 1-byte valid token/literal in every LR state.
    #[must_use]
    pub(crate) fn non_accepting_prefix_tokens(&self) -> Vec<String> {
        self.non_accepting_prefix_allowed.iter().cloned().collect()
    }

    /// Classifies a lex failure at `(state, rest)` by returning ALL declared unshadowed comment
    /// or state-active token DFAs tied for the longest valid UTF-8 non-accepting prefix walk.
    /// Crediting all tied maximal-walk candidates guarantees that every unshadowed 1-scalar
    /// prefix emitted by [`compute_non_accepting_prefix_tokens`] is satisfiable without arbitrary
    /// declaration-order dominance.
    /// Comment skips additionally guard against misclassifying a 1-byte valid grammar character
    /// (e.g. stray `/`) as a multi-char comment opener (e.g. `/*`).
    #[must_use]
    pub(crate) fn classify_non_accepting_prefix(&self, state: usize, rest: &str) -> Vec<String> {
        let bytes = rest.as_bytes();
        if bytes.is_empty() {
            return Vec::new();
        }
        let first_is_valid_1byte = self.single_byte_valid_in_grammar[usize::from(bytes[0])];
        let non_accepting_walk = |dfa: &FastDfa, guard_1b: bool| -> usize {
            if dfa.accept.is_empty() {
                return 0;
            }
            let mut st = dfa.start;
            let mut walked = 0usize;
            let mut last_boundary_walked = 0usize;
            let mut last_boundary_accept = false;
            for &b in bytes {
                let next = dfa.trans[usize::from(st) * 256 + usize::from(b)];
                if next == u16::MAX {
                    break;
                }
                st = next;
                walked += 1;
                if rest.is_char_boundary(walked) {
                    last_boundary_walked = walked;
                    last_boundary_accept = dfa.accept[usize::from(st)];
                }
            }
            if last_boundary_walked > 0
                && !last_boundary_accept
                && !(guard_1b && last_boundary_walked == 1 && first_is_valid_1byte)
            {
                last_boundary_walked
            } else {
                0
            }
        };
        let mut best_w = 0usize;
        let mut best_names: Vec<String> = Vec::new();
        let mut record = |walked: usize, name: String| {
            if walked == 0 {
                return;
            }
            if walked > best_w {
                best_w = walked;
                best_names.clear();
                best_names.push(name);
            } else if walked == best_w {
                best_names.push(name);
            }
        };
        for (idx, cs) in self.comment_skips.iter().enumerate() {
            let cname = format!("comment_{idx}");
            if self.non_accepting_prefix_allowed.contains(&cname) {
                record(non_accepting_walk(&cs.dfa, true), cname);
            }
        }
        let active_row = self.table.actions.get(state);
        for tok in &self.tok_dfas {
            let tid = usize::from(tok.tid);
            if !active_row.is_some_and(|row| row.contains_key(&tid)) {
                continue;
            }
            if let Some(CfgTerm::Tok(name)) = self.table.cfg.terms.get(tid)
                && self.non_accepting_prefix_allowed.contains(name)
            {
                record(non_accepting_walk(&tok.dfa, false), name.clone());
            }
        }
        best_names
    }

    /// Derives deterministic lexer boundary obligation keys for grammar `gname`:
    /// - nullable non-skip token DFAs (`nullable_empty`)
    /// - comment skips overlapping leading ASCII whitespace (`ws_comment_overlap`)
    /// - formable multi-character merge hazards (`merge_hazard::<lit>`)
    #[must_use]
    pub(crate) fn lexer_boundary_keys(&self, gname: &str) -> Vec<String> {
        let mut out = Vec::new();
        for tok in &self.tok_dfas {
            if !tok.dfa.accept.is_empty()
                && tok.dfa.accept[usize::from(tok.dfa.start)]
                && let Some(CfgTerm::Tok(name)) = self.table.cfg.terms.get(usize::from(tok.tid))
            {
                out.push(format!("tok_boundary::{gname}::{name}::nullable_empty"));
            }
        }
        for (idx, &ov) in self.comment_overlaps_ws.iter().enumerate() {
            if ov {
                out.push(format!(
                    "tok_boundary::{gname}::comment_{idx}::ws_comment_overlap"
                ));
            }
        }
        for lit in &self.formable_merge_hazards_set {
            out.push(format!("tok_boundary::{gname}::merge_hazard::{lit}"));
        }
        out.sort();
        out.dedup();
        out
    }

    /// Returns the per-operator non-associativity class at `(state, tid)` if present.
    #[must_use]
    pub(crate) fn non_assoc_key_at(&self, state: usize, tid: usize) -> Option<&str> {
        let (s, t) = (u32::try_from(state).ok()?, u16::try_from(tid).ok()?);
        let &idx = self.resolved_conflict_map.get(&(s, t))?;
        let (key, kind) = self.resolved_conflict_keys.get(idx)?;
        (*kind == ResolvedConflictKind::NonAssocReject)
            .then(|| Self::non_assoc_operator_class(key.as_str()))
    }

    #[inline]
    pub(crate) fn action(&self, state: usize, tid: usize) -> PackedAction {
        let raw = self
            .actions
            .get(state * self.num_terms + tid)
            .copied()
            .unwrap_or(ACT_ERROR);
        if raw == ACT_ERROR {
            PackedAction::Error
        } else if raw == ACT_ACCEPT {
            PackedAction::Accept
        } else if (raw & ACT_REDUCE_BIT) != 0 {
            PackedAction::Reduce(raw & !ACT_REDUCE_BIT)
        } else {
            PackedAction::Shift(raw - 2)
        }
    }

    #[inline]
    pub(crate) fn goto(&self, state: usize, lhs: usize) -> Option<usize> {
        let v = *self.gotos.get(state * self.num_nonterms + lhs)?;
        (v != u16::MAX).then_some(usize::from(v))
    }

    /// Zero-allocation fast trivia skipper honoring `g.tokens` `#[skip]` specs.
    #[inline]
    pub(crate) fn skip_trivia_fast(&self, src: &str, pos: usize) -> usize {
        self.skip_trivia_fast_flagged(src, pos).0
    }

    /// Skips trivia starting at `pos` and returns `(new_pos, had_non_ws)` so callers can take the
    /// pure-whitespace arena fast path when no comment token was matched.
    #[inline]
    pub(crate) fn skip_trivia_fast_flagged(&self, src: &str, mut pos: usize) -> (usize, bool) {
        let bytes = src.as_bytes();
        let len = bytes.len();
        let mut had_non_ws = false;
        loop {
            if pos >= len {
                return (pos, had_non_ws);
            }
            let b = bytes[pos];
            // Single-source-of-truth DFA skip step shared with `push_raw_trivia_items_arena`.
            match self.next_skip_dfa_step(src, bytes, pos, len, true) {
                SkipDfaStep::Comment { len: cm, .. } => {
                    had_non_ws = true;
                    pos += cm;
                    continue;
                }
                SkipDfaStep::Ws { len: wm } => {
                    pos += wm;
                    continue;
                }
                SkipDfaStep::None => {}
            }
            // Zero-skip implicit ASCII whitespace (matches `u8::is_ascii_whitespace` in CoreEval/Native/Lean, including `\x0c`).
            if self.has_implicit_ws_skip && b.is_ascii_whitespace() {
                pos += 1;
                while pos < len
                    && bytes[pos].is_ascii_whitespace()
                    && !self.comment_start_bytes[usize::from(bytes[pos])]
                {
                    pos += 1;
                }
                continue;
            }
            // Fast path for ASCII whitespace when the grammar declares a sound `[ \t\r\n]+`-compatible skip token.
            if self.has_ws_skip && matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                pos += 1;
                while pos < len
                    && matches!(bytes[pos], b' ' | b'\t' | b'\r' | b'\n')
                    && !self.comment_start_bytes[usize::from(bytes[pos])]
                {
                    pos += 1;
                }
                continue;
            }
            return (pos, had_non_ws);
        }
    }

    /// Scans the next token starting at already-skipped offset `tok_start` in LR `state`.
    /// Returns `(tid, tok_end)` with zero heap allocations.
    #[inline]
    pub(crate) fn scan_token_at(
        &self,
        state: usize,
        src: &str,
        tok_start: usize,
    ) -> Option<(usize, usize)> {
        self.scan_token_in_class(self.lex_class[state], src, tok_start)
    }

    /// Scans the next token at `tok_start` in interned lex class `class` (an index into
    /// `lex_classes`, such as `lex_class[s]`, `chain_class[s]`, or `universal_class`).
    #[inline]
    pub(crate) fn scan_token_in_class(
        &self,
        class: u32,
        src: &str,
        tok_start: usize,
    ) -> Option<(usize, usize)> {
        if tok_start >= src.len() {
            return Some((0usize, tok_start));
        }
        let rest_bytes = &src.as_bytes()[tok_start..];
        let first = rest_bytes[0];

        let cls_tbl = &self.lex_classes[class as usize];

        // 1. Longest valid active literal starting with `first` (`O(1)` first-byte bucket!).
        let mut best_lit: Option<(usize, usize)> = None;
        if first < 128 {
            let (b_start, b_len) = cls_tbl.lit_buckets[usize::from(first)];
            if b_len > 0 {
                let slice = &cls_tbl.lits[usize::from(b_start)..usize::from(b_start + b_len)];
                for sl in slice {
                    let lit_bytes = sl.as_bytes();
                    if rest_bytes.len() < lit_bytes.len()
                        || &rest_bytes[..lit_bytes.len()] != lit_bytes
                    {
                        continue;
                    }
                    if sl.ends_word
                        && rest_bytes
                            .get(lit_bytes.len())
                            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
                    {
                        continue;
                    }
                    best_lit = Some((usize::from(sl.tid), lit_bytes.len()));
                    break;
                }
            }
        } else {
            for sl in &cls_tbl.lits {
                let lit_bytes = sl.as_bytes();
                if lit_bytes.first().copied() != Some(first)
                    || rest_bytes.len() < lit_bytes.len()
                    || &rest_bytes[..lit_bytes.len()] != lit_bytes
                {
                    continue;
                }
                if sl.ends_word
                    && rest_bytes
                        .get(lit_bytes.len())
                        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
                {
                    continue;
                }
                best_lit = Some((usize::from(sl.tid), lit_bytes.len()));
                break;
            }
        }

        // 2. Longest valid active lexical token class accepting `first` (`O(1)` bitmask!).
        let mut best_tok: Option<(usize, usize)> = None;
        let mut mask = cls_tbl.tok_mask_by_byte[usize::from(first)];
        while mask != 0 {
            let tok_idx = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let td = &self.tok_dfas[tok_idx];
            if let Some(len) = td.dfa.longest_prefix(rest_bytes)
                && best_tok.is_none_or(|(_, bl)| len > bl)
                && src
                    .get(tok_start..tok_start + len)
                    .is_some_and(|tok_s| self.token_val_is_valid(usize::from(td.tid), tok_s))
            {
                best_tok = Some((usize::from(td.tid), len));
            }
        }
        for &tok_idx in &cls_tbl.extra_toks {
            let td = &self.tok_dfas[usize::from(tok_idx)];
            if let Some(len) = td.dfa.longest_prefix(rest_bytes)
                && best_tok.is_none_or(|(_, bl)| len > bl)
                && src
                    .get(tok_start..tok_start + len)
                    .is_some_and(|tok_s| self.token_val_is_valid(usize::from(td.tid), tok_s))
            {
                best_tok = Some((usize::from(td.tid), len));
            }
        }

        // 3. Maximal munch within `valid_terms(state)` with Van Wyk keyword priority on ties.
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
        Some((chosen_tid, tok_start + chosen_len))
    }

    /// Skips trivia from `pos` and scans the next token in `state`.
    /// Returns `(tid, tok_start, tok_end)` with zero heap allocations.
    #[inline]
    pub(crate) fn scan_next_token_fast(
        &self,
        state: usize,
        src: &str,
        pos: usize,
    ) -> Option<(usize, usize, usize)> {
        let tok_start = self.skip_trivia_fast(src, pos);
        let (tid, tok_end) = self.scan_token_at(state, src, tok_start)?;
        Some((tid, tok_start, tok_end))
    }

    /// Converts a scanned token slice into a [`Val`] for AST reduction.
    #[inline]
    pub(crate) fn token_val(&self, tid: usize, text: &str) -> Option<Val> {
        match self.token_val_kinds.get(tid)? {
            TokenValKind::Eof => Some(Val::Unit),
            TokenValKind::Str => Some(Val::Str(text.to_owned())),
            TokenValKind::Bool => match text {
                "true" => Some(Val::Bool(true)),
                "false" => Some(Val::Bool(false)),
                _ => None,
            },
            TokenValKind::Int(ty) => parse_int_token_for_type(ty, text),
        }
    }

    /// Zero-allocation typed-token range validator matching `CoreEval`, `Native`, and `Lean`
    /// (`U8`..`U256`, `I64`, `Int`, `Bool`).
    #[inline]
    pub(crate) fn token_val_is_valid(&self, tid: usize, text: &str) -> bool {
        match self.token_val_kinds.get(tid) {
            Some(TokenValKind::Int(ty)) => parse_int_token_for_type(ty, text).is_some(),
            Some(TokenValKind::Bool) => matches!(text, "true" | "false"),
            Some(TokenValKind::Eof | TokenValKind::Str) => true,
            None => false,
        }
    }

    /// Returns `true` when `src[pos..]` starts an unterminated `/*` block comment declared by a
    /// `#[skip]` block-comment DFA (matching `grammar_has_slash_star_block_comment`).
    #[inline]
    pub(crate) fn has_unterminated_block_comment_at(&self, src: &str, pos: usize) -> bool {
        let rest = &src.as_bytes()[pos.min(src.len())..];
        if !rest.starts_with(b"/*") {
            return false;
        }
        self.comment_skips.iter().any(|c| {
            c.dfa.longest_prefix(b"/* */") == Some(5)
                && c.dfa.longest_prefix(b" ").is_none()
                && c.dfa.longest_prefix(rest).is_none()
        })
    }

    /// Zero-allocation arena trivia emitter for leading-only gaps (e.g. file start `0..first_tok`).
    pub(crate) fn push_leading_trivia_arena(
        &self,
        src: &str,
        gap_start: usize,
        gap_end: usize,
        had_non_ws: bool,
        out: &mut Vec<ArenaTrivia>,
    ) -> ArenaTriviaSpan {
        let start_idx = u32::try_from(out.len()).unwrap_or(u32::MAX);
        if gap_start >= gap_end {
            return ArenaTriviaSpan {
                start: start_idx,
                len: 0,
                byte_start: u32::try_from(gap_start).unwrap_or(u32::MAX),
                byte_len: 0,
                flags: 0,
            };
        }
        self.push_raw_trivia_items_arena(src, gap_start, gap_end, had_non_ws, out);
        let items = &out[start_idx as usize..];
        let flags = compute_leading_trivia_flags(src, items);
        ArenaTriviaSpan {
            start: start_idx,
            len: trivia_count_u32(items.len()),
            byte_start: u32::try_from(gap_start).unwrap_or(u32::MAX),
            byte_len: u32::try_from(gap_end - gap_start).unwrap_or(u32::MAX),
            flags,
        }
    }

    /// Zero-allocation Roslyn gap partitioner pushing `ArenaTrivia` directly into `out`.
    /// Returns `(prev_trailing, next_leading)` with precomputed token bitflags.
    pub(crate) fn push_roslyn_gap_arena(
        &self,
        src: &str,
        gap_start: usize,
        gap_end: usize,
        had_non_ws: bool,
        out: &mut Vec<ArenaTrivia>,
    ) -> (ArenaTriviaSpan, ArenaTriviaSpan) {
        let trail_idx = u32::try_from(out.len()).unwrap_or(u32::MAX);
        if gap_start >= gap_end {
            let empty = ArenaTriviaSpan {
                start: trail_idx,
                len: 0,
                byte_start: u32::try_from(gap_start).unwrap_or(u32::MAX),
                byte_len: 0,
                flags: 0,
            };
            return (empty, empty);
        }

        // Fast path: 98% of inter-token gaps are pure ASCII whitespace / newlines!
        if !had_non_ws {
            return push_roslyn_ws_only_arena(src.as_bytes(), gap_start, gap_end, out);
        }

        self.push_raw_trivia_items_arena(src, gap_start, gap_end, true, out);
        let base = trail_idx as usize;
        let total = out.len() - base;
        let mut split = total;
        let mut trail_bytes = 0u32;
        let mut trail_flags = 0u8;
        for (rel, item) in out[base..].iter().enumerate() {
            trail_bytes += item.len;
            match item.kind {
                TriviaKind::Newline => {
                    trail_flags |= ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_TRAIL_NL;
                    split = rel + 1;
                    break;
                }
                TriviaKind::LineComment => {
                    trail_flags |= ARENA_FLAG_HAS_COMMENT
                        | ARENA_FLAG_HAS_LINE_COMMENT
                        | ARENA_FLAG_HAS_TRAIL_COMMENT;
                }
                TriviaKind::BlockComment => {
                    trail_flags |= ARENA_FLAG_HAS_COMMENT | ARENA_FLAG_HAS_TRAIL_COMMENT;
                    if item.text(src).contains('\n') {
                        trail_flags |= ARENA_FLAG_HAS_NEWLINE;
                    }
                }
                TriviaKind::Whitespace => {}
            }
        }
        let trail_span = ArenaTriviaSpan {
            start: trail_idx,
            len: trivia_count_u32(split),
            byte_start: u32::try_from(gap_start).unwrap_or(u32::MAX),
            byte_len: trail_bytes,
            flags: trail_flags,
        };
        let lead_base = base + split;
        let lead_items = &out[lead_base..];
        let lead_byte_start = gap_start + trail_bytes as usize;
        let lead_flags = compute_leading_trivia_flags(src, lead_items);
        let lead_span = ArenaTriviaSpan {
            start: u32::try_from(lead_base).unwrap_or(u32::MAX),
            len: trivia_count_u32(lead_items.len()),
            byte_start: u32::try_from(lead_byte_start).unwrap_or(u32::MAX),
            byte_len: u32::try_from(gap_end.saturating_sub(lead_byte_start)).unwrap_or(u32::MAX),
            flags: lead_flags,
        };
        (trail_span, lead_span)
    }

    fn push_raw_trivia_items_arena(
        &self,
        src: &str,
        gap_start: usize,
        gap_end: usize,
        had_non_ws: bool,
        out: &mut Vec<ArenaTrivia>,
    ) {
        let bytes = src.as_bytes();
        let mut i = gap_start;
        while i < gap_end {
            match self.next_skip_dfa_step(src, bytes, i, gap_end, had_non_ws) {
                SkipDfaStep::Comment { len: m, is_block } => {
                    let mut end = i + m;
                    if !is_block {
                        while end > i && matches!(bytes[end - 1], b'\n' | b'\r') {
                            end -= 1;
                        }
                    }
                    if end > i {
                        let kind = if is_block || bytes[i..end].contains(&b'\n') {
                            TriviaKind::BlockComment
                        } else {
                            TriviaKind::LineComment
                        };
                        out.push(ArenaTrivia {
                            kind,
                            start: u32::try_from(i).unwrap_or(u32::MAX),
                            len: u32::try_from(end - i).unwrap_or(u32::MAX),
                        });
                        i = end;
                        continue;
                    }
                }
                SkipDfaStep::Ws { len: wm } => {
                    let ws_end = (i + wm).min(gap_end);
                    push_ws_span_arena(bytes, i, ws_end, out);
                    i = ws_end;
                    continue;
                }
                SkipDfaStep::None => {}
            }
            let b = bytes[i];
            if b == b'\n' {
                out.push(ArenaTrivia {
                    kind: TriviaKind::Newline,
                    start: u32::try_from(i).unwrap_or(u32::MAX),
                    len: 1,
                });
                i += 1;
            } else if b == b'\r' {
                let len = if i + 1 < gap_end && bytes[i + 1] == b'\n' {
                    2
                } else {
                    1
                };
                out.push(ArenaTrivia {
                    kind: TriviaKind::Newline,
                    start: u32::try_from(i).unwrap_or(u32::MAX),
                    len,
                });
                i += len as usize;
            } else if matches!(b, b' ' | b'\t' | b'\x0b' | b'\x0c') {
                let start = i;
                i += 1;
                while i < gap_end
                    && matches!(bytes[i], b' ' | b'\t' | b'\x0b' | b'\x0c')
                    && !(had_non_ws && self.comment_start_bytes[usize::from(bytes[i])])
                {
                    i += 1;
                }
                out.push(ArenaTrivia {
                    kind: TriviaKind::Whitespace,
                    start: u32::try_from(start).unwrap_or(u32::MAX),
                    len: u32::try_from(i - start).unwrap_or(u32::MAX),
                });
            } else {
                // Zero-Drop Trivia Conservation fallback: preserve unrecognized trivia as LineComment.
                let start = i;
                i += 1;
                while i < gap_end && bytes[i] != b'\n' && bytes[i] != b'\r' {
                    i += 1;
                }
                out.push(ArenaTrivia {
                    kind: TriviaKind::LineComment,
                    start: u32::try_from(start).unwrap_or(u32::MAX),
                    len: u32::try_from(i - start).unwrap_or(u32::MAX),
                });
            }
        }
    }

    /// Single-source-of-truth DFA skip classification shared by `skip_trivia_fast_flagged` and
    /// `push_raw_trivia_items_arena`. Resolves longest-match between `comment_skips` and
    /// `ws_skips` while guaranteeing that a pure-ASCII-whitespace slice is NEVER classified as a
    /// comment (even when matched by a combined `#[skip] WsOrCmt = "[ \t]+(#[^\n]*)?"` DFA).
    #[inline]
    fn next_skip_dfa_step(
        &self,
        src: &str,
        bytes: &[u8],
        pos: usize,
        end: usize,
        try_comments: bool,
    ) -> SkipDfaStep {
        let b = bytes[pos];
        let check_comments = try_comments && self.comment_start_bytes[usize::from(b)];
        if !check_comments
            && (self.ws_skips.is_empty()
                || !matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'\x0b' | b'\x0c')
                || (self.has_ws_skip && matches!(b, b' ' | b'\t' | b'\r' | b'\n')))
        {
            return SkipDfaStep::None;
        }
        let mut comment_best: Option<(usize, bool)> = None;
        if check_comments {
            for c in &self.comment_skips {
                if let Some(m) = c.dfa.longest_prefix(&bytes[pos..end])
                    && src.is_char_boundary(pos + m)
                    && comment_best.is_none_or(|(bl, _)| m > bl)
                {
                    comment_best = Some((m, c.is_block));
                }
            }
        }
        let mut ws_matched = 0usize;
        for w in &self.ws_skips {
            if let Some(m) = w.longest_prefix(&bytes[pos..end])
                && m > ws_matched
                && src.is_char_boundary(pos + m)
            {
                ws_matched = m;
            }
        }
        if let Some((cm, is_block)) = comment_best
            && cm > 0
            && cm >= ws_matched
        {
            if bytes[pos..pos + cm].iter().all(u8::is_ascii_whitespace) {
                return SkipDfaStep::Ws { len: cm };
            }
            return SkipDfaStep::Comment { len: cm, is_block };
        }
        if ws_matched > 0 {
            return SkipDfaStep::Ws { len: ws_matched };
        }
        SkipDfaStep::None
    }

    /// Returns the minimal horizontal separator to emit before a trailing comment `comment_text`
    /// without causing a whitespace-overlapping `comment_skips` DFA (e.g. `" ?#[^\n]*"`) to
    /// absorb the separator into the comment token on re-parse.
    #[inline]
    pub(crate) fn comment_sep_before(&self, comment_text: &str) -> &'static str {
        if comment_text
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_whitespace)
        {
            return "";
        }
        if !self.comment_start_bytes[usize::from(b' ')] {
            return " ";
        }
        if !self.space_prefix_merges_into_comment(1, comment_text) {
            " "
        } else if !self.space_prefix_merges_into_comment(2, comment_text) {
            "  "
        } else {
            ""
        }
    }

    fn space_prefix_merges_into_comment(&self, spaces: usize, comment_text: &str) -> bool {
        let mut buf = Vec::with_capacity(spaces + comment_text.len());
        buf.resize(spaces, b' ');
        buf.extend_from_slice(comment_text.as_bytes());
        let Ok(buf_str) = std::str::from_utf8(&buf) else {
            return true;
        };
        match self.next_skip_dfa_step(buf_str, &buf, 0, buf.len(), true) {
            SkipDfaStep::Ws { len } => len < spaces,
            SkipDfaStep::Comment { .. } | SkipDfaStep::None => true,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SkipDfaStep {
    Comment { len: usize, is_block: bool },
    Ws { len: usize },
    None,
}

fn push_ws_span_arena(bytes: &[u8], start: usize, end: usize, out: &mut Vec<ArenaTrivia>) {
    let mut i = start;
    while i < end {
        let b = bytes[i];
        if b == b'\n' {
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len: 1,
            });
            i += 1;
        } else if b == b'\r' {
            let len = if i + 1 < end && bytes[i + 1] == b'\n' {
                2
            } else {
                1
            };
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len,
            });
            i += len as usize;
        } else {
            let run = i;
            i += 1;
            while i < end && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            out.push(ArenaTrivia {
                kind: TriviaKind::Whitespace,
                start: u32::try_from(run).unwrap_or(u32::MAX),
                len: u32::try_from(i - run).unwrap_or(u32::MAX),
            });
        }
    }
}

/// Trivia item count of one gap side; bounded by the gap's byte length, which already fits the
/// `u32` byte offsets the arena uses for every span.
#[inline]
fn trivia_count_u32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
fn compute_leading_trivia_flags(src: &str, items: &[ArenaTrivia]) -> u8 {
    let mut flags = 0u8;
    let mut saw_comment = false;
    for item in items {
        match item.kind {
            TriviaKind::Newline => {
                flags |= ARENA_FLAG_HAS_NEWLINE;
                if !saw_comment {
                    flags |= ARENA_FLAG_HAS_LEAD_BLANK;
                }
            }
            TriviaKind::LineComment => {
                saw_comment = true;
                flags |= ARENA_FLAG_HAS_COMMENT
                    | ARENA_FLAG_HAS_LINE_COMMENT
                    | ARENA_FLAG_HAS_LEAD_COMMENT;
            }
            TriviaKind::BlockComment => {
                saw_comment = true;
                flags |= ARENA_FLAG_HAS_COMMENT | ARENA_FLAG_HAS_LEAD_COMMENT;
                if item.text(src).contains('\n') {
                    flags |= ARENA_FLAG_HAS_NEWLINE;
                }
            }
            TriviaKind::Whitespace => {}
        }
    }
    flags
}

/// Ultra-fast pure-whitespace Roslyn gap splitter (zero DFA calls, zero allocations).
#[inline]
#[expect(clippy::too_many_lines, reason = "fast pure-whitespace Roslyn trivia splitter handling LF, CRLF, and bare CR")]
fn push_roslyn_ws_only_arena(
    bytes: &[u8],
    gap_start: usize,
    gap_end: usize,
    out: &mut Vec<ArenaTrivia>,
) -> (ArenaTriviaSpan, ArenaTriviaSpan) {
    let trail_idx = u32::try_from(out.len()).unwrap_or(u32::MAX);
    let mut i = gap_start;
    let mut trail_flags = 0u8;
    let mut saw_nl = false;

    while i < gap_end {
        let b = bytes[i];
        if b == b'\n' {
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len: 1,
            });
            i += 1;
            trail_flags |= ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_TRAIL_NL;
            saw_nl = true;
            break;
        } else if b == b'\r' {
            let nl_len = if i + 1 < gap_end && bytes[i + 1] == b'\n' {
                2
            } else {
                1
            };
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len: nl_len,
            });
            i += nl_len as usize;
            trail_flags |= ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_TRAIL_NL;
            saw_nl = true;
            break;
        }
        let start = i;
        i += 1;
        while i < gap_end && matches!(bytes[i], b' ' | b'\t' | b'\x0b' | b'\x0c') {
            i += 1;
        }
        out.push(ArenaTrivia {
            kind: TriviaKind::Whitespace,
            start: u32::try_from(start).unwrap_or(u32::MAX),
            len: u32::try_from(i - start).unwrap_or(u32::MAX),
        });
    }

    let trail_end_idx = out.len();
    let trail_span = ArenaTriviaSpan {
        start: trail_idx,
        len: trivia_count_u32(trail_end_idx - trail_idx as usize),
        byte_start: u32::try_from(gap_start).unwrap_or(u32::MAX),
        byte_len: u32::try_from(i - gap_start).unwrap_or(u32::MAX),
        flags: trail_flags,
    };

    if !saw_nl || i >= gap_end {
        let empty = ArenaTriviaSpan {
            start: u32::try_from(trail_end_idx).unwrap_or(u32::MAX),
            len: 0,
            byte_start: u32::try_from(i).unwrap_or(u32::MAX),
            byte_len: 0,
            flags: 0,
        };
        return (trail_span, empty);
    }

    let lead_byte_start = i;
    let lead_idx = u32::try_from(trail_end_idx).unwrap_or(u32::MAX);
    let mut lead_flags = 0u8;
    while i < gap_end {
        let b = bytes[i];
        if b == b'\n' {
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len: 1,
            });
            i += 1;
            lead_flags |= ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_LEAD_BLANK;
        } else if b == b'\r' {
            let nl_len = if i + 1 < gap_end && bytes[i + 1] == b'\n' {
                2
            } else {
                1
            };
            out.push(ArenaTrivia {
                kind: TriviaKind::Newline,
                start: u32::try_from(i).unwrap_or(u32::MAX),
                len: nl_len,
            });
            i += nl_len as usize;
            lead_flags |= ARENA_FLAG_HAS_NEWLINE | ARENA_FLAG_HAS_LEAD_BLANK;
        } else {
            let start = i;
            i += 1;
            while i < gap_end && matches!(bytes[i], b' ' | b'\t' | b'\x0b' | b'\x0c') {
                i += 1;
            }
            out.push(ArenaTrivia {
                kind: TriviaKind::Whitespace,
                start: u32::try_from(start).unwrap_or(u32::MAX),
                len: u32::try_from(i - start).unwrap_or(u32::MAX),
            });
        }
    }

    let lead_span = ArenaTriviaSpan {
        start: lead_idx,
        len: trivia_count_u32(out.len() - lead_idx as usize),
        byte_start: u32::try_from(lead_byte_start).unwrap_or(u32::MAX),
        byte_len: u32::try_from(gap_end - lead_byte_start).unwrap_or(u32::MAX),
        flags: lead_flags,
    };
    (trail_span, lead_span)
}

/// Zero-overhead lazy cache attached to [`CoreGrammar`] (`#[serde(skip)]`, ignored by `PartialEq`
/// and World-1 canonical hashing).
#[derive(Clone, Default)]
pub struct CoreGrammarCache {
    runtime: Arc<OnceLock<Arc<CompiledGrammarRuntime>>>,
    format_policy: Arc<OnceLock<Arc<CompiledFormatPolicy>>>,
    fmt_policy_hash: Arc<OnceLock<String>>,
    default_ggen: Arc<OnceLock<Arc<crate::lang::grammar_gen::GrammarGenCorpus>>>,
}

impl CoreGrammarCache {
    pub(crate) fn runtime(&self, g: &CoreGrammar) -> Arc<CompiledGrammarRuntime> {
        Arc::clone(
            self.runtime
                .get_or_init(|| CompiledGrammarRuntime::build(g)),
        )
    }

    pub(crate) fn format_policy(
        &self,
        g: &CoreGrammar,
        build: impl FnOnce(&CoreGrammar, &CompiledGrammarRuntime) -> CompiledFormatPolicy,
    ) -> Arc<CompiledFormatPolicy> {
        Arc::clone(self.format_policy.get_or_init(|| {
            let rt = self.runtime(g);
            Arc::new(build(g, &rt))
        }))
    }

    pub(crate) fn fmt_policy_hash(&self, compute: impl FnOnce() -> String) -> &str {
        self.fmt_policy_hash.get_or_init(compute).as_str()
    }

    pub(crate) fn default_ggen(
        &self,
        build: impl FnOnce() -> crate::lang::grammar_gen::GrammarGenCorpus,
    ) -> Arc<crate::lang::grammar_gen::GrammarGenCorpus> {
        Arc::clone(self.default_ggen.get_or_init(|| Arc::new(build())))
    }
}

impl fmt::Debug for CoreGrammarCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("CoreGrammarCache(..)")
    }
}

impl PartialEq for CoreGrammarCache {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for CoreGrammarCache {}

/// Returns the `NonAssocReject` conflict key at `(state, tid)` for `g`, if present.
#[must_use]
pub fn grammar_non_assoc_key_at(g: &CoreGrammar, state: usize, tid: usize) -> Option<String> {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return None;
    }
    let rt = g.runtime_cache.runtime(g);
    rt.non_assoc_key_at(state, tid).map(str::to_owned)
}

/// Classifies a lexer failure at `(state, rest)` into ALL token/comment names tied for the
/// longest valid UTF-8 non-accepting prefix walk (e.g. `"0x"`, `"/*"`, `"\"a"`).
#[must_use]
pub fn grammar_classify_lex_prefix(g: &CoreGrammar, state: usize, rest: &str) -> Vec<String> {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return Vec::new();
    }
    let rt = g.runtime_cache.runtime(g);
    rt.classify_non_accepting_prefix(state, rest)
}

/// Returns the precomputed 256-byte table marking every byte accepted as a 1-byte literal or
/// lexical token in `g` (shared with Native codegen for exact `lex_prefix` parity).
#[must_use]
pub fn grammar_single_byte_valid(g: &CoreGrammar) -> [bool; 256] {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return [false; 256];
    }
    g.runtime_cache.runtime(g).single_byte_valid_in_grammar
}

/// Maps an LR(1) state to its exact LR(0) kernel-item owner nonterminal equivalence class
/// for negative corpus obligations (`lr_error::<G>::<NT>`).
#[must_use]
pub fn grammar_lr_error_nt_class(g: &CoreGrammar, state: usize) -> Option<String> {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return None;
    }
    let rt = g.runtime_cache.runtime(g);
    rt.state_error_nt.get(state).cloned()
}

/// Detects whether a token stream step hit any formable merge hazard (`tok_boundary::<G>::merge_hazard::<lit>`).
#[must_use]
pub fn grammar_detect_merge_hazard_boundary(
    g: &CoreGrammar,
    prev_tok: &str,
    cur_tok: &str,
) -> Option<String> {
    if g.is_data_dependent() || g.scanner_machine().is_some() {
        return None;
    }
    let rt = g.runtime_cache.runtime(g);
    if rt.formable_merge_hazards_set.is_empty() {
        return None;
    }
    let total_len = prev_tok.len() + cur_tok.len();
    for lit in &rt.formable_merge_hazards_set {
        if lit.len() == total_len && lit.starts_with(prev_tok) && lit.ends_with(cur_tok) {
            return Some(format!("tok_boundary::{}::merge_hazard::{lit}", g.name));
        }
    }
    None
}

/// Returns exact `(token_idx, comment_idx, overlaps_ws)` tuples for every non-pure-whitespace
/// `#[skip]` token in `g`, reusing `CompiledGrammarRuntime::comment_overlaps_ws` as the single
/// source of truth shared with Native codegen.
#[must_use]
pub fn grammar_skip_comment_specs(g: &CoreGrammar) -> Vec<(usize, usize, bool)> {
    let rt = g.runtime_cache.runtime(g);
    let mut out = Vec::new();
    let mut comment_idx = 0usize;
    for (tok_idx, spec) in g.tokens.iter().enumerate() {
        if !spec.is_skip {
            continue;
        }
        let dfa_opt = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| compile_token_dfa(&spec.pattern).ok());
        let Some(dfa) = dfa_opt else {
            continue;
        };
        let fast = FastDfa::from_token_dfa(&dfa);
        if !dfa_accepts_only_ws(&fast) {
            let overlaps_ws = rt
                .comment_overlaps_ws
                .get(comment_idx)
                .copied()
                .unwrap_or(false);
            out.push((tok_idx, comment_idx, overlaps_ws));
            comment_idx += 1;
        }
    }
    out
}

/// Skips trivia starting at `start` in `src`, returning `Ok(after_trivia)` on success or
/// `Err(fail_pos)` at the exact byte offset where trivia skipping failed (e.g. unclosed `/*`).
///
/// # Errors
/// Returns the exact failing byte offset `Err(fail_pos)` on an unterminated block comment.
pub fn grammar_skip_trivia_offset(g: &CoreGrammar, src: &str, start: usize) -> Result<usize, usize> {
    crate::lang::grammar_lr::try_skip_grammar_trivia_for_grammar(g, src, start)
        .map_err(|crate::lang::grammar_lr::TriviaError::UnterminatedBlockComment { offset }| offset)
}

/// Scans an entire skipped trivia span step-by-step and returns all `ws_comment_overlap`
/// boundary keys hit anywhere inside `trivia` (including after newlines or earlier comments).
#[must_use]
pub fn grammar_detect_ws_comment_overlaps(g: &CoreGrammar, trivia: &str) -> Vec<String> {
    if trivia.is_empty() || g.is_data_dependent() || g.scanner_machine().is_some() {
        return Vec::new();
    }
    let rt = g.runtime_cache.runtime(g);
    if !rt.comment_overlaps_ws.iter().any(|&ov| ov) {
        return Vec::new();
    }
    let bytes = trivia.as_bytes();
    let mut pos = 0usize;
    let mut out = Vec::new();
    while pos < bytes.len() {
        let rest = &bytes[pos..];
        let mut best_ws = 0usize;
        for dfa in &rt.ws_skips {
            if let Some(n) = dfa.longest_prefix(rest)
                && n > best_ws
                && trivia.is_char_boundary(pos + n)
            {
                best_ws = n;
            }
        }
        let mut best_cn = 0usize;
        let mut best_cidxs: Vec<usize> = Vec::new();
        for (cidx, cs) in rt.comment_skips.iter().enumerate() {
            if let Some(n) = cs.dfa.longest_prefix(rest)
                && n > 0
                && trivia.is_char_boundary(pos + n)
            {
                if n > best_cn {
                    best_cn = n;
                    best_cidxs.clear();
                    best_cidxs.push(cidx);
                } else if n == best_cn {
                    best_cidxs.push(cidx);
                }
            }
        }
        if best_cn >= best_ws && best_cn > 0 {
            if best_ws > 0 && !rest[..best_cn].iter().all(u8::is_ascii_whitespace) {
                for cidx in best_cidxs {
                    if rt.comment_overlaps_ws.get(cidx).copied().unwrap_or(false) {
                        let key = format!(
                            "tok_boundary::{}::comment_{cidx}::ws_comment_overlap",
                            g.name
                        );
                        if !out.contains(&key) {
                            out.push(key);
                        }
                    }
                }
            }
            pos += best_cn;
        } else if best_ws > 0 {
            pos += best_ws;
        } else {
            break;
        }
    }
    out
}

fn build_dense_lr_tables(
    table: &LrTable,
    num_states: usize,
    num_terms: usize,
    num_nonterms: usize,
) -> (Vec<u32>, Vec<u16>) {
    let mut actions = vec![ACT_ERROR; num_states * num_terms];
    for (s, row) in table.actions.iter().enumerate() {
        let base = s * num_terms;
        for (&tid, &act) in row {
            actions[base + tid] = match act {
                LrAction::Shift(ns) => u32::try_from(ns).unwrap_or(0) + 2,
                LrAction::Reduce(pidx) => ACT_REDUCE_BIT | u32::try_from(pidx).unwrap_or(0),
                LrAction::Accept => ACT_ACCEPT,
                LrAction::NonAssocError => ACT_ERROR,
            };
        }
    }
    let mut gotos = vec![u16::MAX; num_states * num_nonterms];
    for (s, row) in table.gotos.iter().enumerate() {
        let base = s * num_nonterms;
        for (&nt, &ns) in row {
            gotos[base + nt] = u16::try_from(ns).unwrap_or(u16::MAX);
        }
    }
    (actions, gotos)
}

/// Soundness check for the `[ \t\r\n]+` whitespace fast path: requires the DFA to accept every
/// single one-byte char in `{' ', '\t', '\r', '\n'}` AND multi-byte repetitions (excluding
/// fixed-length tokens like `[ \t\r\n]{4}` and `\r`-excluding tokens like `[ \t\n]+`).
fn dfa_accepts_only_ws(fast: &FastDfa) -> bool {
    let mut saw_edge = false;
    for st in 0..fast.accept.len() {
        let row = st * 256;
        for b in 0u8..=u8::MAX {
            if fast.trans[row + usize::from(b)] != u16::MAX {
                saw_edge = true;
                if !matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'\x0b' | b'\x0c') {
                    return false;
                }
            }
        }
    }
    saw_edge
}

fn ws_fast_path_is_sound(fast: &FastDfa) -> bool {
    fast.longest_prefix(b" ") == Some(1)
        && fast.longest_prefix(b"\t") == Some(1)
        && fast.longest_prefix(b"\r") == Some(1)
        && fast.longest_prefix(b"\n") == Some(1)
        && fast.longest_prefix(b" \t\r\n") == Some(4)
}

fn build_skip_classifiers(
    g: &CoreGrammar,
) -> (bool, bool, Vec<FastDfa>, Vec<SkipCommentDfa>, [bool; 256]) {
    let mut has_ws_skip = false;
    let mut ws_skips = Vec::new();
    let mut comment_skips = Vec::new();
    let mut comment_start_bytes = [false; 256];

    let has_explicit_skip = g.tokens.iter().any(|t| t.is_skip);
    if !has_explicit_skip {
        // Match `CoreEval`, `Native`, and `Lean`: grammars with zero `#[skip]` tokens implicitly
        // skip ASCII whitespace (`u8::is_ascii_whitespace`, including `\x0c`).
        return (true, false, ws_skips, comment_skips, comment_start_bytes);
    }

    for spec in &g.tokens {
        if !spec.is_skip {
            continue;
        }
        let dfa_opt = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| compile_token_dfa(&spec.pattern).ok());
        let Some(dfa) = dfa_opt else {
            continue;
        };
        let fast = FastDfa::from_token_dfa(&dfa);
        if dfa_accepts_only_ws(&fast) {
            if ws_fast_path_is_sound(&fast) {
                has_ws_skip = true;
            }
            ws_skips.push(fast);
        } else {
            let is_block = spec.scope == "block_comment"
                || spec.name.to_ascii_lowercase().contains("block")
                || fast.accepts_interior_newline();
            for (b, flag) in fast.start_bytes.iter().enumerate() {
                if *flag {
                    comment_start_bytes[b] = true;
                }
            }
            comment_skips.push(SkipCommentDfa {
                dfa: fast,
                is_block,
            });
        }
    }
    if comment_start_bytes[usize::from(b' ')]
        || comment_start_bytes[usize::from(b'\t')]
        || comment_start_bytes[usize::from(b'\r')]
        || comment_start_bytes[usize::from(b'\n')]
    {
        has_ws_skip = false;
    }

    (false, has_ws_skip, ws_skips, comment_skips, comment_start_bytes)
}

fn build_active_tok_dfas(g: &CoreGrammar, table: &LrTable) -> Vec<CompiledTokDfa> {
    let mut out = Vec::new();
    for spec in &g.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        let dfa_opt = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| compile_token_dfa(&spec.pattern).ok());
        if let Some(dfa) = dfa_opt {
            out.push(CompiledTokDfa {
                tid: u16::try_from(tid).unwrap_or(0),
                dfa: FastDfa::from_token_dfa(&dfa),
            });
        }
    }
    out
}

/// Interned per-state, per-chain, and universal lexing classes of one runtime.
struct LexTables {
    lex_classes: Vec<LexClassTable>,
    lex_class: Vec<u32>,
    chain_class: Vec<u32>,
    chain_widens: Vec<bool>,
    universal_class: u32,
}

/// Computes, for every LR state `f`, the sorted terminal IDs valid in any state of `Pred*(f)`:
/// the states that can be on top of the stack while the lookahead that is eventually shifted
/// in `f` is scanned (`FMT-32`).
///
/// An edge `p -> f` exists when some state `q` has `goto(q, A) = f` and walking a production
/// `A -> α` from `q` through the action/goto tables reaches `p` with `Reduce(A -> α)` in
/// `actions[p]`. The union is a monotone fixpoint, so reduce cycles terminate.
#[must_use]
pub(crate) fn build_chain_class_terms(table: &LrTable) -> Vec<Vec<u16>> {
    let n = table.actions.len();
    let num_terms = table.cfg.terms.len();
    let words = num_terms.div_ceil(64).max(1);
    let mut prods_by_lhs: Vec<Vec<usize>> = vec![Vec::new(); table.cfg.nonterms.len()];
    for (pi, p) in table.cfg.prods.iter().enumerate() {
        if let Some(v) = prods_by_lhs.get_mut(p.lhs) {
            v.push(pi);
        }
    }
    let walk = |q: usize, rhs: &[CfgSym]| -> Option<usize> {
        let mut cur = q;
        for sym in rhs {
            cur = match *sym {
                CfgSym::Term(t) => match table.actions.get(cur)?.get(&t)? {
                    LrAction::Shift(ns) => *ns,
                    _ => return None,
                },
                CfgSym::NonTerm(nt) => *table.gotos.get(cur)?.get(&nt)?,
            };
        }
        Some(cur)
    };
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (q, row) in table.gotos.iter().enumerate() {
        for (&nt, &f) in row {
            if f >= n {
                continue;
            }
            for &pi in prods_by_lhs.get(nt).map_or(&[][..], Vec::as_slice) {
                let Some(p) = walk(q, &table.cfg.prods[pi].rhs) else {
                    continue;
                };
                if p < n
                    && table.actions[p].values().any(|a| *a == LrAction::Reduce(pi))
                    && !succ[p].contains(&f)
                {
                    succ[p].push(f);
                }
            }
        }
    }
    let mut sets: Vec<Vec<u64>> = table
        .actions
        .iter()
        .map(|row| {
            let mut bits = vec![0u64; words];
            for &tid in row.keys() {
                if tid < num_terms {
                    bits[tid / 64] |= 1u64 << (tid % 64);
                }
            }
            bits
        })
        .collect();
    let mut work: VecDeque<usize> = (0..n).collect();
    let mut queued = vec![true; n];
    while let Some(p) = work.pop_front() {
        queued[p] = false;
        for &f in &succ[p] {
            if f == p {
                continue;
            }
            let mut changed = false;
            for w in 0..words {
                let merged = sets[f][w] | sets[p][w];
                if merged != sets[f][w] {
                    sets[f][w] = merged;
                    changed = true;
                }
            }
            if changed && !queued[f] {
                queued[f] = true;
                work.push_back(f);
            }
        }
    }
    sets.into_iter()
        .map(|bits| {
            (0..num_terms)
                .filter(|&t| bits[t / 64] & (1u64 << (t % 64)) != 0)
                .map(|t| u16::try_from(t).unwrap_or(u16::MAX))
                .collect()
        })
        .collect()
}

/// Deduplicating builder of [`LexClassTable`]s keyed by `(literal tids, tok_dfa indices)`.
struct LexClassInterner<'a> {
    table: &'a LrTable,
    tok_dfas: &'a [CompiledTokDfa],
    classes: Vec<LexClassTable>,
    map: BTreeMap<(Vec<u16>, Vec<u16>), u32>,
}

impl LexClassInterner<'_> {
    /// Interns the class of the terminals `term_ids` (ascending; `Eof` and empty literals are
    /// ignored).
    fn intern(&mut self, term_ids: impl IntoIterator<Item = usize>) -> u32 {
        let mut present = vec![false; self.table.cfg.terms.len()];
        let mut lit_ids = Vec::new();
        for tid in term_ids {
            if tid >= present.len() {
                continue;
            }
            present[tid] = true;
            if let CfgTerm::Lit(lit) = &self.table.cfg.terms[tid]
                && !lit.is_empty()
            {
                lit_ids.push(u16::try_from(tid).unwrap_or(0));
            }
        }
        let mut toks = Vec::new();
        for (idx, td) in self.tok_dfas.iter().enumerate() {
            if present.get(usize::from(td.tid)).copied().unwrap_or(false) {
                toks.push(u16::try_from(idx).unwrap_or(0));
            }
        }
        let key = (lit_ids, toks);
        if let Some(&existing) = self.map.get(&key) {
            return existing;
        }
        let cls_id = u32::try_from(self.classes.len()).unwrap_or(0);
        self.classes.push(build_lex_class_table(self.table, self.tok_dfas, &key));
        self.map.insert(key, cls_id);
        cls_id
    }
}

fn build_per_state_lex_tables(
    table: &LrTable,
    tok_dfas: &[CompiledTokDfa],
    num_states: usize,
    chain_terms: Option<Vec<Vec<u16>>>,
) -> LexTables {
    let mut interner = LexClassInterner {
        table,
        tok_dfas,
        classes: Vec::new(),
        map: BTreeMap::new(),
    };
    let mut lex_class = Vec::with_capacity(num_states);
    for row in &table.actions {
        lex_class.push(interner.intern(row.keys().copied()));
    }
    let chain_terms = chain_terms
        .filter(|c| c.len() == table.actions.len())
        .unwrap_or_else(|| build_chain_class_terms(table));
    let chain_class: Vec<u32> = chain_terms
        .iter()
        .map(|terms| interner.intern(terms.iter().map(|&t| usize::from(t))))
        .collect();
    let chain_widens = chain_class
        .iter()
        .zip(&lex_class)
        .map(|(c, l)| c != l)
        .collect();
    let universal_class = interner.intern(0..table.cfg.terms.len());
    LexTables {
        lex_classes: interner.classes,
        lex_class,
        chain_class,
        chain_widens,
        universal_class,
    }
}

fn build_lex_class_table(
    table: &LrTable,
    tok_dfas: &[CompiledTokDfa],
    key: &(Vec<u16>, Vec<u16>),
) -> LexClassTable {
    let mut raw_lits: Vec<(u8, InlineLit)> = Vec::with_capacity(key.0.len());
    for &tid16 in &key.0 {
        if let CfgTerm::Lit(lit) = &table.cfg.terms[usize::from(tid16)] {
            let lb = lit.as_bytes();
            let first_byte = lb[0];
            let ends_word = lb
                .last()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
            let mut bytes = [0u8; 16];
            let overflow = if lb.len() <= 16 {
                bytes[..lb.len()].copy_from_slice(lb);
                None
            } else {
                Some(lit.clone().into_boxed_str())
            };
            raw_lits.push((
                first_byte,
                InlineLit {
                    bytes,
                    len: u8::try_from(lb.len().min(16)).unwrap_or(16),
                    ends_word,
                    tid: tid16,
                    overflow,
                },
            ));
        }
    }
    // Sort by `(first_byte ASC, len DESC, tid ASC)` so each ASCII bucket is contiguous & longest-first!
    raw_lits.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| b.1.as_bytes().len().cmp(&a.1.as_bytes().len()))
            .then_with(|| a.1.tid.cmp(&b.1.tid))
    });

    let mut lit_buckets = [(0u16, 0u16); 128];
    let mut lits = Vec::with_capacity(raw_lits.len());
    for (fb, il) in raw_lits {
        let idx = u16::try_from(lits.len()).unwrap_or(u16::MAX);
        lits.push(il);
        if fb < 128 {
            let entry = &mut lit_buckets[usize::from(fb)];
            if entry.1 == 0 {
                entry.0 = idx;
            }
            entry.1 += 1;
        }
    }

    let mut tok_mask_by_byte = [0u32; 256];
    let mut extra_toks = Vec::new();
    for &tok_idx in &key.1 {
        let idx = usize::from(tok_idx);
        if idx < 32 {
            let bit = 1u32 << idx;
            let starts = &tok_dfas[idx].dfa.start_bytes;
            for b in 0..256 {
                if starts[b] {
                    tok_mask_by_byte[b] |= bit;
                }
            }
        } else {
            extra_toks.push(tok_idx);
        }
    }

    LexClassTable {
        lit_buckets,
        lits,
        tok_mask_by_byte,
        extra_toks,
    }
}

fn build_token_val_kinds(g: &CoreGrammar, table: &LrTable) -> Vec<TokenValKind> {
    use crate::lang::grammar_lr::{TokenDecoder, token_decoder_for_type};
    table
        .cfg
        .terms
        .iter()
        .map(|term| match term {
            CfgTerm::Eof => TokenValKind::Eof,
            CfgTerm::Lit(_) => TokenValKind::Str,
            CfgTerm::Tok(tname) => {
                if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname) {
                    match token_decoder_for_type(&spec.ty) {
                        TokenDecoder::Bool => TokenValKind::Bool,
                        TokenDecoder::Int(_) => TokenValKind::Int(spec.ty.clone()),
                        TokenDecoder::Str => TokenValKind::Str,
                    }
                } else {
                    TokenValKind::Str
                }
            }
        })
        .collect()
}

fn build_hazard_start_bytes(hazards: &BTreeSet<String>) -> [bool; 256] {
    let mut table = [false; 256];
    for h in hazards {
        if let Some(&b) = h.as_bytes().first() {
            table[usize::from(b)] = true;
        }
    }
    table
}

fn build_tok_start_bytes(tok_dfas: &[CompiledTokDfa]) -> [bool; 256] {
    let mut table = [false; 256];
    for td in tok_dfas {
        for (i, &flag) in td.dfa.start_bytes.iter().enumerate() {
            if flag {
                table[i] = true;
            }
        }
    }
    table
}

fn build_merge_hazards(g: &CoreGrammar, table: &LrTable) -> BTreeSet<String> {
    let mut hazards = BTreeSet::new();
    for term in &table.cfg.terms {
        if let CfgTerm::Lit(lit) = term
            && lit.len() >= 2
        {
            hazards.insert(lit.clone());
        }
    }
    for spec in &g.tokens {
        if spec.is_skip {
            let pat = spec.pattern.as_str();
            if pat.starts_with("//") {
                hazards.insert("//".to_owned());
            } else if pat.starts_with("/*") || pat.starts_with("/\\*") {
                hazards.insert("/*".to_owned());
            } else if pat.starts_with("--") {
                hazards.insert("--".to_owned());
            }
        }
    }
    hazards
}

type ResolvedConflictIndex = (
    Vec<(String, ResolvedConflictKind)>,
    BTreeMap<(u32, u16), usize>,
);

fn build_comment_overlaps_ws(
    ws_skips: &[FastDfa],
    comment_skips: &[SkipCommentDfa],
) -> Vec<bool> {
    let mut ws_start_bytes = [false; 256];
    for ws in ws_skips {
        for (b, flag) in ws.start_bytes.iter().enumerate() {
            if *flag {
                ws_start_bytes[b] = true;
            }
        }
    }
    comment_skips
        .iter()
        .map(|cs| {
            !cs.dfa.accept.is_empty()
                && cs
                    .dfa
                    .start_bytes
                    .iter()
                    .enumerate()
                    .any(|(b, &flag)| flag && ws_start_bytes[b])
        })
        .collect()
}

fn bytes_accepted_by_term(
    table: &LrTable,
    tok_dfas: &[CompiledTokDfa],
    tid: usize,
    bytes: &[u8],
) -> bool {
    match table.cfg.terms.get(tid) {
        Some(CfgTerm::Lit(lit)) => lit.as_bytes() == bytes,
        Some(CfgTerm::Tok(_)) => tok_dfas.iter().any(|td| {
            if usize::from(td.tid) != tid || td.dfa.accept.is_empty() {
                return false;
            }
            let mut st = td.dfa.start;
            for &b in bytes {
                st = td.dfa.trans[usize::from(st) * 256 + usize::from(b)];
                if st == u16::MAX {
                    return false;
                }
            }
            td.dfa.accept[usize::from(st)]
        }),
        _ => false,
    }
}

fn byte_accepted_by_term(table: &LrTable, tok_dfas: &[CompiledTokDfa], tid: usize, b: u8) -> bool {
    bytes_accepted_by_term(table, tok_dfas, tid, &[b])
}

enum TargetMatcher<'a> {
    Lit(&'a [u8]),
    Dfa(&'a FastDfa),
}

/// Returns `true` iff there exists at least one valid UTF-8 input matched by lookahead
/// terminal `la` that, when re-lexed in GOTO-only state `target`, is NOT skipped as trivia,
/// has NO non-empty prefix accepted by any active terminal in `target`'s action row
/// (preventing proper-prefix maximal-munch re-lexing like `Digit` matching `"1"` of `Num`),
/// and is NOT swallowed by `classify_non_accepting_prefix` (`lex_prefix` suppression).
#[expect(
    clippy::too_many_lines,
    reason = "product-automaton prefix-subsumption and lex_prefix satisfiability check"
)]
fn term_not_subsumed_by_row(rt: &CompiledGrammarRuntime, la: usize, target: usize) -> bool {
    use std::collections::{HashSet, VecDeque};

    let target_row = &rt.table.actions[target];
    let mut targets: Vec<TargetMatcher<'_>> = Vec::new();
    let mut lex_prefix_starts = [false; 256];
    for (idx, cs) in rt.comment_skips.iter().enumerate() {
        if rt
            .non_accepting_prefix_allowed
            .contains(&format!("comment_{idx}"))
        {
            for (b, &flag) in cs.dfa.start_bytes.iter().enumerate() {
                if flag {
                    lex_prefix_starts[b] = true;
                }
            }
        }
    }
    for &tid in target_row.keys() {
        match rt.table.cfg.terms.get(tid) {
            Some(CfgTerm::Lit(lit)) => targets.push(TargetMatcher::Lit(lit.as_bytes())),
            Some(CfgTerm::Tok(name)) => {
                if let Some(td) = rt.tok_dfas.iter().find(|t| usize::from(t.tid) == tid)
                    && !td.dfa.accept.is_empty()
                {
                    if rt.non_accepting_prefix_allowed.contains(name) {
                        for (b, &flag) in td.dfa.start_bytes.iter().enumerate() {
                            if flag {
                                lex_prefix_starts[b] = true;
                            }
                        }
                    }
                    targets.push(TargetMatcher::Dfa(&td.dfa));
                }
            }
            _ => {}
        }
    }
    let witness_triggers_lr_error = |s: &str| -> bool {
        rt.skip_trivia_fast(s, 0) == 0 && rt.classify_non_accepting_prefix(target, s).is_empty()
    };

    match rt.table.cfg.terms.get(la) {
        Some(CfgTerm::Eof) | None => true,
        Some(CfgTerm::Lit(lit)) => {
            let bytes = lit.as_bytes();
            let prefix_taken = targets.iter().any(|tm| match tm {
                TargetMatcher::Lit(bs) => !bs.is_empty() && bytes.starts_with(bs),
                TargetMatcher::Dfa(d) => d.longest_prefix(bytes).is_some(),
            });
            !prefix_taken && witness_triggers_lr_error(lit)
        }
        Some(CfgTerm::Tok(_)) => {
            let Some(la_dfa) = rt
                .tok_dfas
                .iter()
                .find(|td| usize::from(td.tid) == la)
                .map(|td| &td.dfa)
            else {
                return true;
            };
            if la_dfa.accept.is_empty() {
                return false;
            }
            // Product state: [la_st, had_lex_prefix_start (0/1/2=unset), target_states...]
            let mut init = Vec::with_capacity(2 + targets.len());
            init.push(la_dfa.start);
            init.push(2);
            for tm in &targets {
                match tm {
                    TargetMatcher::Lit(_) => init.push(0),
                    TargetMatcher::Dfa(d) => init.push(d.start),
                }
            }
            let mut seen: HashSet<Vec<u16>> = HashSet::new();
            let mut queue: VecDeque<(Vec<u16>, Vec<u8>)> = VecDeque::new();
            seen.insert(init.clone());
            queue.push_back((init, Vec::new()));
            while let Some((cur, bytes)) = queue.pop_front() {
                let la_st = cur[0];
                if !bytes.is_empty()
                    && la_dfa.accept[usize::from(la_st)]
                    && let Ok(s) = std::str::from_utf8(&bytes)
                    && witness_triggers_lr_error(s)
                {
                    return true;
                }
                if seen.len() >= 1024 {
                    return false;
                }
                let row = usize::from(la_st) * 256;
                for b in 0u8..=255u8 {
                    let next_la = la_dfa.trans[row + usize::from(b)];
                    if next_la == u16::MAX {
                        continue;
                    }
                    let mut next = Vec::with_capacity(cur.len());
                    next.push(next_la);
                    let lp_flag = if cur[1] == 2 {
                        u16::from(lex_prefix_starts[usize::from(b)])
                    } else {
                        cur[1]
                    };
                    next.push(lp_flag);
                    // Prune any path where ANY target-row terminal accepts this prefix.
                    let mut prefix_accepted = false;
                    for (tm, &st) in targets.iter().zip(&cur[2..]) {
                        let ns = if st == u16::MAX {
                            u16::MAX
                        } else {
                            match tm {
                                TargetMatcher::Lit(bs) => {
                                    let idx = usize::from(st);
                                    if bs.get(idx) == Some(&b) {
                                        let ni = idx + 1;
                                        if ni == bs.len() {
                                            prefix_accepted = true;
                                            break;
                                        }
                                        u16::try_from(ni).unwrap_or(u16::MAX)
                                    } else {
                                        u16::MAX
                                    }
                                }
                                TargetMatcher::Dfa(d) => {
                                    let ns = d.trans[usize::from(st) * 256 + usize::from(b)];
                                    if ns != u16::MAX && d.accept[usize::from(ns)] {
                                        prefix_accepted = true;
                                        break;
                                    }
                                    ns
                                }
                            }
                        };
                        next.push(ns);
                    }
                    if prefix_accepted {
                        continue;
                    }
                    if seen.insert(next.clone()) {
                        let mut nb = bytes.clone();
                        nb.push(b);
                        queue.push_back((next, nb));
                    }
                }
            }
            false
        }
    }
}

fn build_single_byte_valid(table: &LrTable, tok_dfas: &[CompiledTokDfa]) -> [bool; 256] {
    let mut valid = [false; 256];
    for (b, slot) in valid.iter_mut().enumerate() {
        let byte = u8::try_from(b).unwrap_or(0);
        *slot = (0..table.cfg.terms.len())
            .any(|tid| byte_accepted_by_term(table, tok_dfas, tid, byte));
    }
    valid
}

fn compute_formable_merge_hazards(
    table: &LrTable,
    tok_dfas: &[CompiledTokDfa],
    merge_hazards: &BTreeSet<String>,
) -> BTreeSet<String> {
    let matching_tids = |piece: &str| -> Vec<usize> {
        let mut tids = Vec::new();
        if let Some(&tid) = table.cfg.lit_to_term.get(piece) {
            tids.push(tid);
        }
        let bytes = piece.as_bytes();
        for tok in tok_dfas {
            if tok.dfa.accept.is_empty() {
                continue;
            }
            let mut st = tok.dfa.start;
            let mut ok = true;
            for &b in bytes {
                let next = tok.dfa.trans[usize::from(st) * 256 + usize::from(b)];
                if next == u16::MAX {
                    ok = false;
                    break;
                }
                st = next;
            }
            if ok && tok.dfa.accept[usize::from(st)] {
                let tid = usize::from(tok.tid);
                if !tids.contains(&tid) {
                    tids.push(tid);
                }
            }
        }
        tids
    };

    let adjacent_in_lr = |t1: usize, t2: usize| -> bool {
        for row in &table.actions {
            if let Some(&LrAction::Shift(s1)) = row.get(&t1)
                && table
                    .actions
                    .get(s1)
                    .and_then(|next_row| next_row.get(&t2))
                    .is_some_and(|act| !matches!(act, LrAction::NonAssocError))
            {
                return true;
            }
        }
        false
    };

    merge_hazards
        .iter()
        .filter(|lit| {
            if lit.len() < 2
                || lit
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return false;
            }
            for (split, _) in lit.char_indices().skip(1) {
                let (left, right) = lit.split_at(split);
                let left_tids = matching_tids(left);
                if left_tids.is_empty() {
                    continue;
                }
                let right_tids = matching_tids(right);
                if right_tids.is_empty() {
                    continue;
                }
                if left_tids
                    .iter()
                    .any(|&t1| right_tids.iter().any(|&t2| adjacent_in_lr(t1, t2)))
                {
                    return true;
                }
            }
            false
        })
        .cloned()
        .collect()
}

fn utf8_3byte_b1_class(b0: u8) -> (usize, std::ops::RangeInclusive<u8>) {
    match b0 {
        0xE0 => (0, 0xA0u8..=0xBFu8),
        0xED => (1, 0x80u8..=0x9Fu8),
        _ => (2, 0x80u8..=0xBFu8),
    }
}

fn utf8_4byte_b1_class(b0: u8) -> (usize, std::ops::RangeInclusive<u8>) {
    match b0 {
        0xF0 => (0, 0x90u8..=0xBFu8),
        0xF4 => (1, 0x80u8..=0x8Fu8),
        _ => (2, 0x80u8..=0xBFu8),
    }
}

/// Returns `true` iff `dfa` starting from `st` has at least one complete RFC-3629-valid UTF-8
/// scalar (1-byte ASCII when `allow_ascii`, plus 2-, 3-, and 4-byte UTF-8) landing in a live
/// non-accepting DFA state. Deduplicates intermediate DFA states so worst-case work is
/// `O(|Q| × 64)` even on wildcard/negated-class DFAs (never `O(1.1M)`).
fn has_non_accepting_utf8_scalar(dfa: &FastDfa, st: u16, allow_ascii: bool) -> bool {
    let n_states = dfa.accept.len();
    let row0 = usize::from(st) * 256;
    if allow_ascii {
        for b0 in 0x00u8..=0x7Fu8 {
            let s1 = dfa.trans[row0 + usize::from(b0)];
            if s1 != u16::MAX && !dfa.accept[usize::from(s1)] {
                return true;
            }
        }
    }
    // 2-byte UTF-8 (0xC2..=0xDF, 0x80..=0xBF).
    let mut seen_2_s1 = vec![false; n_states];
    for b0 in 0xC2u8..=0xDFu8 {
        let s1 = dfa.trans[row0 + usize::from(b0)];
        if s1 == u16::MAX || seen_2_s1[usize::from(s1)] {
            continue;
        }
        seen_2_s1[usize::from(s1)] = true;
        let r1 = usize::from(s1) * 256;
        for b1 in 0x80u8..=0xBFu8 {
            let s2 = dfa.trans[r1 + usize::from(b1)];
            if s2 != u16::MAX && !dfa.accept[usize::from(s2)] {
                return true;
            }
        }
    }
    // 3-byte UTF-8 (0xE0..=0xEF): 3 lead-byte classes for b1 bounds.
    let mut seen_3_s1 = vec![false; 3 * n_states];
    let mut seen_3_s2 = vec![false; n_states];
    for b0 in 0xE0u8..=0xEFu8 {
        let s1 = dfa.trans[row0 + usize::from(b0)];
        if s1 == u16::MAX {
            continue;
        }
        let (class, b1_range) = utf8_3byte_b1_class(b0);
        let key1 = class * n_states + usize::from(s1);
        if seen_3_s1[key1] {
            continue;
        }
        seen_3_s1[key1] = true;
        let r1 = usize::from(s1) * 256;
        for b1 in b1_range {
            let s2 = dfa.trans[r1 + usize::from(b1)];
            if s2 == u16::MAX || seen_3_s2[usize::from(s2)] {
                continue;
            }
            seen_3_s2[usize::from(s2)] = true;
            let r2 = usize::from(s2) * 256;
            for b2 in 0x80u8..=0xBFu8 {
                let s3 = dfa.trans[r2 + usize::from(b2)];
                if s3 != u16::MAX && !dfa.accept[usize::from(s3)] {
                    return true;
                }
            }
        }
    }
    // 4-byte UTF-8 (0xF0..=0xF4): 3 lead-byte classes for b1 bounds.
    let mut seen_4_s1 = vec![false; 3 * n_states];
    let mut seen_4_s2 = vec![false; n_states];
    let mut seen_4_s3 = vec![false; n_states];
    for b0 in 0xF0u8..=0xF4u8 {
        let s1 = dfa.trans[row0 + usize::from(b0)];
        if s1 == u16::MAX {
            continue;
        }
        let (class, b1_range) = utf8_4byte_b1_class(b0);
        let key1 = class * n_states + usize::from(s1);
        if seen_4_s1[key1] {
            continue;
        }
        seen_4_s1[key1] = true;
        let r1 = usize::from(s1) * 256;
        for b1 in b1_range {
            let s2 = dfa.trans[r1 + usize::from(b1)];
            if s2 == u16::MAX || seen_4_s2[usize::from(s2)] {
                continue;
            }
            seen_4_s2[usize::from(s2)] = true;
            let r2 = usize::from(s2) * 256;
            for b2 in 0x80u8..=0xBFu8 {
                let s3 = dfa.trans[r2 + usize::from(b2)];
                if s3 == u16::MAX || seen_4_s3[usize::from(s3)] {
                    continue;
                }
                seen_4_s3[usize::from(s3)] = true;
                let r3 = usize::from(s3) * 256;
                for b3 in 0x80u8..=0xBFu8 {
                    let s4 = dfa.trans[r3 + usize::from(b3)];
                    if s4 != u16::MAX && !dfa.accept[usize::from(s4)] {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// An active terminal capable of matching a complete single multi-byte UTF-8 scalar.
enum MultiByteTerm<'a> {
    /// Single-scalar multi-byte literal (`lit.len() >= 2 && lit.chars().count() == 1`).
    Lit(&'a [u8]),
    /// Token DFA with at least one live transition on a UTF-8 lead byte (`0xC2..=0xF4`).
    Dfa(&'a FastDfa),
}

fn step_multibyte_product(
    tok_dfa: &FastDfa,
    others: &[MultiByteTerm<'_>],
    cur: &[u16],
    depth: usize,
    b: u8,
) -> Option<Vec<u16>> {
    let next_tok = tok_dfa.trans[usize::from(cur[0]) * 256 + usize::from(b)];
    if next_tok == u16::MAX {
        return None;
    }
    let mut next = Vec::with_capacity(cur.len());
    next.push(next_tok);
    for (other, &st) in others.iter().zip(&cur[1..]) {
        let ns = if st == u16::MAX {
            u16::MAX
        } else {
            match other {
                MultiByteTerm::Lit(bytes) => {
                    if bytes.get(depth) == Some(&b) {
                        u16::try_from(depth + 1).unwrap_or(u16::MAX)
                    } else {
                        u16::MAX
                    }
                }
                MultiByteTerm::Dfa(dfa) => dfa.trans[usize::from(st) * 256 + usize::from(b)],
            }
        };
        next.push(ns);
    }
    Some(next)
}

fn is_unshadowed_multibyte_leaf(
    tok_dfa: &FastDfa,
    others: &[MultiByteTerm<'_>],
    cur: &[u16],
    depth: usize,
    b: u8,
) -> bool {
    let next_tok = tok_dfa.trans[usize::from(cur[0]) * 256 + usize::from(b)];
    if next_tok == u16::MAX || tok_dfa.accept[usize::from(next_tok)] {
        return false;
    }
    let scalar_len = depth + 1;
    !others.iter().zip(&cur[1..]).any(|(other, &st)| {
        if st == u16::MAX {
            return false;
        }
        match other {
            MultiByteTerm::Lit(bytes) => bytes.len() == scalar_len && bytes.get(depth) == Some(&b),
            MultiByteTerm::Dfa(dfa) => {
                let ns = dfa.trans[usize::from(st) * 256 + usize::from(b)];
                ns != u16::MAX && dfa.accept[usize::from(ns)]
            }
        }
    })
}

/// Exact product-state-deduplicated check: returns `true` iff `tok_dfa` has at least one
/// multi-byte RFC-3629 UTF-8 scalar landing in a live non-accepting state that NO term in
/// `others` accepts as a complete token.
fn has_unshadowed_multibyte_non_accepting_scalar(
    tok_dfa: &FastDfa,
    others: &[MultiByteTerm<'_>],
) -> bool {
    let mut init = Vec::with_capacity(1 + others.len());
    init.push(tok_dfa.start);
    for other in others {
        match other {
            MultiByteTerm::Lit(_) => init.push(0),
            MultiByteTerm::Dfa(dfa) => init.push(dfa.start),
        }
    }
    has_unshadowed_multibyte_with_init(tok_dfa, others, &init)
}

fn has_unshadowed_multibyte_from_state(
    tok_dfa: &FastDfa,
    tok_start: u16,
    lits: &[&[u8]],
    dfas: &[(&FastDfa, u16)],
) -> bool {
    let mut others: Vec<MultiByteTerm<'_>> = Vec::with_capacity(lits.len() + dfas.len());
    let mut init = Vec::with_capacity(1 + lits.len() + dfas.len());
    init.push(tok_start);
    for &lit in lits {
        others.push(MultiByteTerm::Lit(lit));
        init.push(0);
    }
    for &(dfa, st) in dfas {
        others.push(MultiByteTerm::Dfa(dfa));
        init.push(st);
    }
    has_unshadowed_multibyte_with_init(tok_dfa, &others, &init)
}

fn has_unshadowed_multibyte_with_init(
    tok_dfa: &FastDfa,
    others: &[MultiByteTerm<'_>],
    init: &[u16],
) -> bool {
    use std::collections::HashSet;

    // 2-byte UTF-8 (0xC2..=0xDF, 0x80..=0xBF).
    let mut seen_2_s1: HashSet<Vec<u16>> = HashSet::new();
    for b0 in 0xC2u8..=0xDFu8 {
        let Some(s1) = step_multibyte_product(tok_dfa, others, init, 0, b0) else {
            continue;
        };
        if !seen_2_s1.insert(s1.clone()) {
            continue;
        }
        for b1 in 0x80u8..=0xBFu8 {
            if is_unshadowed_multibyte_leaf(tok_dfa, others, &s1, 1, b1) {
                return true;
            }
        }
    }

    // 3-byte UTF-8 (0xE0..=0xEF).
    let mut seen_3_s1: HashSet<(usize, Vec<u16>)> = HashSet::new();
    let mut seen_3_s2: HashSet<Vec<u16>> = HashSet::new();
    for b0 in 0xE0u8..=0xEFu8 {
        let Some(s1) = step_multibyte_product(tok_dfa, others, init, 0, b0) else {
            continue;
        };
        let (class, b1_range) = utf8_3byte_b1_class(b0);
        if !seen_3_s1.insert((class, s1.clone())) {
            continue;
        }
        for b1 in b1_range {
            let Some(s2) = step_multibyte_product(tok_dfa, others, &s1, 1, b1) else {
                continue;
            };
            if !seen_3_s2.insert(s2.clone()) {
                continue;
            }
            for b2 in 0x80u8..=0xBFu8 {
                if is_unshadowed_multibyte_leaf(tok_dfa, others, &s2, 2, b2) {
                    return true;
                }
            }
        }
    }

    // 4-byte UTF-8 (0xF0..=0xF4).
    let mut seen_4_s1: HashSet<(usize, Vec<u16>)> = HashSet::new();
    let mut seen_4_s2: HashSet<Vec<u16>> = HashSet::new();
    let mut seen_4_s3: HashSet<Vec<u16>> = HashSet::new();
    for b0 in 0xF0u8..=0xF4u8 {
        let Some(s1) = step_multibyte_product(tok_dfa, others, init, 0, b0) else {
            continue;
        };
        let (class, b1_range) = utf8_4byte_b1_class(b0);
        if !seen_4_s1.insert((class, s1.clone())) {
            continue;
        }
        for b1 in b1_range {
            let Some(s2) = step_multibyte_product(tok_dfa, others, &s1, 1, b1) else {
                continue;
            };
            if !seen_4_s2.insert(s2.clone()) {
                continue;
            }
            for b2 in 0x80u8..=0xBFu8 {
                let Some(s3) = step_multibyte_product(tok_dfa, others, &s2, 2, b2) else {
                    continue;
                };
                if !seen_4_s3.insert(s3.clone()) {
                    continue;
                }
                for b3 in 0x80u8..=0xBFu8 {
                    if is_unshadowed_multibyte_leaf(tok_dfa, others, &s3, 3, b3) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn multibyte_term_for_tid<'a>(
    table: &'a LrTable,
    tok_dfas: &'a [CompiledTokDfa],
    tid: usize,
) -> Option<MultiByteTerm<'a>> {
    match table.cfg.terms.get(tid) {
        Some(CfgTerm::Lit(lit)) if lit.len() >= 2 && lit.chars().count() == 1 => {
            Some(MultiByteTerm::Lit(lit.as_bytes()))
        }
        Some(CfgTerm::Tok(_)) => tok_dfas.iter().find_map(|td| {
            if usize::from(td.tid) != tid || td.dfa.accept.is_empty() {
                return None;
            }
            let row0 = usize::from(td.dfa.start) * 256;
            (0xC2u8..=0xF4u8)
                .any(|b0| td.dfa.trans[row0 + usize::from(b0)] != u16::MAX)
                .then_some(MultiByteTerm::Dfa(&td.dfa))
        }),
        _ => None,
    }
}

/// Returns a mask of LALR(1) states that can initiate a fresh token scan (`state 0` plus every
/// `LrAction::Shift(next)` target). GOTO-only states only rescan an already-scanned lookahead
/// token and cannot freely observe arbitrary lex-prefix failures.
fn shift_entered_states(table: &LrTable) -> Vec<bool> {
    let num_states = table.actions.len();
    let mut mask = vec![false; num_states];
    if num_states > 0 {
        mask[0] = true;
    }
    for row in &table.actions {
        for act in row.values() {
            if let LrAction::Shift(next) = *act
                && next < num_states
            {
                mask[next] = true;
            }
        }
    }
    mask
}

fn dfa_has_slash_star_non_accepting_prefix(dfa: &FastDfa) -> bool {
    if dfa.accept.is_empty()
        || dfa.longest_prefix(b"/* */") != Some(5)
        || dfa.longest_prefix(b" ").is_some()
    {
        return false;
    }
    let s1 = dfa.trans[usize::from(dfa.start) * 256 + usize::from(b'/')];
    if s1 == u16::MAX {
        return false;
    }
    let s2 = dfa.trans[usize::from(s1) * 256 + usize::from(b'*')];
    s2 != u16::MAX && !dfa.accept[usize::from(s2)]
}

#[expect(
    clippy::too_many_lines,
    reason = "computes unshadowed non-accepting prefix tokens and comments across LR states"
)]
fn compute_non_accepting_prefix_tokens(
    table: &LrTable,
    tok_dfas: &[CompiledTokDfa],
    comment_skips: &[SkipCommentDfa],
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let scan_states = shift_entered_states(table);
    for tok in tok_dfas {
        if tok.dfa.accept.is_empty() {
            continue;
        }
        let tid = usize::from(tok.tid);
        let Some(CfgTerm::Tok(name)) = table.cfg.terms.get(tid) else {
            continue;
        };
        let row0 = usize::from(tok.dfa.start) * 256;
        let lead_ascii: Vec<u8> = (0x21u8..=0x7Eu8)
            .filter(|&b0| {
                let s1 = tok.dfa.trans[row0 + usize::from(b0)];
                s1 != u16::MAX && !tok.dfa.accept[usize::from(s1)]
            })
            .collect();
        let has_multibyte_non_accepting =
            has_non_accepting_utf8_scalar(&tok.dfa, tok.dfa.start, false);
        if lead_ascii.is_empty() && !has_multibyte_non_accepting {
            continue;
        }
        let unshadowed = table.actions.iter().enumerate().any(|(st, row)| {
            if !scan_states[st] || !row.contains_key(&tid) {
                return false;
            }
            let ascii_unshadowed = lead_ascii.iter().any(|&b| {
                !row.keys()
                    .any(|&other| other != tid && byte_accepted_by_term(table, tok_dfas, other, b))
            });
            if ascii_unshadowed {
                return true;
            }
            if !has_multibyte_non_accepting {
                return false;
            }
            let mb_others: Vec<MultiByteTerm<'_>> = row
                .keys()
                .filter(|&&other| other != tid)
                .filter_map(|&other| multibyte_term_for_tid(table, tok_dfas, other))
                .collect();
            mb_others.is_empty()
                || has_unshadowed_multibyte_non_accepting_scalar(&tok.dfa, &mb_others)
        });
        if unshadowed {
            out.insert(name.clone());
        }
    }
    let single_byte_valid = build_single_byte_valid(table, tok_dfas);
    for (idx, cs) in comment_skips.iter().enumerate() {
        if cs.dfa.accept.is_empty() {
            continue;
        }
        // `try_skip_grammar_trivia_for_grammar` rejects unterminated `/*` before token scanning,
        // so `/* ... */` block comments can always trigger `lex_prefix` regardless of active LR
        // terminals. All other comments fall through to contextual scanning, so they are only
        // satisfiable if some shift-entered LR state leaves a valid non-accepting lead scalar
        // unshadowed.
        if dfa_has_slash_star_non_accepting_prefix(&cs.dfa) {
            out.insert(format!("comment_{idx}"));
            continue;
        }
        let row0 = usize::from(cs.dfa.start) * 256;
        let mut checked_s1 = vec![false; cs.dfa.accept.len()];
        let mut has_next_mb_cache = vec![false; cs.dfa.accept.len()];
        let mut direct_ascii_leads = Vec::new();
        let mut guarded_ascii_leads: Vec<(u8, u16)> = Vec::new();
        for b1 in 0x00u8..=0x7Fu8 {
            if b1.is_ascii_whitespace() {
                continue;
            }
            let s1 = cs.dfa.trans[row0 + usize::from(b1)];
            if s1 == u16::MAX || cs.dfa.accept[usize::from(s1)] {
                continue;
            }
            if single_byte_valid[usize::from(b1)] {
                // `guard_1b` blocks 1-byte walk on `b1`, so a 2-scalar prefix `[b1, sc2]` is
                // required at runtime. Record `(b1, s1)` for per-row 2-scalar shadowing check.
                guarded_ascii_leads.push((b1, s1));
            } else {
                direct_ascii_leads.push(b1);
            }
        }
        let has_multibyte_non_accepting =
            has_non_accepting_utf8_scalar(&cs.dfa, cs.dfa.start, false);
        if direct_ascii_leads.is_empty()
            && guarded_ascii_leads.is_empty()
            && !has_multibyte_non_accepting
        {
            continue;
        }
        let unshadowed = table.actions.iter().enumerate().any(|(st, row)| {
            if !scan_states[st] {
                return false;
            }
            let direct_ok = direct_ascii_leads.iter().any(|&b| {
                !row.keys()
                    .any(|&tid| byte_accepted_by_term(table, tok_dfas, tid, b))
            });
            if direct_ok {
                return true;
            }
            let guarded_ok = guarded_ascii_leads.iter().any(|&(b1, s1)| {
                if row
                    .keys()
                    .any(|&tid| byte_accepted_by_term(table, tok_dfas, tid, b1))
                {
                    return false;
                }
                let r1 = usize::from(s1) * 256;
                let has_unshadowed_ascii_2nd = (0x00u8..=0x7Fu8).any(|b2| {
                    let s2 = cs.dfa.trans[r1 + usize::from(b2)];
                    s2 != u16::MAX
                        && !cs.dfa.accept[usize::from(s2)]
                        && !row
                            .keys()
                            .any(|&tid| bytes_accepted_by_term(table, tok_dfas, tid, &[b1, b2]))
                });
                if has_unshadowed_ascii_2nd {
                    return true;
                }
                let s1_idx = usize::from(s1);
                if !checked_s1[s1_idx] {
                    checked_s1[s1_idx] = true;
                    has_next_mb_cache[s1_idx] =
                        has_non_accepting_utf8_scalar(&cs.dfa, s1, false);
                }
                if !has_next_mb_cache[s1_idx] {
                    return false;
                }
                // Check whether any active terminal in `row` accepts `[b1, mb_scalar]` after stepping `b1`.
                let mut stepped_dfa_terms: Vec<(&FastDfa, u16)> = Vec::new();
                let mut stepped_lits: Vec<&[u8]> = Vec::new();
                for &tid in row.keys() {
                    match table.cfg.terms.get(tid) {
                        Some(CfgTerm::Lit(lit)) => {
                            if let Some(rest) = lit.as_bytes().strip_prefix(&[b1])
                                && rest.len() >= 2
                                && std::str::from_utf8(rest).is_ok_and(|s| s.chars().count() == 1)
                            {
                                stepped_lits.push(rest);
                            }
                        }
                        Some(CfgTerm::Tok(_)) => {
                            if let Some(td) = tok_dfas.iter().find(|t| usize::from(t.tid) == tid)
                                && !td.dfa.accept.is_empty()
                            {
                                let t1 =
                                    td.dfa.trans[usize::from(td.dfa.start) * 256 + usize::from(b1)];
                                if t1 != u16::MAX {
                                    stepped_dfa_terms.push((&td.dfa, t1));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                (stepped_lits.is_empty() && stepped_dfa_terms.is_empty())
                    || has_unshadowed_multibyte_from_state(
                        &cs.dfa,
                        s1,
                        &stepped_lits,
                        &stepped_dfa_terms,
                    )
            });
            if guarded_ok {
                return true;
            }
            if !has_multibyte_non_accepting {
                return false;
            }
            let mb_others: Vec<MultiByteTerm<'_>> = row
                .keys()
                .filter_map(|&tid| multibyte_term_for_tid(table, tok_dfas, tid))
                .collect();
            mb_others.is_empty()
                || has_unshadowed_multibyte_non_accepting_scalar(&cs.dfa, &mb_others)
        });
        if unshadowed {
            out.insert(format!("comment_{idx}"));
        }
    }
    out
}

/// Computes the exact LR(0) kernel-item owner user nonterminal for every LALR(1) state by
/// tracing each user and EBNF-helper production from every state with a matching `GOTO[s, lhs]`
/// to its `Reduce(prod)` state. Enclosing user NTs propagate through synthetic `__*` EBNF
/// helpers (`__sep1_*`, `__many0_*`, etc.), with precedence:
/// `user_in_progress > helper_in_progress > user_completed > helper_completed > goto/reduce/start`.
#[expect(
    clippy::too_many_lines,
    reason = "propagates user nonterminal owners through EBNF helpers and traces LR(0) kernel paths"
)]
fn build_state_error_nt(table: &LrTable) -> Vec<String> {
    let num_states = table.actions.len();
    let num_nts = table.cfg.nonterms.len();
    let is_user_nt = |nt_idx: usize| -> Option<&str> {
        let nt = table.cfg.nonterms.get(nt_idx)?;
        (!nt.name.starts_with("__") && !nt.name.starts_with('$')).then_some(nt.name.as_str())
    };
    let start_nt = (0..num_nts)
        .find_map(is_user_nt)
        .unwrap_or("")
        .to_owned();

    // Propagate enclosing user nonterminals into synthetic `__*` EBNF helper nonterminals.
    let mut nt_owner: Vec<Option<usize>> = (0..num_nts)
        .map(|nt| is_user_nt(nt).map(|_| nt))
        .collect();
    loop {
        let mut changed = false;
        for prod in &table.cfg.prods {
            let Some(owner) = nt_owner[prod.lhs] else {
                continue;
            };
            for sym in &prod.rhs {
                if let CfgSym::NonTerm(child) = *sym
                    && is_user_nt(child).is_none()
                    && nt_owner[child].is_none_or(|prev| owner < prev)
                {
                    nt_owner[child] = Some(owner);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Map each nonterminal index to the states that have an outgoing GOTO for it.
    let mut goto_sources: Vec<Vec<usize>> = vec![Vec::new(); num_nts];
    for (s, gotos) in table.gotos.iter().enumerate() {
        for &nt_idx in gotos.keys() {
            if let Some(slot) = goto_sources.get_mut(nt_idx) {
                slot.push(s);
            }
        }
    }

    let mut user_in_progress: Vec<Option<usize>> = vec![None; num_states];
    let mut helper_in_progress: Vec<Option<usize>> = vec![None; num_states];
    let mut user_completed: Vec<Option<usize>> = vec![None; num_states];
    let mut helper_completed: Vec<Option<usize>> = vec![None; num_states];
    let mut direct_helper_owner: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut path: Vec<usize> = Vec::new();
    let mut helper_invocations: Vec<(usize, usize)> = Vec::new();

    // Pass 1: trace all direct user nonterminal productions first so every state `s` knows its
    // exact enclosing user nonterminal AND direct `(state, helper_nt) -> owner` invocation edges
    // (including when a user NT begins with a synthetic EBNF helper at RHS position 0!).
    for (prod_idx, prod) in table.cfg.prods.iter().enumerate() {
        if is_user_nt(prod.lhs).is_none() || prod.rhs.is_empty() {
            continue;
        }
        let owner = prod.lhs;
        for &s_start in &goto_sources[prod.lhs] {
            path.clear();
            helper_invocations.clear();
            let mut cur = s_start;
            let mut ok = true;
            for sym in &prod.rhs {
                if let CfgSym::NonTerm(nt_idx) = *sym
                    && is_user_nt(nt_idx).is_none()
                {
                    helper_invocations.push((cur, nt_idx));
                }
                let next = match *sym {
                    CfgSym::Term(tid) => match table.actions.get(cur).and_then(|r| r.get(&tid)) {
                        Some(&LrAction::Shift(ns)) => Some(ns),
                        _ => None,
                    },
                    CfgSym::NonTerm(nt_idx) => {
                        table.gotos.get(cur).and_then(|g| g.get(&nt_idx)).copied()
                    }
                };
                if let Some(ns) = next {
                    cur = ns;
                    path.push(ns);
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let reduces_here = table
                .actions
                .get(cur)
                .is_some_and(|row| row.values().any(|&a| a == LrAction::Reduce(prod_idx)));
            if !reduces_here {
                continue;
            }
            for &(inv_st, helper_nt) in &helper_invocations {
                direct_helper_owner
                    .entry((inv_st, helper_nt))
                    .and_modify(|prev| {
                        if owner < *prev {
                            *prev = owner;
                        }
                    })
                    .or_insert(owner);
            }
            let last_idx = path.len().saturating_sub(1);
            for (i, &st) in path.iter().enumerate() {
                let slot = if i < last_idx {
                    &mut user_in_progress[st]
                } else {
                    &mut user_completed[st]
                };
                if slot.is_none_or(|prev| owner < prev) {
                    *slot = Some(owner);
                }
            }
        }
    }

    // Pass 2a: fixpoint trace of synthetic `__*` EBNF helper productions using ONLY the direct
    // `(s_start, prod.lhs)` invocation map (no fallback during propagation, so inner helpers such
    // as `__sep1` inside `{Id ","}*` / `{X ","?}*` are never prematurely locked out by an outer
    // lower-indexed NT before their enclosing `__sep0` propagates the true owner).
    loop {
        let mut changed = false;
        for (prod_idx, prod) in table.cfg.prods.iter().enumerate() {
            if is_user_nt(prod.lhs).is_some() || prod.rhs.is_empty() {
                continue;
            }
            for &s_start in &goto_sources[prod.lhs] {
                let Some(owner) = direct_helper_owner.get(&(s_start, prod.lhs)).copied() else {
                    continue;
                };
                path.clear();
                helper_invocations.clear();
                let mut cur = s_start;
                let mut ok = true;
                for sym in &prod.rhs {
                    if let CfgSym::NonTerm(nt_idx) = *sym
                        && is_user_nt(nt_idx).is_none()
                    {
                        helper_invocations.push((cur, nt_idx));
                    }
                    let next = match *sym {
                        CfgSym::Term(tid) => {
                            match table.actions.get(cur).and_then(|r| r.get(&tid)) {
                                Some(&LrAction::Shift(ns)) => Some(ns),
                                _ => None,
                            }
                        }
                        CfgSym::NonTerm(nt_idx) => {
                            table.gotos.get(cur).and_then(|g| g.get(&nt_idx)).copied()
                        }
                    };
                    if let Some(ns) = next {
                        cur = ns;
                        path.push(ns);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let reduces_here = table
                    .actions
                    .get(cur)
                    .is_some_and(|row| row.values().any(|&a| a == LrAction::Reduce(prod_idx)));
                if !reduces_here {
                    continue;
                }
                for &(inv_st, helper_nt) in &helper_invocations {
                    let prev = direct_helper_owner.get(&(inv_st, helper_nt)).copied();
                    if prev.is_none_or(|p| owner < p) {
                        direct_helper_owner.insert((inv_st, helper_nt), owner);
                        changed = true;
                    }
                }
                let last_idx = path.len().saturating_sub(1);
                for (i, &st) in path.iter().enumerate() {
                    let slot = if i < last_idx {
                        &mut helper_in_progress[st]
                    } else {
                        &mut helper_completed[st]
                    };
                    if slot.is_none_or(|prev| owner < prev) {
                        *slot = Some(owner);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Pass 2b: fallback for any helper states that were not reached through a direct invocation
    // edge (e.g. root-level synthetic helpers at state 0); only fills `None` slots.
    for (prod_idx, prod) in table.cfg.prods.iter().enumerate() {
        if is_user_nt(prod.lhs).is_some() || prod.rhs.is_empty() {
            continue;
        }
        let fallback_owner = nt_owner[prod.lhs];
        for &s_start in &goto_sources[prod.lhs] {
            if direct_helper_owner.contains_key(&(s_start, prod.lhs)) {
                continue;
            }
            let Some(owner) = user_in_progress[s_start]
                .or(helper_in_progress[s_start])
                .or(user_completed[s_start])
                .or(fallback_owner)
            else {
                continue;
            };
            path.clear();
            let mut cur = s_start;
            let mut ok = true;
            for sym in &prod.rhs {
                let next = match *sym {
                    CfgSym::Term(tid) => match table.actions.get(cur).and_then(|r| r.get(&tid)) {
                        Some(&LrAction::Shift(ns)) => Some(ns),
                        _ => None,
                    },
                    CfgSym::NonTerm(nt_idx) => {
                        table.gotos.get(cur).and_then(|g| g.get(&nt_idx)).copied()
                    }
                };
                if let Some(ns) = next {
                    cur = ns;
                    path.push(ns);
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let reduces_here = table
                .actions
                .get(cur)
                .is_some_and(|row| row.values().any(|&a| a == LrAction::Reduce(prod_idx)));
            if !reduces_here {
                continue;
            }
            let last_idx = path.len().saturating_sub(1);
            for (i, &st) in path.iter().enumerate() {
                let slot = if i < last_idx {
                    &mut helper_in_progress[st]
                } else {
                    &mut helper_completed[st]
                };
                if slot.is_none() {
                    *slot = Some(owner);
                }
            }
        }
    }

    (0..num_states)
        .map(|st| {
            if let Some(nt) = user_in_progress[st].and_then(is_user_nt) {
                return nt.to_owned();
            }
            if let Some(nt) = helper_in_progress[st].and_then(is_user_nt) {
                return nt.to_owned();
            }
            if let Some(nt) = user_completed[st].and_then(is_user_nt) {
                return nt.to_owned();
            }
            if let Some(nt) = helper_completed[st].and_then(is_user_nt) {
                return nt.to_owned();
            }
            if let Some(gotos) = table.gotos.get(st)
                && let Some(nt) = gotos.keys().copied().find_map(is_user_nt)
            {
                return nt.to_owned();
            }
            if let Some(row) = table.actions.get(st) {
                for &act in row.values() {
                    if let LrAction::Reduce(pidx) = act
                        && let Some(p) = table.cfg.prods.get(pidx)
                        && let Some(nt) = nt_owner[p.lhs].and_then(is_user_nt)
                    {
                        return nt.to_owned();
                    }
                }
            }
            start_nt.clone()
        })
        .collect()
}

fn build_resolved_conflict_index(
    table: &LrTable,
    prod_meta: &[GrammarProdMeta],
) -> ResolvedConflictIndex {
    let mut keys: Vec<(String, ResolvedConflictKind)> = Vec::new();
    let mut key_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut cell_map: BTreeMap<(u32, u16), usize> = BTreeMap::new();

    for &cell in &table.resolved_conflicts {
        let meta_label = prod_meta
            .get(cell.reduce_prod)
            .map(|m| m.label.as_str())
            .filter(|s| !s.is_empty());
        let Some(key) = table.resolved_conflict_key(cell, meta_label) else {
            continue;
        };
        let idx = if let Some(&existing) = key_to_idx.get(&key) {
            existing
        } else {
            let next = keys.len();
            key_to_idx.insert(key.clone(), next);
            keys.push((key, cell.kind));
            next
        };
        if let (Ok(s), Ok(t)) = (u32::try_from(cell.state), u16::try_from(cell.lookahead_term)) {
            cell_map.insert((s, t), idx);
        }
    }
    (keys, cell_map)
}

fn build_sync_terms(table: &LrTable) -> BTreeSet<usize> {
    let mut sync = BTreeSet::new();
    // Collect literal keywords/delimiters that can legally start top-level items (valid terminals
    // in state 0 or repeated-item states), excluding punctuation like `,` / `)` / `]`.
    if let Some(row0) = table.actions.first() {
        for &tid in row0.keys() {
            if let CfgTerm::Lit(lit) = &table.cfg.terms[tid]
                && lit
                    .as_bytes()
                    .first()
                    .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'#')
            {
                sync.insert(tid);
            }
        }
    }
    sync
}

#[expect(clippy::too_many_lines, reason = "extracts production metadata from CFG + CoreGrammar")]
fn build_prod_meta(g: &CoreGrammar, table: &LrTable) -> Vec<GrammarProdMeta> {
    // Detect structurally recursive list nonterminals from the CFG itself (zero name guessing!).
    // A nonterminal `N` is a structural list if:
    // - It has an EBNF repetition kind (`Many0`/`Many1`/`Sep0`/`Sep1`), OR
    // - It has >= 1 self-recursive production (referencing `N` in its RHS with arity <= 3) AND
    //   >= 1 non-recursive base production (arity <= 1) AND no production with > 1 `N` reference.
    let num_nts = table.cfg.nonterms.len();
    let mut nt_has_base = vec![false; num_nts];
    let mut nt_has_rec = vec![false; num_nts];
    let mut nt_multi_rec = vec![false; num_nts];
    let mut nt_rec_sep: Vec<Option<String>> = vec![None; num_nts];

    for prod in &table.cfg.prods {
        let lhs = prod.lhs;
        let self_refs = prod
            .rhs
            .iter()
            .filter(|s| matches!(s, CfgSym::NonTerm(nt) if *nt == lhs))
            .count();
        if self_refs == 0 {
            if prod.rhs.len() <= 1 {
                nt_has_base[lhs] = true;
            }
        } else if self_refs == 1 && prod.rhs.len() <= 3 {
            nt_has_rec[lhs] = true;
            if prod.rhs.len() == 3
                && let CfgSym::Term(tid) = prod.rhs[1]
                && let CfgTerm::Lit(lit) = &table.cfg.terms[tid]
            {
                nt_rec_sep[lhs].get_or_insert_with(|| lit.clone());
            }
        } else {
            nt_multi_rec[lhs] = true;
        }
    }

    let mut out = Vec::with_capacity(table.cfg.prods.len());
    for prod in &table.cfg.prods {
        let nt = &table.cfg.nonterms[prod.lhs];
        let ebnf_list = match nt.ebnf_kind {
            EbnfNtKind::Sep0(sep1_nt) => {
                let lit = match table.cfg.nonterms.get(sep1_nt).map(|n| n.ebnf_kind) {
                    Some(EbnfNtKind::Sep1(_, sep_tid)) => match &table.cfg.terms[sep_tid] {
                        CfgTerm::Lit(s) => s.clone(),
                        _ => ",".to_owned(),
                    },
                    _ => ",".to_owned(),
                };
                if nt.trailing_sep {
                    EbnfListKind::SepTrailing(lit)
                } else {
                    EbnfListKind::Sep(lit)
                }
            }
            EbnfNtKind::Sep1(_, sep_tid) => {
                let lit = match &table.cfg.terms[sep_tid] {
                    CfgTerm::Lit(s) => s.clone(),
                    _ => ",".to_owned(),
                };
                EbnfListKind::Sep(lit)
            }
            EbnfNtKind::Many0(_) | EbnfNtKind::Many1(_) => EbnfListKind::Many,
            _ => EbnfListKind::None,
        };
        let is_recursive_list = !matches!(ebnf_list, EbnfListKind::None)
            || (nt_has_base[prod.lhs] && nt_has_rec[prod.lhs] && !nt_multi_rec[prod.lhs]);
        let default_sep = match &ebnf_list {
            EbnfListKind::Sep(s) | EbnfListKind::SepTrailing(s) => Some(s.clone()),
            _ => nt_rec_sep[prod.lhs].clone(),
        };

        let ctor = match &prod.action {
            CfgAction::UserRule {
                rhs:
                    GrammarRhs::Ctor {
                        enum_name, variant, ..
                    }
                    | GrammarRhs::UnitCtor { enum_name, variant },
                ..
            } => Some(format!("{enum_name}::{variant}")),
            _ => None,
        };
        let child_bindings = match &prod.action {
            CfgAction::UserRule { rhs, .. } => {
                find_rule_child_bindings(g, &nt.name, rhs, prod.rhs.len())
            }
            _ => vec![None; prod.rhs.len()],
        };
        let non_lit_count = prod
            .rhs
            .iter()
            .filter(|sym| match sym {
                CfgSym::Term(tid) => !matches!(table.cfg.terms[*tid], CfgTerm::Lit(_)),
                CfgSym::NonTerm(_) => true,
            })
            .count();
        let lit_count = prod.rhs.len().saturating_sub(non_lit_count);
        let prec_arity = if prod.level > 0 && lit_count >= 1 {
            if non_lit_count == 1 {
                PrecArity::Unary
            } else if non_lit_count == 2 {
                PrecArity::Binary
            } else {
                PrecArity::None
            }
        } else {
            PrecArity::None
        };

        out.push(GrammarProdMeta {
            nonterm: nt.name.clone(),
            label: ctor.clone().unwrap_or_else(|| prod.label.clone()),
            ctor,
            child_bindings,
            ebnf_list,
            is_recursive_list,
            default_sep,
            prec_arity,
        });
    }
    out
}

fn find_rule_child_bindings(
    g: &CoreGrammar,
    nt_name: &str,
    rhs: &GrammarRhs,
    rhs_len: usize,
) -> Vec<Option<String>> {
    let matching_rule = g
        .nonterms
        .iter()
        .find(|nt| nt.name == nt_name)
        .and_then(|nt| {
            nt.rules
                .iter()
                .find(|r| &r.rhs == rhs && r.items.len() == rhs_len)
        })
        .or_else(|| {
            g.all_rules()
                .find(|r| &r.rhs == rhs && r.items.len() == rhs_len)
        });
    let Some(rule) = matching_rule else {
        return vec![None; rhs_len];
    };
    rule.items
        .iter()
        .map(|it| match it {
            GrammarItem::Lit(_) => None,
            GrammarItem::TokCap { var, .. }
            | GrammarItem::NonTerm(var)
            | GrammarItem::TypedNonTerm { var, .. }
            | GrammarItem::ByteRead { var, .. } => Some(var.clone()),
            GrammarItem::TokVariant { vars, .. } => vars.first().cloned(),
        })
        .collect()
}

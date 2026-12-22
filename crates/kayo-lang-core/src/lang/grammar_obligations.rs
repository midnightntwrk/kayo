#![forbid(unsafe_code)]
//! Static grammar-obligation, conflict-skeleton, and lexer-boundary analysis over
//! [`CompiledGrammarRuntime`].
//!
//! Separated from [`crate::lang::cst_runtime`] so the runtime parser/lexer tables stay focused
//! on hot-path parsing and formatting while deterministic negative, boundary, and conflict
//! obligation derivation lives in one cohesive analysis module.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use crate::lang::cst_runtime::{
    CompiledGrammarRuntime, CompiledTokDfa, FastDfa, PackedAction, SkipCommentDfa,
};
use crate::lang::grammar_lr::{CfgSym, CfgTerm, LrAction, LrTable, ResolvedConflictKind};

impl CompiledGrammarRuntime {
    /// Synthesizes shortest concrete token-sequence skeletons via BFS over the compiled LALR(1)
    /// automaton reaching each requested positive resolved conflict key.
    ///
    /// Returns `conflict_key -> "<prefix tokens> · <lookahead>"` so `--next` gives agents
    /// concrete syntactic recipes rather than opaque LR state numbers.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "computes shortest NT expansions, LR BFS state prefixes, and conflict skeletons"
    )]
    pub(crate) fn synthesize_lr_conflict_skeletons(
        &self,
        wanted_keys: &BTreeSet<String>,
    ) -> BTreeMap<String, String> {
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
}

pub(super) fn build_comment_overlaps_ws(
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

pub(super) fn build_single_byte_valid(table: &LrTable, tok_dfas: &[CompiledTokDfa]) -> [bool; 256] {
    let mut valid = [false; 256];
    for (b, slot) in valid.iter_mut().enumerate() {
        let byte = u8::try_from(b).unwrap_or(0);
        *slot = (0..table.cfg.terms.len())
            .any(|tid| byte_accepted_by_term(table, tok_dfas, tid, byte));
    }
    valid
}

pub(super) fn compute_formable_merge_hazards(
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
pub(super) fn compute_non_accepting_prefix_tokens(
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

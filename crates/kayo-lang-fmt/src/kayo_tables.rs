#![forbid(unsafe_code)]
//! AOT precompiled static `syntax.kayo` tables (`FMT-21`) embedded via `include_bytes!`.
//!
//! Eliminates cold-start elaboration and `LALR(1)` automaton construction for `kayo-lang` while
//! keeping `syntax.kayo` as the single source of truth:
//! - Binary blob is `wasm32`-clean, deterministic, and decodes in < 1 ms.
//! - Freshness & semantic equality are strictly verified against `semantics/kayo-lang/spec/syntax.kayo`
//!   in unit tests and `kayo hillclimb`
//!   (`UPDATE_KAYO_TABLES=1 cargo test -p kayo-lang-core --lib kayo_lang_static_tables_are_fresh_and_match_syntax_kayo`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use super::generic::{CompiledFormatPolicy, static_user_production_coverage_keys};
#[cfg(test)]
use super::generic::{legacy_ctor_production_labels, reachable_terminal_pairs};
use kayo_lang_core::lang::core_ir::{Assoc, CoreFormatSpec, CoreGrammar};
use kayo_lang_core::lang::cst::GrammarProdMeta;
use kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime;
#[cfg(test)]
use kayo_lang_core::lang::cst_runtime::build_chain_class_terms;
#[cfg(test)]
use kayo_lang_core::lang::grammar_lr::compile_token_dfa;
use kayo_lang_core::lang::grammar_lr::{
    CfgAction, CfgGrammar, CfgNonTerm, CfgProd, CfgSym, CfgTerm, EbnfNtKind, LrAction, LrTable,
    ResolvedConflictCell, ResolvedConflictKind, TokenDfa, TokenDfaState,
};

/// Current format: `KLT3` plus a trailing per-state chain-class section (`FMT-32`).
const MAGIC: &[u8; 4] = b"KLT4";
/// Previous format without chain classes; decoding recomputes them from the action table.
const MAGIC_KLT3: &[u8; 4] = b"KLT3";

/// Embedded precompiled binary tables generated directly from `semantics/kayo-lang/spec/syntax.kayo`.
pub(crate) static KAYO_LANG_TABLES_BIN: &[u8] = include_bytes!("kayo_lang_tables.bin");

/// Precompiled `kayo-lang` CST parser + declarative formatter engine loaded once from static tables.
pub(crate) struct KayoLangEngine {
    /// BLAKE3 digest of `(canon_core_grammar(KayoLang), fmt_policy_blake3)` proving freshness.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "read directly from KLT3 header in production; verified in tests")
    )]
    pub(crate) syntax_digest: [u8; 32],
    /// Exact World-2 `fmt_policy_blake3` for clean-index & CAS invalidation.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "read directly from KLT3 header in production; verified in tests")
    )]
    pub(crate) fmt_policy_blake3: String,
    /// Compiled dense `LALR(1)` + `FastDfa` runtime.
    pub(crate) runtime: Arc<CompiledGrammarRuntime>,
    /// Precompiled integer-indexed `format { ... }` policy.
    pub(crate) policy: Arc<CompiledFormatPolicy>,
    /// Per-production coverage keys of the user-declared `syntax.kayo` productions for `hillclimb`
    /// completeness (derived from the tables' constructor-keyed catalog at decode time).
    pub(crate) user_prod_labels: Vec<String>,
    /// Declared `format { ... }` directive keys (`syntax.kayo`) for `hillclimb` completeness.
    pub(crate) declared_directive_keys: Vec<String>,
    /// Reachable adjacent terminal-class pairs for `hillclimb` completeness.
    pub(crate) reachable_pairs: Vec<(String, String)>,
}

/// Returns the process-global precompiled `KayoLang` engine (`wasm32`-clean, zero cold start).
pub(crate) fn kayo_lang_engine() -> &'static KayoLangEngine {
    static ENGINE: OnceLock<KayoLangEngine> = OnceLock::new();
    ENGINE.get_or_init(|| {
        decode_kayo_lang_tables(KAYO_LANG_TABLES_BIN)
            .expect("embedded kayo_lang_tables.bin must decode cleanly")
    })
}

// Compile-time validation of the embedded `KLT3`/`KLT4` binary header layout (zero runtime cost).
const _: () = {
    assert!(KAYO_LANG_TABLES_BIN.len() >= 38);
    assert!(
        KAYO_LANG_TABLES_BIN[0] == MAGIC[0]
            && KAYO_LANG_TABLES_BIN[1] == MAGIC[1]
            && KAYO_LANG_TABLES_BIN[2] == MAGIC[2]
            && (KAYO_LANG_TABLES_BIN[3] == MAGIC[3] || KAYO_LANG_TABLES_BIN[3] == MAGIC_KLT3[3])
    );
    let policy_len =
        u16::from_le_bytes([KAYO_LANG_TABLES_BIN[36], KAYO_LANG_TABLES_BIN[37]]) as usize;
    assert!(policy_len == 64);
    assert!(38 + policy_len <= KAYO_LANG_TABLES_BIN.len());
};

/// Reads the 32-byte `syntax_digest` directly from the `KLT3` header without decoding tables.
#[must_use]
pub(crate) fn kayo_lang_tables_digest_header() -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&KAYO_LANG_TABLES_BIN[4..36]);
    out
}

/// Reads `fmt_policy_blake3` directly from the `KLT3` header without decoding tables (~10 ns).
#[must_use]
pub(crate) fn kayo_lang_fmt_policy_blake3_header() -> &'static str {
    let len = usize::from(u16::from_le_bytes([
        KAYO_LANG_TABLES_BIN[36],
        KAYO_LANG_TABLES_BIN[37],
    ]));
    std::str::from_utf8(&KAYO_LANG_TABLES_BIN[38..38 + len])
        .expect("embedded KLT3 header fmt_policy_blake3 must be valid UTF-8")
}

/// Computes the deterministic freshness digest for a `CoreGrammar` + its World-2 `format` policy.
#[doc(hidden)]
#[must_use]
pub fn grammar_tables_digest(g: &CoreGrammar) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-lang-static-tables:v1\0");
    h.update(kayo_lang_core::lang::core_hash::canon_core_grammar(g).as_bytes());
    h.update(b"\0policy=");
    h.update(g.fmt_policy_blake3().as_bytes());
    *h.finalize().as_bytes()
}

/// Encodes `g` (compiled from `syntax.kayo`) into the compact deterministic `KLT4` binary format.
#[cfg(test)]
#[must_use]
pub(crate) fn encode_kayo_lang_tables(g: &CoreGrammar) -> Vec<u8> {
    encode_kayo_lang_tables_as(g, *MAGIC)
}

/// Encodes `g` as `magic` (`KLT4`, or the legacy `KLT3` layout without section 14).
#[cfg(test)]
#[must_use]
#[expect(clippy::too_many_lines, reason = "compact self-contained binary encoder")]
fn encode_kayo_lang_tables_as(g: &CoreGrammar, magic: [u8; 4]) -> Vec<u8> {
    let rt = g.runtime_cache.runtime(g);
    let table = &rt.table;
    let mut out = Vec::with_capacity(40_960);

    out.extend_from_slice(&magic);
    out.extend_from_slice(&grammar_tables_digest(g));
    write_str(&mut out, &g.fmt_policy_blake3());

    // 1. Terms
    write_u16(&mut out, table.cfg.terms.len());
    for t in &table.cfg.terms {
        match t {
            CfgTerm::Eof => out.push(0),
            CfgTerm::Lit(s) => {
                out.push(1);
                write_str(&mut out, s);
            }
            CfgTerm::Tok(s) => {
                out.push(2);
                write_str(&mut out, s);
            }
        }
    }

    // 2. Nonterms (names only; synthetic EBNF details are already captured in `prod_meta`)
    write_u16(&mut out, table.cfg.nonterms.len());
    for nt in &table.cfg.nonterms {
        write_str(&mut out, &nt.name);
    }

    // 3. Productions (lhs, actual rhs symbols, flags)
    write_u16(&mut out, table.cfg.prods.len());
    for prod in &table.cfg.prods {
        write_u16(&mut out, prod.lhs);
        write_u16(&mut out, prod.rhs.len());
        for &sym in &prod.rhs {
            let packed = match sym {
                CfgSym::Term(tid) => u32::try_from(tid).unwrap_or(0) << 1,
                CfgSym::NonTerm(nt) => (u32::try_from(nt).unwrap_or(0) << 1) | 1,
            };
            write_varu32(&mut out, packed);
        }
        let mut flags = 0u8;
        if matches!(prod.action, CfgAction::Accept) {
            flags |= 1;
        }
        if matches!(prod.action, CfgAction::UserRule { .. }) {
            flags |= 2;
        }
        out.push(flags);
    }

    // 5. Sparse LALR(1) action rows (row-deduplicated + zigzag-packed varints for ~4x compression)
    let mut unique_rows: Vec<Vec<(u16, u32)>> = Vec::new();
    let mut row_map: BTreeMap<Vec<(u16, u32)>, u16> = BTreeMap::new();
    let mut state_row_ids: Vec<u16> = Vec::with_capacity(table.actions.len());
    for row in &table.actions {
        let mut encoded_row = Vec::with_capacity(row.len());
        for (&tid, &act) in row {
            let packed: u32 = match act {
                LrAction::NonAssocError => 0,
                LrAction::Accept => 1,
                LrAction::Shift(ns) => ((u32::try_from(ns).unwrap_or(0)) << 1) + 2,
                LrAction::Reduce(pidx) => (((u32::try_from(pidx).unwrap_or(0)) << 1) | 1) + 2,
            };
            encoded_row.push((u16::try_from(tid).unwrap_or(0), packed));
        }
        let id = if let Some(&existing) = row_map.get(&encoded_row) {
            existing
        } else {
            let next_id = u16::try_from(unique_rows.len()).unwrap_or(u16::MAX);
            row_map.insert(encoded_row.clone(), next_id);
            unique_rows.push(encoded_row);
            next_id
        };
        state_row_ids.push(id);
    }
    write_u16(&mut out, state_row_ids.len());
    for &rid in &state_row_ids {
        write_varu32(&mut out, u32::from(rid));
    }
    write_u16(&mut out, unique_rows.len());
    for row in &unique_rows {
        write_varu32(&mut out, u32::try_from(row.len()).unwrap_or(0));
        let mut prev_tid = 0u32;
        for &(tid, packed) in row {
            let delta = u32::from(tid) - prev_tid;
            prev_tid = u32::from(tid);
            write_varu32(&mut out, delta);
            write_varu32(&mut out, packed);
        }
    }

    // 6. Sparse LALR(1) goto rows
    write_u16(&mut out, table.gotos.len());
    for row in &table.gotos {
        write_u16(&mut out, row.len());
        for (&nt, &ns) in row {
            write_u16(&mut out, nt);
            write_u16(&mut out, ns);
        }
    }

    // 7. Skip token DFAs
    let mut skip_entries = Vec::new();
    for spec in &g.tokens {
        if !spec.is_skip {
            continue;
        }
        let dfa_opt = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| compile_token_dfa(&spec.pattern).ok());
        if let Some(dfa) = dfa_opt {
            let is_block = spec.scope == "block_comment"
                || spec.name.to_ascii_lowercase().contains("block");
            skip_entries.push((dfa, spec.name.clone(), spec.scope.clone(), is_block));
        }
    }
    write_u16(&mut out, skip_entries.len());
    for (dfa, name, scope, is_block) in &skip_entries {
        write_str(&mut out, name);
        write_str(&mut out, scope);
        out.push(u8::from(*is_block));
        write_token_dfa(&mut out, dfa);
    }

    // 8. Active lexical token DFAs
    let mut active_entries = Vec::new();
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
            active_entries.push((u16::try_from(tid).unwrap_or(0), dfa));
        }
    }
    write_u16(&mut out, active_entries.len());
    for (tid, dfa) in &active_entries {
        write_u16(&mut out, usize::from(*tid));
        write_token_dfa(&mut out, dfa);
    }

    // 9. Merge hazards
    write_u16(&mut out, rt.merge_hazards.len());
    for h in &rt.merge_hazards {
        write_str(&mut out, h);
    }

    // 10. Production metadata (JSON)
    let pm_json = serde_json::to_vec(rt.prod_meta.as_ref()).expect("serialize prod_meta");
    write_u32(&mut out, pm_json.len());
    out.extend_from_slice(&pm_json);

    // 11. World-2 format specification (JSON)
    let fmt_json = serde_json::to_vec(&g.format).expect("serialize format spec");
    write_u32(&mut out, fmt_json.len());
    out.extend_from_slice(&fmt_json);

    // 12. Completeness catalogs (user production labels + reachable terminal ID pairs)
    let prod_labels = legacy_ctor_production_labels(g);
    write_u16(&mut out, prod_labels.len());
    for l in &prod_labels {
        write_str(&mut out, l);
    }
    let pairs = reachable_terminal_pairs(g);
    let term_key_to_id: BTreeMap<String, u16> = table
        .cfg
        .terms
        .iter()
        .enumerate()
        .filter_map(|(tid, t)| {
            let k = match t {
                CfgTerm::Eof => return None,
                CfgTerm::Lit(s) => format!("lit:{s}"),
                CfgTerm::Tok(n) => format!("tok:{n}"),
            };
            Some((k, u16::try_from(tid).unwrap_or(0)))
        })
        .collect();
    write_u16(&mut out, pairs.len());
    for (a, b) in &pairs {
        let ta = term_key_to_id.get(a).copied().unwrap_or(0);
        let tb = term_key_to_id.get(b).copied().unwrap_or(0);
        write_varu32(&mut out, u32::from(ta));
        write_varu32(&mut out, u32::from(tb));
    }

    // 13. Resolved precedence/associativity conflict cells (`KLT2`)
    write_u32(&mut out, table.resolved_conflicts.len());
    for cell in &table.resolved_conflicts {
        write_varu32(&mut out, u32::try_from(cell.state).unwrap_or(0));
        write_varu32(&mut out, u32::try_from(cell.lookahead_term).unwrap_or(0));
        write_varu32(&mut out, u32::try_from(cell.reduce_prod).unwrap_or(0));
        out.push(cell.kind.to_u8());
    }

    // 14. Per-state chain-class terminal sets (`KLT4`, row-deduplicated, delta-packed tids)
    if magic == *MAGIC {
        let chain_terms = build_chain_class_terms(table);
        let mut unique_sets: Vec<&Vec<u16>> = Vec::new();
        let mut set_ids: BTreeMap<&Vec<u16>, u32> = BTreeMap::new();
        let mut state_set_ids = Vec::with_capacity(chain_terms.len());
        for set in &chain_terms {
            let id = *set_ids.entry(set).or_insert_with(|| {
                unique_sets.push(set);
                u32::try_from(unique_sets.len() - 1).unwrap_or(u32::MAX)
            });
            state_set_ids.push(id);
        }
        write_u32(&mut out, state_set_ids.len());
        for id in state_set_ids {
            write_varu32(&mut out, id);
        }
        write_u32(&mut out, unique_sets.len());
        for set in unique_sets {
            write_varu32(&mut out, u32::try_from(set.len()).unwrap_or(0));
            let mut prev = 0u32;
            for &tid in set {
                write_varu32(&mut out, u32::from(tid) - prev);
                prev = u32::from(tid);
            }
        }
    }

    out
}

/// Decodes `KLT4` (or legacy `KLT3`) binary tables back into a ready-to-run [`KayoLangEngine`].
///
/// `KLT3` carries no chain classes; they are recomputed from the decoded action table.
///
/// # Errors
/// Returns an error description if the embedded binary is corrupt or truncated.
#[expect(clippy::too_many_lines, reason = "compact self-contained binary decoder")]
pub(crate) fn decode_kayo_lang_tables(bytes: &[u8]) -> Result<KayoLangEngine, String> {
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    let has_chain_classes = if magic == MAGIC {
        true
    } else if magic == MAGIC_KLT3 {
        false
    } else {
        return Err("invalid kayo_lang_tables.bin magic header".to_owned());
    };
    let mut syntax_digest = [0u8; 32];
    syntax_digest.copy_from_slice(r.take(32)?);
    let fmt_policy_blake3 = r.read_str()?;

    // 1. Terms
    let term_cnt = r.read_u16()?;
    let mut terms = Vec::with_capacity(term_cnt);
    let mut lit_to_term = BTreeMap::new();
    let mut tok_to_term = BTreeMap::new();
    for tid in 0..term_cnt {
        match r.read_u8()? {
            0 => terms.push(CfgTerm::Eof),
            1 => {
                let s = r.read_str()?;
                lit_to_term.insert(s.clone(), tid);
                terms.push(CfgTerm::Lit(s));
            }
            2 => {
                let s = r.read_str()?;
                tok_to_term.insert(s.clone(), tid);
                terms.push(CfgTerm::Tok(s));
            }
            other => return Err(format!("invalid CfgTerm tag {other}")),
        }
    }

    // 2. Nonterms
    let nt_cnt = r.read_u16()?;
    let mut nonterms = Vec::with_capacity(nt_cnt);
    for _ in 0..nt_cnt {
        nonterms.push(CfgNonTerm {
            name: r.read_str()?,
            ast_ty: String::new(),
            ebnf_kind: EbnfNtKind::User,
            trailing_sep: false,
        });
    }

    // 3. Productions (with real `rhs` symbols so BFS conflict skeletons expand true tokens!)
    let prod_cnt = r.read_u16()?;
    let mut prods = Vec::with_capacity(prod_cnt);
    for _ in 0..prod_cnt {
        let lhs = r.read_u16()?;
        let rhs_len = r.read_u16()?;
        let mut rhs = Vec::with_capacity(rhs_len);
        for _ in 0..rhs_len {
            let packed = r.read_varu32()? as usize;
            if (packed & 1) == 0 {
                rhs.push(CfgSym::Term(packed >> 1));
            } else {
                rhs.push(CfgSym::NonTerm(packed >> 1));
            }
        }
        let flags = r.read_u8()?;
        let action = if (flags & 1) != 0 {
            CfgAction::Accept
        } else {
            CfgAction::PassThrough
        };
        prods.push(CfgProd {
            lhs,
            rhs,
            level: 0,
            assoc: Assoc::Left,
            label: String::new(),
            action,
        });
    }
    let first: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nt_cnt];

    // 5. Sparse row-deduplicated actions
    let state_cnt = r.read_u16()?;
    let mut state_row_ids = Vec::with_capacity(state_cnt);
    for _ in 0..state_cnt {
        state_row_ids.push(r.read_varu32()? as usize);
    }
    let unique_cnt = r.read_u16()?;
    let mut unique_rows: Vec<BTreeMap<usize, LrAction>> = Vec::with_capacity(unique_cnt);
    for _ in 0..unique_cnt {
        let row_len = r.read_varu32()? as usize;
        let mut row = BTreeMap::new();
        let mut tid = 0usize;
        for _ in 0..row_len {
            tid += r.read_varu32()? as usize;
            let packed = r.read_varu32()?;
            let act = if packed == 0 {
                LrAction::NonAssocError
            } else if packed == 1 {
                LrAction::Accept
            } else {
                let v = packed - 2;
                if (v & 1) != 0 {
                    LrAction::Reduce((v >> 1) as usize)
                } else {
                    LrAction::Shift((v >> 1) as usize)
                }
            };
            row.insert(tid, act);
        }
        unique_rows.push(row);
    }
    let mut actions = Vec::with_capacity(state_cnt);
    for rid in state_row_ids {
        actions.push(
            unique_rows
                .get(rid)
                .cloned()
                .ok_or_else(|| format!("invalid action row id {rid}"))?,
        );
    }

    // 6. Sparse gotos
    let goto_cnt = r.read_u16()?;
    let mut gotos = Vec::with_capacity(goto_cnt);
    for _ in 0..goto_cnt {
        let row_len = r.read_u16()?;
        let mut row = BTreeMap::new();
        for _ in 0..row_len {
            let nt = r.read_u16()?;
            let ns = r.read_u16()?;
            row.insert(nt, ns);
        }
        gotos.push(row);
    }

    // 7. Skip DFAs
    let skip_cnt = r.read_u16()?;
    let mut skip_dfas = Vec::with_capacity(skip_cnt);
    for _ in 0..skip_cnt {
        let name = r.read_str()?;
        let scope = r.read_str()?;
        let is_block = r.read_u8()? != 0;
        let dfa = read_token_dfa(&mut r)?;
        skip_dfas.push((dfa, name, scope, is_block));
    }

    // 8. Active token DFAs
    let active_cnt = r.read_u16()?;
    let mut active_tok_dfas = Vec::with_capacity(active_cnt);
    for _ in 0..active_cnt {
        let tid = u16::try_from(r.read_u16()?).unwrap_or(0);
        let dfa = read_token_dfa(&mut r)?;
        active_tok_dfas.push((tid, dfa));
    }

    // 9. Merge hazards
    let haz_cnt = r.read_u16()?;
    let mut merge_hazards = BTreeSet::new();
    for _ in 0..haz_cnt {
        merge_hazards.insert(r.read_str()?);
    }

    // 10. Production metadata
    let pm_len = r.read_u32()?;
    let pm_bytes = r.take(pm_len)?;
    let prod_meta: Vec<GrammarProdMeta> =
        serde_json::from_slice(pm_bytes).map_err(|e| format!("decode prod_meta: {e}"))?;

    // 11. Format specification
    let fmt_len = r.read_u32()?;
    let fmt_bytes = r.take(fmt_len)?;
    let format_spec: Option<CoreFormatSpec> =
        serde_json::from_slice(fmt_bytes).map_err(|e| format!("decode format spec: {e}"))?;

    // 12. Completeness catalogs
    let label_cnt = r.read_u16()?;
    let mut user_prod_labels = Vec::with_capacity(label_cnt);
    for _ in 0..label_cnt {
        user_prod_labels.push(r.read_str()?);
    }
    let pair_cnt = r.read_u16()?;
    let mut reachable_pairs = Vec::with_capacity(pair_cnt);
    let term_class = |tid: usize| -> String {
        match terms.get(tid) {
            Some(CfgTerm::Lit(s)) => format!("lit:{s}"),
            Some(CfgTerm::Tok(n)) => format!("tok:{n}"),
            _ => String::new(),
        }
    };
    for _ in 0..pair_cnt {
        let ta = r.read_varu32()? as usize;
        let tb = r.read_varu32()? as usize;
        reachable_pairs.push((term_class(ta), term_class(tb)));
    }

    // 13. Resolved precedence/associativity conflict cells (`KLT2`)
    let rc_cnt = r.read_u32()?;
    let mut resolved_conflicts = Vec::with_capacity(rc_cnt);
    for _ in 0..rc_cnt {
        let state = r.read_varu32()? as usize;
        let lookahead_term = r.read_varu32()? as usize;
        let reduce_prod = r.read_varu32()? as usize;
        let kind_tag = r.read_u8()?;
        let kind = ResolvedConflictKind::from_u8(kind_tag)
            .ok_or_else(|| format!("invalid ResolvedConflictKind tag {kind_tag}"))?;
        resolved_conflicts.push(ResolvedConflictCell {
            state,
            lookahead_term,
            reduce_prod,
            kind,
        });
    }

    // 14. Per-state chain-class terminal sets (`KLT4`)
    let chain_terms = if has_chain_classes {
        let n_states = r.read_u32()?;
        if n_states != state_cnt {
            return Err(format!(
                "chain-class state count {n_states} != action state count {state_cnt}"
            ));
        }
        let mut state_set_ids = Vec::with_capacity(n_states);
        for _ in 0..n_states {
            state_set_ids.push(r.read_varu32()? as usize);
        }
        let set_cnt = r.read_u32()?;
        let mut sets: Vec<Vec<u16>> = Vec::with_capacity(set_cnt.min(state_cnt));
        for _ in 0..set_cnt {
            let len = r.read_varu32()? as usize;
            let mut set = Vec::with_capacity(len.min(term_cnt));
            let mut tid = 0u32;
            for _ in 0..len {
                tid = tid
                    .checked_add(r.read_varu32()?)
                    .ok_or_else(|| "chain-class tid overflow".to_owned())?;
                let t = u16::try_from(tid)
                    .ok()
                    .filter(|&t| usize::from(t) < term_cnt)
                    .ok_or_else(|| format!("chain-class tid {tid} out of range"))?;
                set.push(t);
            }
            sets.push(set);
        }
        let per_state = state_set_ids
            .into_iter()
            .map(|id| {
                sets.get(id)
                    .cloned()
                    .ok_or_else(|| format!("invalid chain-class set id {id}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Some(per_state)
    } else {
        None
    };

    let lr_table = Arc::new(LrTable {
        cfg: CfgGrammar {
            nonterms,
            terms,
            lit_to_term,
            tok_to_term,
            prods,
            nullable: vec![false; nt_cnt],
            first,
            follow: vec![BTreeSet::new(); nt_cnt],
        },
        state_count: state_cnt,
        actions,
        gotos,
        conflicts: Vec::new(),
        resolved_conflicts,
        lexical_clashes: Vec::new(),
        is_ll1: false,
        state_limit_exceeded: false,
    });

    let runtime = CompiledGrammarRuntime::from_static_parts(
        lr_table,
        skip_dfas,
        active_tok_dfas,
        prod_meta,
        merge_hazards,
        chain_terms,
    );
    let policy = Arc::new(CompiledFormatPolicy::from_spec_and_runtime(
        format_spec.as_ref(),
        &runtime,
    ));
    let declared_directive_keys = policy.declared_keys_cloned();
    let user_prod_labels = static_user_production_coverage_keys(&runtime, &user_prod_labels);

    Ok(KayoLangEngine {
        syntax_digest,
        fmt_policy_blake3,
        runtime,
        policy,
        user_prod_labels,
        declared_directive_keys,
        reachable_pairs,
    })
}

#[cfg(test)]
fn write_u16(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&u16::try_from(v).unwrap_or(u16::MAX).to_le_bytes());
}

#[cfg(test)]
fn write_u32(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&u32::try_from(v).unwrap_or(u32::MAX).to_le_bytes());
}

#[cfg(test)]
fn write_varu32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

#[cfg(test)]
fn write_str(out: &mut Vec<u8>, s: &str) {
    write_u16(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

#[cfg(test)]
fn write_token_dfa(out: &mut Vec<u8>, dfa: &TokenDfa) {
    write_u16(out, dfa.start as usize);
    write_u16(out, dfa.states.len());
    for st in &dfa.states {
        out.push(u8::from(st.accept));
        write_u16(out, st.transitions.len());
        for &(lo, hi, next) in &st.transitions {
            out.push(lo);
            out.push(hi);
            write_u16(out, next as usize);
        }
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.pos.checked_add(n).ok_or_else(|| "overflow".to_owned())?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or_else(|| "unexpected EOF in kayo_lang_tables.bin".to_owned())?;
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn read_u16(&mut self) -> Result<usize, String> {
        let b = self.take(2)?;
        Ok(usize::from(u16::from_le_bytes([b[0], b[1]])))
    }

    fn read_u32(&mut self) -> Result<usize, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as usize)
    }

    fn read_varu32(&mut self) -> Result<u32, String> {
        let mut res = 0u32;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            res |= u32::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(res);
            }
            shift += 7;
            if shift >= 35 {
                return Err("corrupt varu32 in kayo_lang_tables.bin".to_owned());
            }
        }
    }

    fn read_str(&mut self) -> Result<String, String> {
        let len = self.read_u16()?;
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|e| format!("invalid UTF-8 in kayo_lang_tables.bin: {e}"))
    }
}

fn read_token_dfa(r: &mut Reader<'_>) -> Result<TokenDfa, String> {
    let start = u32::try_from(r.read_u16()?).unwrap_or(0);
    let state_cnt = r.read_u16()?;
    let mut states = Vec::with_capacity(state_cnt);
    for _ in 0..state_cnt {
        let accept = r.read_u8()? != 0;
        let trans_cnt = r.read_u16()?;
        let mut transitions = Vec::with_capacity(trans_cnt);
        for _ in 0..trans_cnt {
            let lo = r.read_u8()?;
            let hi = r.read_u8()?;
            let next = u32::try_from(r.read_u16()?).unwrap_or(0);
            transitions.push((lo, hi, next));
        }
        states.push(TokenDfaState {
            accept,
            transitions,
        });
    }
    Ok(TokenDfa { start, states })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    #[test]
    fn kayo_lang_grammar_is_conflict_free_lalr1() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let spec_path = repo_root.join("semantics/kayo-lang/spec/kayo.toml");
        let core = kayo_lang_core::lang::elaborate_project_or_path(&spec_path)
            .expect("elaborate self-hosted kayo-lang spec");
        let kayo_lang = core
            .grammars
            .iter()
            .find(|g| g.name == "KayoLang")
            .expect("KayoLang grammar");
        let table = &kayo_lang.runtime_cache.runtime(kayo_lang).table;
        assert!(
            table.conflicts.is_empty(),
            "syntax.kayo has unresolved LALR(1) conflicts: {:#?}",
            table.conflicts
        );
        assert!(!table.state_limit_exceeded, "syntax.kayo LALR(1) state limit exceeded");
        assert!(
            table.lexical_clashes.is_empty(),
            "syntax.kayo has per-state lexical clashes: {:#?}",
            table.lexical_clashes
        );
        eprintln!(
            "KayoLang LALR(1): {} states, {} productions, 0 conflicts",
            table.state_count,
            table.cfg.prods.len()
        );
    }

    #[test]
    #[expect(clippy::disallowed_methods, reason = "leaf crate without kayo-process; test snapshot update switch")]
    fn kayo_lang_static_tables_are_fresh_and_match_syntax_kayo() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let spec_path = repo_root.join("semantics/kayo-lang/spec/kayo.toml");
        let core = kayo_lang_core::lang::elaborate_project_or_path(&spec_path)
            .expect("elaborate self-hosted kayo-lang spec");
        let kayo_lang = core
            .grammars
            .iter()
            .find(|g| g.name == "KayoLang")
            .expect("KayoLang grammar");

        let encoded = encode_kayo_lang_tables(kayo_lang);
        let bin_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("src/kayo_lang_tables.bin");

        if std::env::var_os("UPDATE_KAYO_TABLES").is_some() {
            std::fs::write(&bin_path, &encoded).expect("write kayo_lang_tables.bin");
            eprintln!(
                "Wrote {} ({} bytes)",
                bin_path.display(),
                encoded.len()
            );
            return;
        }

        // A committed legacy `KLT3` blob stays valid until regenerated: it must equal the `KLT3`
        // layout of the same grammar, and its decode recomputes chain classes from the table.
        let committed_expected = if KAYO_LANG_TABLES_BIN.starts_with(MAGIC_KLT3) {
            encode_kayo_lang_tables_as(kayo_lang, *MAGIC_KLT3)
        } else {
            encoded.clone()
        };
        assert_eq!(
            KAYO_LANG_TABLES_BIN,
            committed_expected.as_slice(),
            "kayo_lang_tables.bin is stale relative to semantics/kayo-lang/spec/syntax.kayo! \
             Regenerate with: UPDATE_KAYO_TABLES=1 cargo test -p kayo-lang-fmt --lib kayo_lang_static_tables_are_fresh_and_match_syntax_kayo"
        );
        let decoded = decode_kayo_lang_tables(&encoded).expect("decode tables");
        let fresh = kayo_lang.runtime_cache.runtime(kayo_lang);
        assert_eq!(decoded.syntax_digest, grammar_tables_digest(kayo_lang));
        assert_eq!(decoded.fmt_policy_blake3, kayo_lang.fmt_policy_blake3());
        // Law 3 semantic decode-equality contract: decoded CFG productions and BFS conflict
        // skeletons MUST match freshly compiled runtime (never dummy `Term(0)` / `$` tokens!).
        assert_eq!(
            decoded.runtime.table.cfg.prods.len(),
            fresh.table.cfg.prods.len()
        );
        for (i, (dp, fp)) in decoded
            .runtime
            .table
            .cfg
            .prods
            .iter()
            .zip(fresh.table.cfg.prods.iter())
            .enumerate()
        {
            assert_eq!(dp.lhs, fp.lhs, "prod {i} lhs mismatch");
            assert_eq!(dp.rhs, fp.rhs, "prod {i} rhs mismatch");
        }
        let sample_conflicts: BTreeSet<String> = decoded
            .runtime
            .positive_resolved_conflict_keys()
            .into_iter()
            .take(16)
            .collect();
        let dec_skels = decoded
            .runtime
            .synthesize_lr_conflict_skeletons(&sample_conflicts);
        let fresh_skels = fresh.synthesize_lr_conflict_skeletons(&sample_conflicts);
        assert_eq!(dec_skels, fresh_skels, "decoded vs fresh LR conflict skeletons drifted");
        for (k, v) in &dec_skels {
            assert!(
                !v.contains(" $ ") && !v.starts_with("$ "),
                "skeleton for `{k}` expanded dummy EOF `$` token: `{v}`"
            );
        }
        eprintln!(
            "kayo_lang_tables.bin verified fresh: {} bytes ({} prods, {} states)",
            encoded.len(),
            decoded.runtime.prod_meta.len(),
            decoded.runtime.table.state_count
        );
    }

    #[test]
    fn klt3_and_klt4_decode_to_identical_chain_classes() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let spec_path = repo_root.join("semantics/kayo-lang/spec/kayo.toml");
        let core = kayo_lang_core::lang::elaborate_project_or_path(&spec_path)
            .expect("elaborate self-hosted kayo-lang spec");
        let kayo_lang = core
            .grammars
            .iter()
            .find(|g| g.name == "KayoLang")
            .expect("KayoLang grammar");
        let v4 = decode_kayo_lang_tables(&encode_kayo_lang_tables(kayo_lang)).expect("KLT4");
        let v3 = decode_kayo_lang_tables(&encode_kayo_lang_tables_as(kayo_lang, *MAGIC_KLT3))
            .expect("KLT3");
        let embedded = decode_kayo_lang_tables(KAYO_LANG_TABLES_BIN).expect("embedded");
        let fresh = kayo_lang.runtime_cache.runtime(kayo_lang);
        for rt in [&v4.runtime, &v3.runtime, &embedded.runtime] {
            assert_eq!(rt.lex_class, fresh.lex_class);
            assert_eq!(rt.chain_class, fresh.chain_class);
            assert_eq!(rt.chain_widens, fresh.chain_widens);
            assert_eq!(rt.universal_class, fresh.universal_class);
        }
        let mut truncated = encode_kayo_lang_tables(kayo_lang);
        truncated.truncate(truncated.len() - 1);
        assert!(decode_kayo_lang_tables(&truncated).is_err());
    }
}

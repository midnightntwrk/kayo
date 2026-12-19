#![forbid(unsafe_code)]
//! Unified `[[waiver]]` reconciliation, host-side `[[fmt_pattern]]` matching over `SyntaxArena`,
//! harness-bound World-2 `[[obligation]] query` evaluation, and the `Obligation × Leg` matrix.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::lang::core_eval::{EvalOutcome, Val, eval_query_by_name};
use crate::lang::core_hash::hub_interface_digest;
use crate::lang::core_ir::{CoreProgram, TypeExpr};
use crate::lang::coverage::{CoverageConfig, CoverageSchema, RichCaseCoverage};
use crate::lang::cst::{GRAMMAR_EOF_KIND, GrammarCstResult};
use crate::lang::fmt::FmtTriviaShape;
use crate::lang::fmt::generic::{
    CompiledFormatPolicy, FmtDirectiveKind, PF_BLOCK, PF_CHAIN, PF_EBNF_SEP, PF_INLINE,
    PF_LINE_NT, PF_SOFT_LINE, PF_STEERABLE, PF_TIGHT,
};
use crate::lang::fmt::lint::{arena_token_leading_fmt_toggle, arena_token_trailing_fmt_toggle};
use crate::lang::prove::is_law_proved_for_waiver;
use crate::lang::syntax_tree::{NodeId, SyntaxArena, TokenId};
use crate::lang::trivia::TriviaKind;

use super::{CaseAuditEntry, LegCellStatus, ObligationRow, ProofLawRow, ProofLeanRow};

/// Scope of a unified `[[waiver]]` entry in `hillclimb.toml`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum WaiverScope {
    /// Single obligation ID (`item = "..."`).
    #[default]
    Item,
    /// Hub-scoped depth-2 waiver (`family`, `target`, `edges`, `digest`).
    Hub,
}

/// Edge direction filter for a hub-scoped `[[waiver]]`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum HubEdges {
    /// Self-edges only (`target -> target`).
    #[serde(rename = "self")]
    SelfOnly,
    /// Outgoing edges (`target -> *`).
    Out,
    /// Incoming edges (`* -> target`).
    In,
    /// Both incoming and outgoing edges (`target -> *` or `* -> target`).
    #[default]
    Both,
}

/// Evidence standing lattice for a `[[waiver]]` (never confuses PBT with a formal proof).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum WaiverStanding {
    /// Text-only waiver (requires human sign-off / review).
    Text,
    /// References an existing World-1 `law` that is not yet proved.
    Connected,
    /// References a law checked dynamically on runs (never promoted to `Proved`).
    CheckedOnRuns,
    /// Backed by a non-vacuous Z3 `Proved` (with base-case for `Steps`) or zero-`sorry` Lean proof.
    Proved,
}

/// Unified `[[waiver]]` declaration in `hillclimb.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct WaiverSpec {
    /// Check kind (default `"obligation"`).
    pub check: String,
    /// Single-item or hub-scoped waiver.
    pub scope: WaiverScope,
    /// Single obligation ID (required when `scope == Item`).
    pub item: Option<String>,
    /// Optional World-1 `law` name backing `standing = "proved"`.
    pub law: Option<String>,
    /// Coverage family for `scope == Hub` (`"syntax_paths" | "call_edges" | "rule_windows" | "effect_edges"`).
    pub family: Option<String>,
    /// Hub target name (e.g. `"KExpr"`, `"eval_expr"`, `"Cpu"`).
    pub target: Option<String>,
    /// Edge direction filter for `scope == Hub`.
    pub edges: HubEdges,
    /// Pinned 1-hop `hub_interface_digest` for `scope == Hub`.
    pub digest: Option<String>,
    /// Replacement World-2 query names verifying the hub's critical paths.
    pub queries: Vec<String>,
    /// Explicit corpus cases covering the hub's critical paths.
    pub cases: Vec<String>,
    /// Human-readable justification.
    pub reason: String,
}

/// Reconciled audit row for one `[[waiver]]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WaiverAuditRow {
    /// Human-readable identifier (`item` or `hub:<family>:<target>`).
    pub id: String,
    /// Waiver scope (`item` or `hub`).
    pub scope: WaiverScope,
    /// Computed evidence standing.
    pub standing: WaiverStanding,
    /// Number of uncovered obligations matched and placed into the `waived` bucket (never shrinking `total`).
    pub matched_obligations: usize,
    /// `true` if a single-item waiver's target WAS covered by a `Holds` case (auto-lapse failure!).
    pub auto_lapsed: bool,
    /// `true` if a hub waiver's pinned 1-hop digest differs from the current spec (stale failure!).
    pub stale_digest: bool,
    /// Current live 1-hop digest (populated for `scope == Hub`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub current_digest: Option<String>,
    /// Concise diagnostic note.
    pub detail: String,
}

/// Reconciles all `[[waiver]]` entries against the active obligation universe and hit set.
///
/// Returns `(waived_obligation_ids, audit_rows, gate_failures)`.
#[must_use]
pub fn reconcile_waivers(
    program: &CoreProgram,
    waivers: &[WaiverSpec],
    universe: &BTreeSet<String>,
    hits: &BTreeSet<String>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> (BTreeSet<String>, Vec<WaiverAuditRow>, Vec<String>) {
    let mut waived_ids = BTreeSet::new();
    let mut rows = Vec::new();
    let mut failures = Vec::new();

    for w in waivers {
        let standing = compute_waiver_standing(program, w, z3_laws, lean_theorems);
        match w.scope {
            WaiverScope::Item => {
                let item = w.item.clone().unwrap_or_default();
                let auto_lapsed = !item.is_empty() && hits.contains(&item);
                let mut matched = 0usize;
                if auto_lapsed {
                    failures.push(format!(
                        "Waiver `{item}` auto-lapsed: obligation is now covered by a Holds case (remove stale [[waiver]])"
                    ));
                } else if !item.is_empty() && universe.contains(&item) {
                    waived_ids.insert(item.clone());
                    matched = 1;
                }
                rows.push(WaiverAuditRow {
                    id: item,
                    scope: WaiverScope::Item,
                    standing,
                    matched_obligations: matched,
                    auto_lapsed,
                    stale_digest: false,
                    current_digest: None,
                    detail: w.reason.clone(),
                });
            }
            WaiverScope::Hub => {
                let family = w.family.as_deref().unwrap_or("");
                let target = w.target.as_deref().unwrap_or("");
                let id = format!("hub:{family}:{target}");
                let live_digest = hub_interface_digest(program, family, target);
                let stale_digest = w.digest.as_deref() != Some(live_digest.as_str());
                if stale_digest {
                    failures.push(format!(
                        "Hub waiver `{id}` digest is stale (pinned {:?}, current `{live_digest}`): re-audit hub and update digest",
                        w.digest
                    ));
                }
                let mut matched = 0usize;
                for obl in universe {
                    if !hits.contains(obl) && hub_waiver_matches_obligation(family, target, w.edges, obl)
                    {
                        if !stale_digest {
                            waived_ids.insert(obl.clone());
                        }
                        matched += 1;
                    }
                }
                rows.push(WaiverAuditRow {
                    id,
                    scope: WaiverScope::Hub,
                    standing,
                    matched_obligations: matched,
                    auto_lapsed: false,
                    stale_digest,
                    current_digest: Some(live_digest),
                    detail: w.reason.clone(),
                });
            }
        }
    }

    (waived_ids, rows, failures)
}

fn compute_waiver_standing(
    program: &CoreProgram,
    w: &WaiverSpec,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> WaiverStanding {
    let Some(law_name) = w.law.as_deref() else {
        return WaiverStanding::Text;
    };
    if is_law_proved_for_waiver(program, law_name, z3_laws, lean_theorems) {
        return WaiverStanding::Proved;
    }
    if program.laws.iter().any(|l| l.name == law_name) {
        WaiverStanding::Connected
    } else {
        WaiverStanding::Text
    }
}

fn hub_waiver_matches_obligation(
    family: &str,
    target: &str,
    edges: HubEdges,
    obligation_id: &str,
) -> bool {
    if target.is_empty() {
        return false;
    }
    let Some((prefix, rest)) = obligation_id.split_once("::") else {
        return false;
    };
    let expected_prefix = match family {
        "syntax_paths" => "syntax_path",
        "call_edges" => "call_edge",
        "rule_windows" => "rule_win",
        "effect_edges" => "effect_edge",
        _ => return false,
    };
    if prefix != expected_prefix {
        return false;
    }
    let Some((lhs, rhs)) = rest.split_once("->") else {
        return false;
    };
    let lhs_hit = lhs == target || lhs.contains(&format!("::{target}::")) || lhs.starts_with(&format!("{target}::"));
    let rhs_hit = rhs == target || rhs.contains(&format!("::{target}::")) || rhs.starts_with(&format!("{target}::"));
    match edges {
        HubEdges::SelfOnly => lhs_hit && rhs_hit,
        HubEdges::Out => lhs_hit,
        HubEdges::In => rhs_hit,
        HubEdges::Both => lhs_hit || rhs_hit,
    }
}

/// Token-level matcher for a host-side `[[fmt_pattern]]` rule over [`SyntaxArena`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FmtTokenMatcher {
    /// Required exact non-trivia token text (optional).
    pub text: Option<String>,
    /// Required leading trivia shapes (e.g. `"own_line_comment"`, `"newline_block_comment"`, `"fmt_off_own_line"`, `"blank_line"`, `"eof_comment"`).
    pub leading: Vec<String>,
    /// Required trailing trivia shapes (e.g. `"trailing_line_comment"`, `"inline_block_comment"`, `"fmt_off_trailing"`).
    pub trailing: Vec<String>,
}

/// Host-side `[[fmt_pattern]]` declaration in `hillclimb.toml` (zero new `.kayo` syntax!).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FmtPatternSpec {
    /// Unique pattern obligation ID (e.g. `"fmt-pat:newline-block-in-steerable"`).
    pub id: String,
    /// Optional human description.
    pub description: String,
    /// Optional grammar name filter (defaults to active formatter grammar).
    pub grammar: Option<String>,
    /// Optional enclosing `format { ... }` directive filter (`"block"`, `"steerable"`, `"chain"`, ...).
    pub directive: Option<String>,
    /// Optional enclosing production label filter (e.g. `"KExpr::Pipe"`).
    pub node: Option<String>,
    /// Optional token + trivia matcher inside the matched node/directive.
    pub token: Option<FmtTokenMatcher>,
    /// Optional literal substring that must appear inside the matched node's full text.
    pub contains: Option<String>,
    /// Minimum distinct `Holds` corpus cases matching this pattern (default `1`).
    pub min_hits: Option<usize>,
}

/// Evaluates whether a single parsed [`GrammarCstResult`] matches `pat` over its [`SyntaxArena`].
#[must_use]
pub(crate) fn match_fmt_pattern_in_cst(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    pat: &FmtPatternSpec,
) -> bool {
    let target_dir = pat.directive.as_deref().and_then(parse_directive_kind);
    if pat.directive.is_some() && target_dir.is_none() {
        return false;
    }
    let mut active_dirs = Vec::with_capacity(16);
    walk_fmt_pattern(
        cst,
        policy,
        cst.arena.root,
        pat,
        target_dir,
        false,
        &mut active_dirs,
    )
}

/// Evaluates a host-side `[[fmt_pattern]]` directly against a `.kayo` source string.
#[must_use]
pub fn match_fmt_pattern_in_kayo_source(src: &str, pat: &FmtPatternSpec) -> bool {
    let cst = crate::lang::fmt::parse_kayo_cst(src);
    if !cst.is_ok() {
        return false;
    }
    match_fmt_pattern_in_cst(&cst, crate::lang::fmt::kayo_lang_policy(), pat)
}

/// Evaluates a host-side `[[fmt_pattern]]` directly against any user-defined [`CoreGrammar`] source.
#[must_use]
pub fn match_fmt_pattern_in_grammar_source(
    grammar: &crate::lang::core_ir::CoreGrammar,
    src: &str,
    pat: &FmtPatternSpec,
) -> bool {
    let cst = crate::lang::cst::parse_grammar_cst_resilient(grammar, src);
    if !cst.is_ok() {
        return false;
    }
    let policy = crate::lang::fmt::generic::cached_format_policy_for(grammar);
    match_fmt_pattern_in_cst(&cst, &policy, pat)
}

fn parse_directive_kind(name: &str) -> Option<FmtDirectiveKind> {
    match name {
        "block" => Some(FmtDirectiveKind::Block),
        "inline" => Some(FmtDirectiveKind::Inline),
        "line" => Some(FmtDirectiveKind::Line),
        "soft_line" => Some(FmtDirectiveKind::SoftLine),
        "blank_line" => Some(FmtDirectiveKind::BlankLine),
        "chain" => Some(FmtDirectiveKind::Chain),
        "group" => Some(FmtDirectiveKind::Group),
        "steerable" => Some(FmtDirectiveKind::Steerable),
        "tight" => Some(FmtDirectiveKind::Tight),
        _ => None,
    }
}

fn walk_fmt_pattern(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    pat: &FmtPatternSpec,
    target_dir: Option<FmtDirectiveKind>,
    in_matching_node: bool,
    active_dirs: &mut Vec<FmtDirectiveKind>,
) -> bool {
    let arena = &cst.arena;
    let n = *arena.node(node);
    let saved_len = active_dirs.len();
    let mut node_matches = in_matching_node;

    if let Some((prod_idx, pf)) = policy.prod_info_for(n.kind) {
        let flags = pf.flags;
        if (flags & PF_BLOCK) != 0 {
            active_dirs.push(FmtDirectiveKind::Block);
        }
        if (flags & PF_INLINE) != 0 {
            active_dirs.push(FmtDirectiveKind::Inline);
        }
        if (flags & PF_LINE_NT) != 0 {
            active_dirs.push(FmtDirectiveKind::Line);
        }
        if (flags & PF_SOFT_LINE) != 0 {
            active_dirs.push(FmtDirectiveKind::SoftLine);
        }
        if (flags & PF_CHAIN) != 0 {
            active_dirs.push(FmtDirectiveKind::Chain);
        }
        if pf.group_mask != 0 {
            active_dirs.push(FmtDirectiveKind::Group);
        }
        if (flags & (PF_STEERABLE | PF_EBNF_SEP)) != 0 {
            active_dirs.push(FmtDirectiveKind::Steerable);
        }
        if (flags & PF_TIGHT) != 0 {
            active_dirs.push(FmtDirectiveKind::Tight);
        }
        if let Some(want_node) = pat.node.as_deref()
            && let Some(meta) = cst.prod_meta.get(prod_idx)
            && (meta.label == want_node
                || meta.nonterm == want_node
                || meta.ctor.as_deref() == Some(want_node))
        {
            node_matches = true;
        }
    }

    let dir_ok = target_dir.is_none_or(|d| active_dirs.contains(&d));
    let node_ok = pat.node.is_none() || node_matches;
    let contains_ok = pat
        .contains
        .as_deref()
        .is_none_or(|needle| arena.node_full_text(node).contains(needle));

    if pat.token.is_none() && dir_ok && node_ok && contains_ok {
        active_dirs.truncate(saved_len);
        return true;
    }

    for &ch in arena.node_children(node) {
        if let Some(cid) = ch.as_node() {
            if walk_fmt_pattern(cst, policy, cid, pat, target_dir, node_matches, active_dirs) {
                active_dirs.truncate(saved_len);
                return true;
            }
        } else if let Some(tid) = ch.as_token()
            && dir_ok
            && node_ok
            && contains_ok
            && let Some(tm) = &pat.token
            && token_matches_fmt_pattern(arena, tid, tm)
        {
            active_dirs.truncate(saved_len);
            return true;
        }
    }

    active_dirs.truncate(saved_len);
    false
}

fn token_matches_fmt_pattern(arena: &SyntaxArena, tok: TokenId, tm: &FmtTokenMatcher) -> bool {
    let t = *arena.token(tok);
    if let Some(want_text) = tm.text.as_deref()
        && arena.token_text(tok) != want_text
    {
        return false;
    }
    if !tm.leading.is_empty() {
        let mut lead_shapes = BTreeSet::new();
        if t.kind == GRAMMAR_EOF_KIND {
            if arena.token_leading(tok).iter().any(|tr| tr.is_comment()) {
                lead_shapes.insert(FmtTriviaShape::EofComment.name());
            }
            if arena_token_leading_fmt_toggle(arena, tok) == Some(true) {
                lead_shapes.insert(FmtTriviaShape::FmtOffOwnLine.name());
            }
        } else {
            if t.has_leading_blank_line() {
                lead_shapes.insert(FmtTriviaShape::BlankLine.name());
            }
            if t.has_leading_comment() {
                if arena_token_leading_fmt_toggle(arena, tok) == Some(true) {
                    lead_shapes.insert(FmtTriviaShape::FmtOffOwnLine.name());
                }
                for tr in arena.token_leading(tok) {
                    match tr.kind {
                        TriviaKind::LineComment => {
                            lead_shapes.insert(FmtTriviaShape::OwnLineComment.name());
                        }
                        TriviaKind::BlockComment => {
                            lead_shapes.insert(FmtTriviaShape::NewlineBlockComment.name());
                        }
                        TriviaKind::Whitespace | TriviaKind::Newline => {}
                    }
                }
            }
        }
        if !tm.leading.iter().all(|req| lead_shapes.contains(req.as_str())) {
            return false;
        }
    }
    if !tm.trailing.is_empty() {
        let mut trail_shapes = BTreeSet::new();
        if t.has_trailing_comment() {
            if arena_token_trailing_fmt_toggle(arena, tok) == Some(true) {
                trail_shapes.insert(FmtTriviaShape::FmtOffTrailing.name());
            }
            for tr in arena.token_trailing(tok) {
                match tr.kind {
                    TriviaKind::LineComment => {
                        trail_shapes.insert(FmtTriviaShape::TrailingLineComment.name());
                    }
                    TriviaKind::BlockComment => {
                        trail_shapes.insert(FmtTriviaShape::InlineBlockComment.name());
                    }
                    TriviaKind::Whitespace | TriviaKind::Newline => {}
                }
            }
        }
        if !tm
            .trailing
            .iter()
            .all(|req| trail_shapes.contains(req.as_str()))
        {
            return false;
        }
    }
    true
}

/// Validates statically that a World-2 `query` referenced by an `[[obligation]]` exists in
/// `program` and is compatible with `driver` (`Trace<M>` queries require a trace-producing driver;
/// outcome/source queries work on all drivers).
///
/// # Errors
/// Returns a concise diagnostic string if the query is missing, does not return `Bool`, or
/// requires a `Trace<M>` on an outcome-only driver.
pub fn validate_obligation_query_for_driver(
    program: &CoreProgram,
    query_name: &str,
    driver: &str,
) -> Result<(), String> {
    let Some(q) = program.queries.iter().find(|q| q.name == query_name) else {
        return Err(format!(
            "obligation references unknown World-2 query `{query_name}`"
        ));
    };
    if q.ret_ty != TypeExpr::Bool {
        return Err(format!(
            "obligation query `{query_name}` must return `Bool`, found `{:?}`",
            q.ret_ty
        ));
    }
    let needs_trace = q
        .params
        .iter()
        .any(|p| matches!(p.ty, TypeExpr::Trace(_)));
    let driver_produces_trace = matches!(driver, "kayo-tests" | "trace" | "machine");
    if needs_trace && !driver_produces_trace {
        return Err(format!(
            "obligation query `{query_name}` requires a `Trace<M>` parameter, which is unsupported on outcome-only driver `{driver}`"
        ));
    }
    Ok(())
}

/// Evaluates a harness-bound World-2 `query` obligation over `holds_cases`:
/// - When `required_cases` is non-empty (**per-case claim mode**): EVERY listed case must exist,
///   have determination `Holds`, AND satisfy `query(source) == Bool(true)`.
/// - When `required_cases` is empty (**corpus existential mode**): at least `min_hits` (default `1`)
///   `Holds` cases must satisfy `query(source) == Bool(true)` (deterministic witness order).
#[must_use]
pub fn evaluate_query_obligation(
    program: &CoreProgram,
    query_name: &str,
    required_cases: &[String],
    min_hits: usize,
    cases: &[CaseAuditEntry],
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> (bool, Vec<String>, Vec<String>) {
    let min_req = min_hits.max(1);
    let mut matched = Vec::new();
    let mut missing = Vec::new();

    if !required_cases.is_empty() {
        for cid in required_cases {
            let Some(case) = cases.iter().find(|c| c.id == *cid) else {
                missing.push(format!("case:{cid} (not found)"));
                continue;
            };
            if !case.parity_ok || case.outcome_kind == "waived" {
                missing.push(format!("case:{cid} (not Holds)"));
                continue;
            }
            match eval_query_by_name(
                program,
                query_name,
                vec![Val::Str(case.source.clone())],
                wasm_hooks,
            ) {
                EvalOutcome::Finished(Val::Bool(true)) => {
                    matched.push(format!("query:{query_name}@{cid}"));
                }
                EvalOutcome::Finished(Val::Bool(false)) => {
                    missing.push(format!("query:{query_name}@{cid} (returned false)"));
                }
                other => {
                    missing.push(format!("query:{query_name}@{cid} ({other:?})"));
                }
            }
        }
        return (missing.is_empty(), matched, missing);
    }

    // Corpus existential mode over deterministic sorted Holds cases.
    let mut sorted_cases: Vec<&CaseAuditEntry> = cases
        .iter()
        .filter(|c| c.parity_ok && c.outcome_kind != "waived" && !c.source.trim().is_empty())
        .collect();
    sorted_cases.sort_by(|a, b| a.id.cmp(&b.id));
    for case in sorted_cases {
        if let EvalOutcome::Finished(Val::Bool(true)) = eval_query_by_name(
            program,
            query_name,
            vec![Val::Str(case.source.clone())],
            wasm_hooks,
        ) {
            matched.push(format!("query:{query_name}@{id}", id = case.id));
        }
    }
    if matched.len() < min_req {
        missing.push(format!(
            "query:{query_name} ({}/{} hits)",
            matched.len(),
            min_req
        ));
    }
    (matched.len() >= min_req, matched, missing)
}

/// One row of the `Obligation × Leg` differential coverage matrix (zero instrumentation on
/// non-`CoreEval` legs!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationLegRow {
    /// Obligation ID.
    pub obligation_id: String,
    /// Corpus case IDs that witnessed this obligation (with determination `Holds` on reference).
    pub covered_by: Vec<String>,
    /// Per-leg boolean: `true` iff `∃ C ∈ covered_by. C.legs[leg] ∈ {Agree, StaticRefusalAgree}`.
    pub leg_covered: BTreeMap<String, bool>,
}

/// Computes the `Obligation × Leg` differential coverage matrix by relational join over
/// `(obligation -> witness cases)` and `(case -> leg verdicts)` with ZERO extra execution!
#[must_use]
pub fn build_obligation_leg_matrix(
    obligations: &[ObligationRow],
    per_case_rich: &BTreeMap<String, RichCaseCoverage>,
    cases: &[CaseAuditEntry],
    leg_names: &[String],
) -> Vec<ObligationLegRow> {
    let case_by_id: BTreeMap<&str, &CaseAuditEntry> =
        cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let mut rows = Vec::new();

    // 1. Declared `[[obligation]]` rows.
    for ob in obligations {
        let mut witnesses: BTreeSet<String> = BTreeSet::new();
        for m in &ob.matched {
            if let Some(cid) = m.strip_prefix("case:") {
                witnesses.insert(cid.to_owned());
            } else if let Some((_, cid)) = m.rsplit_once('@') {
                witnesses.insert(cid.to_owned());
            }
        }
        let covered_by: Vec<String> = witnesses.into_iter().collect();
        let leg_covered = compute_leg_join(&covered_by, &case_by_id, leg_names);
        rows.push(ObligationLegRow {
            obligation_id: ob.id.clone(),
            covered_by,
            leg_covered,
        });
    }

    // 2. Dynamic World-1 obligations witnessed by `per_case_rich`.
    let mut obl_to_cases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (cid, rich) in per_case_rich {
        for oid in rich.hit_obligation_ids() {
            obl_to_cases.entry(oid).or_default().insert(cid.clone());
        }
    }
    for (oid, cids) in obl_to_cases {
        let covered_by: Vec<String> = cids.into_iter().collect();
        let leg_covered = compute_leg_join(&covered_by, &case_by_id, leg_names);
        rows.push(ObligationLegRow {
            obligation_id: oid,
            covered_by,
            leg_covered,
        });
    }

    rows
}

fn compute_leg_join(
    witness_cases: &[String],
    case_by_id: &BTreeMap<&str, &CaseAuditEntry>,
    leg_names: &[String],
) -> BTreeMap<String, bool> {
    let mut out = BTreeMap::new();
    for leg in leg_names {
        let covered = witness_cases.iter().any(|cid| {
            case_by_id.get(cid.as_str()).is_some_and(|c| {
                c.legs.get(leg).is_some_and(|cell| {
                    matches!(
                        cell.status,
                        LegCellStatus::Agree | LegCellStatus::StaticRefusalAgree
                    )
                })
            })
        });
        out.insert(leg.clone(), covered);
    }
    out
}

/// Coverage-feedback helper for coverage-guided fuzzing: returns uncovered obligation IDs
/// from a sealed [`CoreProgram`], `[coverage]` config, and merged [`RichCaseCoverage`].
#[must_use]
pub fn uncovered_obligations_for_fuzzing(
    program: &CoreProgram,
    cfg: &CoverageConfig,
    merged: &RichCaseCoverage,
) -> Vec<String> {
    let schema = CoverageSchema::from_program(program);
    merged.uncovered_obligations(&schema, cfg)
}

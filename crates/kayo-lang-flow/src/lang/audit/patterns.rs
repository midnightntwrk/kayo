#![forbid(unsafe_code)]
//! Unified `[[waiver]]` reconciliation, host-side `[[fmt_pattern]]` matching over `SyntaxArena`,
//! harness-bound World-2 `[[obligation]] query` evaluation, and the `Obligation × Leg` matrix.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::lang::core_eval::{EvalOutcome, Val, eval_query_by_name};
use crate::lang::core_hash::hub_interface_digest;
use crate::lang::core_ir::{CoreProgram, TypeExpr};
use crate::lang::coverage::{
    BranchOwner, CoverageConfig, CoverageSchema, FnBranchMode, RichCaseCoverage, branch_records,
    guard_mcdc_id,
};
use crate::lang::cst::GrammarCstResult;
use crate::lang::fmt::FmtTriviaShape;
use crate::lang::fmt::generic::{
    CompiledFormatPolicy, DirectiveMask, FmtDirectiveKind, child_binding_directive,
    scoped_node_directives, token_trivia_shapes,
};
use crate::lang::syntax_tree::{NodeId, SyntaxArena, TokenId};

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
    /// Cases and reasons of the soundness faults of the replacement queries.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub soundness_faults: Vec<String>,
    /// Concise diagnostic note.
    pub detail: String,
}

impl WaiverAuditRow {
    /// Whether reconciliation refused this waiver for a reason other than auto-lapse or a stale digest.
    ///
    /// A valid hub waiver may match zero obligations, so a hub is rejected only if a gate failure names it.
    #[must_use]
    pub fn is_rejected(&self, gate_failures: &[String]) -> bool {
        if self.matched_obligations > 0 || self.auto_lapsed || self.stale_digest {
            return false;
        }
        match self.scope {
            WaiverScope::Item => true,
            WaiverScope::Hub => {
                let hub = format!("Hub waiver `{}` ", self.id);
                let law = format!("Waiver `{}` ", self.id);
                gate_failures
                    .iter()
                    .any(|f| f.starts_with(&hub) || f.starts_with(&law))
            }
        }
    }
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
    reconcile_waivers_with_cases(
        program,
        waivers,
        universe,
        hits,
        z3_laws,
        lean_theorems,
        &[],
        &BTreeMap::new(),
    )
}

/// Full waiver reconciliation that also validates hub replacement `cases` and `queries`
/// against live corpus `cases` and `wasm_hooks`, rejects unknown/typo waiver targets, and
/// enforces target-relevant proof standing.
///
/// Unqualified `fmt-lr:*` obligations are attributed to no formatter, so `fmt_lr` hub waivers
/// match only mode-qualified ids; use [`reconcile_waivers_with_fmt_mode`] to supply the mode.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "forwards every reconciliation input"
)]
pub fn reconcile_waivers_with_cases(
    program: &CoreProgram,
    waivers: &[WaiverSpec],
    universe: &BTreeSet<String>,
    hits: &BTreeSet<String>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
    cases: &[CaseAuditEntry],
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> (BTreeSet<String>, Vec<WaiverAuditRow>, Vec<String>) {
    reconcile_waivers_with_fmt_mode(
        program,
        waivers,
        universe,
        hits,
        z3_laws,
        lean_theorems,
        cases,
        wasm_hooks,
        None,
    )
}

/// [`reconcile_waivers_with_cases`] with the formatter completeness mode (`kayo-dsl-fmt`,
/// `grammar:<name>`, or a `+`-joined combination) that produced the `fmt-lr:*` obligations.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "validates item/hub targets, digests, replacement evidence, and proof standing"
)]
pub fn reconcile_waivers_with_fmt_mode(
    program: &CoreProgram,
    waivers: &[WaiverSpec],
    universe: &BTreeSet<String>,
    hits: &BTreeSet<String>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
    cases: &[CaseAuditEntry],
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
    fmt_mode: Option<&str>,
) -> (BTreeSet<String>, Vec<WaiverAuditRow>, Vec<String>) {
    let mut waived_ids = BTreeSet::new();
    let mut rows = Vec::new();
    let mut failures = Vec::new();

    for w in waivers {
        let mut law_valid = true;
        if let Some(law_name) = w.law.as_deref() {
            let law_exists = program.laws.iter().any(|l| l.name == law_name)
                || lean_theorems.iter().any(|t| t.theorem_name == law_name);
            if !law_exists {
                law_valid = false;
                let wid = match w.scope {
                    WaiverScope::Item => w.item.clone().unwrap_or_default(),
                    WaiverScope::Hub => format!(
                        "hub:{}:{}",
                        w.family.as_deref().unwrap_or(""),
                        w.target.as_deref().unwrap_or("")
                    ),
                };
                failures.push(format!(
                    "Waiver `{wid}` references unknown law/theorem `{law_name}` (typo or removed law)"
                ));
            }
        }
        match w.scope {
            WaiverScope::Item => {
                let item = w.item.clone().unwrap_or_default();
                let owned_target = parse_obligation_target(&item);
                let standing = compute_waiver_standing(
                    program,
                    w,
                    owned_target.as_ref(),
                    z3_laws,
                    lean_theorems,
                );
                let auto_lapsed = !item.is_empty() && hits.contains(&item);
                let mut matched = 0usize;
                if auto_lapsed {
                    failures.push(format!(
                        "Waiver `{item}` auto-lapsed: obligation is now covered by a Holds case (remove stale [[waiver]])"
                    ));
                } else if item.is_empty() || !universe.contains(&item) {
                    failures.push(format!(
                        "Waiver `{item}` does not match any active obligation in the coverage universe (typo or stale [[waiver]])"
                    ));
                } else if law_valid {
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
                    soundness_faults: Vec::new(),
                    detail: w.reason.clone(),
                });
            }
            WaiverScope::Hub => {
                let family = w.family.as_deref().unwrap_or("");
                let target = w.target.as_deref().unwrap_or("");
                let id = format!("hub:{family}:{target}");
                let hub_target = parse_hub_waiver_target(program, family, target);
                let standing = compute_waiver_standing(
                    program,
                    w,
                    hub_target.as_ref(),
                    z3_laws,
                    lean_theorems,
                );
                let target_exists = hub_target_exists(program, family, target);
                let live_digest = hub_interface_digest(program, family, target);
                let stale_digest = w.digest.as_deref() != Some(live_digest.as_str());
                let mut hub_valid = true;
                let mut soundness_faults = Vec::new();

                if !target_exists {
                    hub_valid = false;
                    failures.push(format!(
                        "Hub waiver `{id}` references unknown {family} target `{target}` (typo or removed symbol)"
                    ));
                }
                if stale_digest {
                    hub_valid = false;
                    failures.push(format!(
                        "Hub waiver `{id}` digest is stale (pinned {:?}, current `{live_digest}`): re-audit hub and update digest",
                        w.digest
                    ));
                }
                // Declared replacement evidence fails closed when no corpus is available to verify it.
                if (!w.cases.is_empty() || !w.queries.is_empty()) && cases.is_empty() {
                    hub_valid = false;
                    failures.push(format!(
                        "Hub waiver `{id}` declares replacement cases/queries but no corpus cases were evaluated to verify them"
                    ));
                }
                if !w.cases.is_empty() && !cases.is_empty() {
                    for cid in &w.cases {
                        match cases.iter().find(|c| c.id == *cid) {
                            None => {
                                hub_valid = false;
                                failures.push(format!(
                                    "Hub waiver `{id}` replacement case `{cid}` not found in corpus"
                                ));
                            }
                            Some(c) if !c.is_credit_eligible() => {
                                hub_valid = false;
                                failures.push(format!(
                                    "Hub waiver `{id}` replacement case `{cid}` does not have determination Holds"
                                ));
                            }
                            Some(_) => {}
                        }
                    }
                }
                // Verify declared replacement World-2 queries exist and hold.
                for qname in &w.queries {
                    if let Err(msg) = validate_obligation_query_for_driver(program, qname, "source")
                    {
                        hub_valid = false;
                        failures.push(format!(
                            "Hub waiver `{id}` invalid replacement query `{qname}`: {msg}"
                        ));
                    } else if !cases.is_empty() {
                        let evaluated = evaluate_query_obligation(
                            program,
                            qname,
                            &[],
                            1,
                            cases,
                            wasm_hooks,
                        );
                        soundness_faults.extend(evaluated.soundness_faults);
                        if !evaluated.holds {
                            hub_valid = false;
                            failures.push(format!(
                                "Hub waiver `{id}` replacement query `{qname}` unsatisfied: {}",
                                evaluated.missing.join("; ")
                            ));
                        }
                    }
                }

                let mut matched = 0usize;
                for obl in universe {
                    if !hits.contains(obl)
                        && hub_valid
                        && law_valid
                        && hub_waiver_matches_obligation(
                            Some(program),
                            family,
                            target,
                            w.edges,
                            obl,
                            fmt_mode,
                        )
                    {
                        waived_ids.insert(obl.clone());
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
                    soundness_faults,
                    detail: w.reason.clone(),
                });
            }
        }
    }

    (waived_ids, rows, failures)
}

enum OwnedWaiverTarget {
    Machine(String),
    Fn(String),
    Grammar {
        grammar: String,
        symbol: Option<String>,
    },
    LawAntecedent(String),
    Fmt,
}

impl OwnedWaiverTarget {
    fn as_ref(&self) -> crate::lang::prove::WaiverTarget<'_> {
        use crate::lang::prove::WaiverTarget;
        match self {
            Self::Machine(m) => WaiverTarget::Machine(m.as_str()),
            Self::Fn(f) => WaiverTarget::Fn(f.as_str()),
            Self::Grammar { grammar, symbol } => WaiverTarget::Grammar {
                grammar: grammar.as_str(),
                symbol: symbol.as_deref(),
            },
            Self::LawAntecedent(law) => WaiverTarget::LawAntecedent(law.as_str()),
            Self::Fmt => WaiverTarget::Fmt,
        }
    }
}

fn parse_hub_waiver_target(program: &CoreProgram, family: &str, target: &str) -> OwnedWaiverTarget {
    match family {
        "rule_windows" => OwnedWaiverTarget::Machine(target.to_owned()),
        "effect_edges" => {
            if program.machines.iter().any(|m| m.name == target) {
                OwnedWaiverTarget::Machine(target.to_owned())
            } else {
                OwnedWaiverTarget::Fn(target.to_owned())
            }
        }
        "call_edges" => OwnedWaiverTarget::Fn(target.to_owned()),
        "syntax_paths" | "grammar_slots" | "grammar_negatives" | "lexer_boundaries" => {
            if let Some((g_name, sym)) = target.split_once("::") {
                OwnedWaiverTarget::Grammar {
                    grammar: g_name.to_owned(),
                    symbol: Some(sym.to_owned()),
                }
            } else if let Some(g) = program.grammars.iter().find(|g| {
                g.name == target
                    || g.ast_ty == target
                    || g.nonterms
                        .iter()
                        .any(|nt| nt.name == target || nt.ast_ty == target)
                    || g.tokens.iter().any(|t| t.name == target)
            }) {
                OwnedWaiverTarget::Grammar {
                    grammar: g.name.clone(),
                    symbol: (g.name != target).then(|| target.to_owned()),
                }
            } else {
                OwnedWaiverTarget::Grammar {
                    grammar: target.to_owned(),
                    symbol: None,
                }
            }
        }
        _ => OwnedWaiverTarget::Fmt,
    }
}

fn parse_obligation_target(item: &str) -> OwnedWaiverTarget {
    use crate::lang::coverage::ObligationId;

    match ObligationId::parse(item) {
        Some(
            ObligationId::Rule { machine, .. }
            | ObligationId::RuleReject { machine, .. }
            | ObligationId::Arm {
                owner: BranchOwner::Rule { machine, .. },
                ..
            }
            | ObligationId::If {
                owner: BranchOwner::Rule { machine, .. },
                ..
            }
            | ObligationId::Prim {
                owner: BranchOwner::Rule { machine, .. },
                ..
            }
            | ObligationId::RuleWindow { machine, .. }
            | ObligationId::EffectEdge { machine, .. }
            | ObligationId::Pool { machine, .. }
            | ObligationId::McdcRule { machine, .. }
            | ObligationId::NonVacuousRule { machine, .. },
        ) => OwnedWaiverTarget::Machine(machine.to_owned()),
        Some(
            ObligationId::Fn { name }
            | ObligationId::FnArm { fn_name: name, .. }
            | ObligationId::FnIf { fn_name: name, .. }
            | ObligationId::Arm {
                owner: BranchOwner::Fn { name },
                ..
            }
            | ObligationId::If {
                owner: BranchOwner::Fn { name },
                ..
            }
            | ObligationId::Prim {
                owner: BranchOwner::Fn { name },
                ..
            }
            | ObligationId::Bits { fn_name: name, .. }
            | ObligationId::CallEdge { caller: name, .. }
            | ObligationId::Effect { effect: name, .. }
            | ObligationId::McdcFn { fn_name: name, .. }
            | ObligationId::NonVacuousFn { fn_name: name, .. },
        ) => OwnedWaiverTarget::Fn(name.to_owned()),
        Some(
            ObligationId::GrammarParse { grammar, prod }
            | ObligationId::GrammarUnparse { grammar, prod },
        ) => OwnedWaiverTarget::Grammar {
            grammar: grammar.to_owned(),
            symbol: prod.split_once("::").map(|(t, _)| t.to_owned()),
        },
        Some(
            ObligationId::SyntaxPath { parent, .. } | ObligationId::SyntaxSlot { parent, .. },
        ) => {
            let (head, sym, _) = ObligationId::split_grammar_prod(parent);
            OwnedWaiverTarget::Grammar {
                grammar: head.to_owned(),
                symbol: sym.map(str::to_owned),
            }
        }
        Some(ObligationId::LrNonAssoc { grammar, op }) => OwnedWaiverTarget::Grammar {
            grammar: grammar.to_owned(),
            symbol: op.split_once("::").map(|(t, _)| t.to_owned()),
        },
        Some(ObligationId::LrError { grammar, nonterm }) => OwnedWaiverTarget::Grammar {
            grammar: grammar.to_owned(),
            symbol: Some(nonterm.to_owned()),
        },
        Some(ObligationId::LexPrefix { grammar, token }) => OwnedWaiverTarget::Grammar {
            grammar: grammar.to_owned(),
            symbol: Some(token.to_owned()),
        },
        Some(ObligationId::TokBoundary { grammar, .. }) => OwnedWaiverTarget::Grammar {
            grammar: grammar.to_owned(),
            symbol: None,
        },
        Some(ObligationId::LawAntecedent { law: law_name }) => {
            OwnedWaiverTarget::LawAntecedent(law_name.to_owned())
        }
        Some(ObligationId::Fmt2d { .. } | ObligationId::FmtLr { .. }) | None => {
            OwnedWaiverTarget::Fmt
        }
    }
}

fn hub_target_exists(program: &CoreProgram, family: &str, target: &str) -> bool {
    if target.is_empty() {
        return false;
    }
    match family {
        "syntax_paths" | "grammar_slots" | "grammar_negatives" => {
            if let Some((g_name, nt_or_ty)) = target.split_once("::") {
                return program.grammars.iter().any(|g| {
                    g.name == g_name
                        && (g.ast_ty == nt_or_ty
                            || g.nonterms
                                .iter()
                                .any(|nt| nt.name == nt_or_ty || nt.ast_ty == nt_or_ty))
                });
            }
            program.grammars.iter().any(|g| {
                g.name == target
                    || g.ast_ty == target
                    || g.nonterms
                        .iter()
                        .any(|nt| nt.name == target || nt.ast_ty == target)
            })
        }
        "lexer_boundaries" => program.grammars.iter().any(|g| g.name == target),
        "call_edges" => program.fns.iter().any(|f| f.name == target),
        "rule_windows" => program.machines.iter().any(|m| m.name == target),
        "effect_edges" => {
            program.machines.iter().any(|m| m.name == target)
                || program.hooks.iter().any(|h| h.name == target)
        }
        "fmt_2d" => crate::lang::fmt::FmtDirectiveKind::ALL
            .iter()
            .any(|dk| dk.name() == target),
        "fmt_lr" => {
            target == "kayo-lang" || program.grammars.iter().any(|g| g.name == target)
        }
        _ => false,
    }
}

impl From<crate::lang::prove::WaiverProofStanding> for WaiverStanding {
    fn from(s: crate::lang::prove::WaiverProofStanding) -> Self {
        use crate::lang::prove::WaiverProofStanding;
        match s {
            WaiverProofStanding::Text => Self::Text,
            WaiverProofStanding::Connected => Self::Connected,
            WaiverProofStanding::CheckedOnRuns => Self::CheckedOnRuns,
            WaiverProofStanding::Proved => Self::Proved,
        }
    }
}

fn compute_waiver_standing(
    program: &CoreProgram,
    w: &WaiverSpec,
    target: crate::lang::prove::WaiverTarget<'_>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> WaiverStanding {
    crate::lang::prove::classify_waiver_proof_standing(
        program,
        w.law.as_deref(),
        target,
        z3_laws,
        lean_theorems,
    )
    .into()
}

fn grammar_prod_matches_hub_target(
    program: Option<&CoreProgram>,
    side: &str,
    target: &str,
) -> bool {
    use crate::lang::coverage::ObligationId;

    if side == target {
        return true;
    }
    let (head, mid, variant) = ObligationId::split_grammar_prod(side);
    // Support qualified `"Grammar::NonTerm"` / `"Grammar::AstTy"` targets as well as unqualified
    // grammar name (`head == target`) or AST enum / nonterminal (`mid == Some(target)`).
    if let Some((g_filter, nt_filter)) = target.split_once("::") {
        if head != g_filter {
            return false;
        }
        if mid == Some(nt_filter) {
            return true;
        }
        if let (Some(prog), Some(en), Some(vn)) = (program, mid, variant)
            && let Some(g) = prog.grammars.iter().find(|g| g.name == g_filter)
        {
            return g.nonterms.iter().any(|nt| {
                (nt.name == nt_filter || nt.ast_ty == nt_filter)
                    && nt.rules.iter().any(|r| match &r.rhs {
                        crate::lang::core_ir::GrammarRhs::Ctor {
                            enum_name, variant, ..
                        }
                        | crate::lang::core_ir::GrammarRhs::UnitCtor { enum_name, variant } => {
                            enum_name == en && variant == vn
                        }
                        crate::lang::core_ir::GrammarRhs::BracketVar(_) => false,
                    })
            });
        }
        return false;
    }
    if head == target || mid == Some(target) {
        return true;
    }
    // Check whether an alias nonterminal `target` (e.g. `KNoBraceExpr -> KExpr`) in grammar `head`
    // defines a production with constructor `mid::variant`.
    if let (Some(prog), Some(en), Some(vn)) = (program, mid, variant)
        && let Some(g) = prog.grammars.iter().find(|g| g.name == head)
    {
        return g.nonterms.iter().any(|nt| {
            (nt.name == target || nt.ast_ty == target)
                && nt.rules.iter().any(|r| match &r.rhs {
                    crate::lang::core_ir::GrammarRhs::Ctor {
                        enum_name, variant, ..
                    }
                    | crate::lang::core_ir::GrammarRhs::UnitCtor { enum_name, variant } => {
                        enum_name == en && variant == vn
                    }
                    crate::lang::core_ir::GrammarRhs::BracketVar(_) => false,
                })
        });
    }
    false
}

fn hub_waiver_matches_obligation(
    program: Option<&CoreProgram>,
    family: &str,
    target: &str,
    edges: HubEdges,
    obligation_id: &str,
    fmt_mode: Option<&str>,
) -> bool {
    use crate::lang::coverage::ObligationId;

    if target.is_empty() {
        return false;
    }
    let Some(parsed) = ObligationId::parse(obligation_id) else {
        return false;
    };
    let select_edges = |lhs_hit: bool, rhs_hit: bool| match edges {
        HubEdges::SelfOnly => lhs_hit && rhs_hit,
        HubEdges::Out => lhs_hit,
        HubEdges::In => rhs_hit,
        HubEdges::Both => lhs_hit || rhs_hit,
    };

    match (family, parsed) {
        ("fmt_2d", ObligationId::Fmt2d { directive, .. }) => directive == target,
        ("fmt_lr", ObligationId::FmtLr { key }) => {
            let target_mode = if target == "kayo-lang" {
                "kayo-dsl-fmt".to_owned()
            } else {
                format!("grammar:{target}")
            };
            if key
                .strip_prefix(target_mode.as_str())
                .is_some_and(|rest| rest.starts_with("::"))
            {
                return true;
            }
            let key_is_mode_qualified =
                key.starts_with("kayo-dsl-fmt::") || key.starts_with("grammar:");
            !key_is_mode_qualified && fmt_mode == Some(target_mode.as_str())
        }
        ("grammar_negatives", ObligationId::LrError { grammar, nonterm }) => {
            let nt_matches_ast_ty = |g_name: &str, filter: &str| {
                program.is_some_and(|p| {
                    p.grammars.iter().any(|g| {
                        g.name == g_name
                            && g.nonterms
                                .iter()
                                .any(|nt| nt.name == nonterm && nt.ast_ty == filter)
                    })
                })
            };
            if let Some((g_filter, nt_filter)) = target.split_once("::") {
                grammar == g_filter
                    && (nonterm == nt_filter || nt_matches_ast_ty(grammar, nt_filter))
            } else {
                grammar == target || nonterm == target || nt_matches_ast_ty(grammar, target)
            }
        }
        ("grammar_negatives", ObligationId::LrNonAssoc { grammar, op }) => {
            grammar == target
                || grammar_prod_matches_hub_target(program, &format!("{grammar}::{op}"), target)
        }
        ("grammar_negatives", ObligationId::LexPrefix { grammar, .. })
        | ("lexer_boundaries", ObligationId::TokBoundary { grammar, .. }) => grammar == target,
        ("call_edges", ObligationId::CallEdge { caller, callee }) => {
            select_edges(caller == target, callee == target)
        }
        ("rule_windows", ObligationId::RuleWindow { machine, .. }) => {
            let hit = machine == target;
            select_edges(hit, hit)
        }
        ("effect_edges", ObligationId::EffectEdge { machine, effect, .. }) => {
            select_edges(machine == target, effect == target)
        }
        ("syntax_paths", ObligationId::SyntaxPath { parent, child })
        | ("grammar_slots", ObligationId::SyntaxSlot { parent, child, .. }) => select_edges(
            grammar_prod_matches_hub_target(program, parent, target),
            grammar_prod_matches_hub_target(program, child, target),
        ),
        _ => false,
    }
}

/// Type-safe token-level matcher for a host-side `[[fmt_pattern]]` rule over [`SyntaxArena`].
///
/// Uses typed [`FmtTriviaShape`] enums so Serde rejects typos at manifest parse time!
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FmtTokenMatcher {
    /// Required exact non-trivia token text (optional).
    pub text: Option<String>,
    /// Required leading trivia shapes (typed enum; e.g. `"own_line_comment"`, `"newline_block_comment"`, `"fmt_off_own_line"`, `"blank_line"`, `"eof_comment"`).
    pub leading: Vec<FmtTriviaShape>,
    /// Required trailing trivia shapes (typed enum; e.g. `"trailing_line_comment"`, `"inline_block_comment"`, `"fmt_off_trailing"`).
    pub trailing: Vec<FmtTriviaShape>,
}

/// Host-side `[[fmt_pattern]]` declaration in `hillclimb.toml` (zero new `.kayo` syntax, typed
/// enums so manifest typos fail fast at parse time!).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FmtPatternSpec {
    /// Unique pattern obligation ID (e.g. `"fmt-pat:newline-block-in-steerable"`).
    pub id: String,
    /// Optional human description.
    pub description: String,
    /// Optional grammar name filter (defaults to active formatter grammar; validated statically).
    pub grammar: Option<String>,
    /// Optional enclosing `format { ... }` directive filter (typed [`FmtDirectiveKind`]).
    pub directive: Option<FmtDirectiveKind>,
    /// Optional enclosing production label filter (e.g. `"KExpr::Pipe"`).
    pub node: Option<String>,
    /// When `true`, `token` must be a **direct** child token of the matched `node` (not nested).
    pub direct: bool,
    /// When `true`, also evaluate this pattern against `[spec]`'s own `.kayo` files.
    pub include_spec: bool,
    /// Optional adjacent preceding token matcher (must match the immediately preceding token in the arena).
    pub prev_token: Option<FmtTokenMatcher>,
    /// Optional token + trivia matcher inside the matched node/directive.
    pub token: Option<FmtTokenMatcher>,
    /// Optional literal substring that must appear inside the matched node's full text.
    pub contains: Option<String>,
    /// Minimum distinct `Holds` corpus cases matching this pattern (default `1`).
    pub min_hits: Option<usize>,
}

/// Validates statically that a `[[fmt_pattern]]` declaration has a non-empty `id` and, if
/// `grammar` is specified, references a grammar declared in `program` (preventing silent
/// fallback to `kayo-lang` on typos!).
///
/// # Errors
/// Returns a concise diagnostic if `id` is empty or `grammar` is unknown.
pub fn validate_fmt_pattern_for_program(
    program: &CoreProgram,
    pat: &FmtPatternSpec,
) -> Result<(), String> {
    if pat.id.trim().is_empty() {
        return Err("[[fmt_pattern]] requires a non-empty `id`".to_owned());
    }
    if let Some(gn) = pat.grammar.as_deref()
        && !program.grammars.iter().any(|g| g.name == gn)
    {
        return Err(format!(
            "[[fmt_pattern]] `{}` references unknown grammar `{gn}` (not declared in [spec])",
            pat.id
        ));
    }
    if pat.prev_token.is_some() && pat.token.is_none() {
        return Err(format!(
            "[[fmt_pattern]] `{}` sets `prev_token` without `token`",
            pat.id
        ));
    }
    if pat.direct && pat.node.is_none() {
        return Err(format!(
            "[[fmt_pattern]] `{}` sets `direct = true` without `node`",
            pat.id
        ));
    }
    if pat.directive.is_none()
        && pat.node.is_none()
        && pat.token.is_none()
        && pat.contains.is_none()
    {
        return Err(format!(
            "[[fmt_pattern]] `{}` must specify at least one matcher (`directive`, `node`, `token`, or `contains`)",
            pat.id
        ));
    }
    Ok(())
}

/// Evaluates whether a single parsed [`GrammarCstResult`] matches `pat` over its [`SyntaxArena`].
#[must_use]
pub(crate) fn match_fmt_pattern_in_cst(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    pat: &FmtPatternSpec,
) -> bool {
    walk_fmt_pattern(
        cst,
        policy,
        cst.arena.root,
        pat,
        false,
        false,
        DirectiveMask::EMPTY,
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

fn walk_fmt_pattern(
    cst: &GrammarCstResult,
    policy: &CompiledFormatPolicy,
    node: NodeId,
    pat: &FmtPatternSpec,
    in_matching_node: bool,
    inherited_contains_ok: bool,
    parent_dirs: DirectiveMask,
) -> bool {
    let arena = &cst.arena;
    let n = *arena.node(node);
    // Single source of truth: identical zero-alloc scoped directives & child-binding actions as 2D coverage!
    let active_dirs = scoped_node_directives(policy, n.kind, parent_dirs);

    let mut matched_here = false;
    if let Some((prod_idx, _)) = policy.prod_info_for(n.kind)
        && let Some(want_node) = pat.node.as_deref()
        && let Some(meta) = cst.prod_meta.get(prod_idx)
        && (meta.label == want_node
            || meta.nonterm == want_node
            || meta.ctor.as_deref() == Some(want_node))
    {
        matched_here = true;
    }
    let node_matches_descendant = in_matching_node || matched_here;
    let node_ok_for_tokens = if pat.node.is_none() {
        true
    } else if pat.direct {
        matched_here
    } else {
        node_matches_descendant
    };

    // Evaluate `contains` against the matched `node` (or current node when `pat.node.is_none()`),
    // and latch it downward into descendants so `node + contains + token` matches tokens in any
    // child/sibling subtree of the matched `node`!
    let contains_here = pat
        .contains
        .as_deref()
        .is_none_or(|needle| arena.node_full_text(node).contains(needle));
    let contains_ok_here = if pat.node.is_none() {
        contains_here
    } else if pat.direct {
        matched_here && contains_here
    } else if matched_here {
        inherited_contains_ok || contains_here
    } else {
        inherited_contains_ok
    };
    let contains_for_descendants = if pat.node.is_none() || matched_here {
        inherited_contains_ok || contains_here
    } else {
        inherited_contains_ok
    };

    let dir_ok = pat.directive.is_none_or(|d| active_dirs.contains(d));

    if pat.token.is_none() && dir_ok && node_ok_for_tokens && contains_ok_here {
        return true;
    }

    let children = arena.node_children(node);
    for (ci, &ch) in children.iter().enumerate() {
        let extra_dir = child_binding_directive(policy, n.kind, ci);
        let child_dirs = extra_dir.map_or(active_dirs, |ed| active_dirs.with(ed));
        let child_dir_ok = pat.directive.is_none_or(|d| child_dirs.contains(d));
        let hit = if let Some(cid) = ch.as_node() {
            walk_fmt_pattern(
                cst,
                policy,
                cid,
                pat,
                node_matches_descendant,
                contains_for_descendants,
                child_dirs,
            )
        } else if let Some(tid) = ch.as_token() {
            if pat.token.is_none() {
                // Token child under a child-binding directive (e.g. `blank_line`/`line`).
                extra_dir.is_some() && child_dir_ok && node_ok_for_tokens && contains_ok_here
            } else {
                child_dir_ok
                    && node_ok_for_tokens
                    && contains_ok_here
                    && pat.token.as_ref().is_some_and(|tm| {
                        token_matches_fmt_pattern(arena, tid, tm, pat.prev_token.as_ref())
                    })
            }
        } else {
            false
        };
        if hit {
            return true;
        }
    }

    false
}

fn token_matches_single(arena: &SyntaxArena, tok: TokenId, tm: &FmtTokenMatcher) -> bool {
    if let Some(want_text) = tm.text.as_deref()
        && arena.token_text(tok) != want_text
    {
        return false;
    }
    if tm.leading.is_empty() && tm.trailing.is_empty() {
        return true;
    }
    // Single source of truth: identical trivia classification as `record_token_2d_coverage`!
    let (lead_shapes, trail_shapes) = token_trivia_shapes(arena, tok);
    if !tm.leading.iter().all(|req| lead_shapes.contains(req)) {
        return false;
    }
    if !tm.trailing.iter().all(|req| trail_shapes.contains(req)) {
        return false;
    }
    true
}

fn token_matches_fmt_pattern(
    arena: &SyntaxArena,
    tok: TokenId,
    tm: &FmtTokenMatcher,
    prev_tm: Option<&FmtTokenMatcher>,
) -> bool {
    if !token_matches_single(arena, tok, tm) {
        return false;
    }
    if let Some(ptm) = prev_tm {
        if tok.0 == 0 {
            return false;
        }
        let prev_tok = TokenId(tok.0 - 1);
        if !token_matches_single(arena, prev_tok, ptm) {
            return false;
        }
    }
    true
}

/// Supported harness parameter bindings for a World-2 `[[obligation]] query`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QueryHarnessBinding {
    /// `query q() -> Bool`: evaluated once against the spec.
    Nullary,
    /// `query q(src: Str) -> Bool`: evaluated with each case's source text.
    Source,
    /// `query q(src: Str, outcome: Str) -> Bool`: evaluated with `(source, outcome_summary)`.
    SourceAndOutcome,
}

fn resolve_query_harness_binding(
    program: &CoreProgram,
    query_name: &str,
    driver: &str,
) -> Result<QueryHarnessBinding, String> {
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
    if q.params.iter().any(|p| matches!(p.ty, TypeExpr::Trace(_))) {
        return Err(format!(
            "obligation query `{query_name}` requires a `Trace<M>` parameter, which is unsupported on driver `{driver}` (runtime Trace<M> values are not bound by harness queries; use `(src: Str)`, `(src: Str, outcome: Str)`, or `() -> Bool`)"
        ));
    }
    match q.params.as_slice() {
        [] => Ok(QueryHarnessBinding::Nullary),
        [p] if p.ty == TypeExpr::Str => Ok(QueryHarnessBinding::Source),
        [p1, p2] if p1.ty == TypeExpr::Str && p2.ty == TypeExpr::Str => {
            Ok(QueryHarnessBinding::SourceAndOutcome)
        }
        other => Err(format!(
            "obligation query `{query_name}` has unsupported parameter signature {:?} on driver `{driver}` (supported harness bindings: `()`, `(Str)`, `(Str, Str)`)",
            other.iter().map(|p| &p.ty).collect::<Vec<_>>()
        )),
    }
}

/// Validates statically that a World-2 `query` referenced by an `[[obligation]]` exists in
/// `program`, returns `Bool`, and matches a harness-bindable parameter signature (`()`, `(Str)`,
/// or `(Str, Str)`).
///
/// # Errors
/// Returns a concise diagnostic string if the query is missing, does not return `Bool`, or
/// requires an unsupported parameter binding (e.g. `Trace<M>`).
pub fn validate_obligation_query_for_driver(
    program: &CoreProgram,
    query_name: &str,
    driver: &str,
) -> Result<(), String> {
    resolve_query_harness_binding(program, query_name, driver).map(|_| ())
}

fn bind_query_args(binding: QueryHarnessBinding, case: &CaseAuditEntry) -> Vec<Val> {
    match binding {
        QueryHarnessBinding::Nullary => Vec::new(),
        QueryHarnessBinding::Source => vec![Val::str(case.source.clone())],
        QueryHarnessBinding::SourceAndOutcome => vec![
            Val::str(case.source.clone()),
            Val::str(case.outcome_summary.clone()),
        ],
    }
}

/// Result of [`evaluate_query_obligation`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct QueryObligation {
    /// Whether the obligation holds. An obligation with a soundness fault does not hold.
    pub holds: bool,
    /// Witnesses of the obligation.
    pub matched: Vec<String>,
    /// Why the obligation does not hold.
    pub missing: Vec<String>,
    /// Evaluations that ended in [`EvalOutcome::SoundnessFault`], which are defects of Kayo
    /// whatever the other evaluations returned.
    pub soundness_faults: Vec<String>,
}

impl QueryObligation {
    /// Records the outcome of the query on `label`. `claimed` names a result other than `true` as
    /// missing.
    fn record(&mut self, label: String, outcome: EvalOutcome, claimed: bool) {
        let detail = match outcome {
            EvalOutcome::Finished(Val::Bool(true)) => {
                self.matched.push(label);
                return;
            }
            EvalOutcome::SoundnessFault { reason } => {
                self.missing.push(format!("{label} (soundness fault: {reason})"));
                self.soundness_faults.push(format!("{label}: {reason}"));
                return;
            }
            EvalOutcome::Finished(Val::Bool(false)) => "returned false".to_owned(),
            other @ (EvalOutcome::Finished(_)
            | EvalOutcome::Refused(_)
            | EvalOutcome::Incomplete { .. }) => format!("{other:?}"),
        };
        if claimed {
            self.missing.push(format!("{label} ({detail})"));
        }
    }

    fn graded(mut self) -> Self {
        self.holds = self.missing.is_empty();
        self
    }
}

/// Evaluates a harness-bound World-2 `query` obligation over `holds_cases`:
/// - When `required_cases` is non-empty (**per-case claim mode**): EVERY listed case must exist,
///   have determination `Holds`, AND satisfy `query(args...) == Bool(true)`.
/// - When `required_cases` is empty (**corpus existential mode**): at least `min_hits` (default `1`)
///   `Holds` cases must satisfy `query(args...) == Bool(true)` (deterministic witness order).
///
/// In both modes a soundness fault on any evaluated case fails the obligation.
#[must_use]
pub fn evaluate_query_obligation(
    program: &CoreProgram,
    query_name: &str,
    required_cases: &[String],
    min_hits: usize,
    cases: &[CaseAuditEntry],
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> QueryObligation {
    let mut out = QueryObligation::default();
    let Ok(binding) = resolve_query_harness_binding(program, query_name, "source") else {
        out.missing
            .push(format!("query:{query_name} (invalid harness signature)"));
        return out.graded();
    };
    let eval = |args| eval_query_by_name(program, query_name, args, wasm_hooks);

    if binding == QueryHarnessBinding::Nullary && required_cases.is_empty() {
        out.record(format!("query:{query_name}"), eval(Vec::new()), true);
        return out.graded();
    }

    if !required_cases.is_empty() {
        for cid in required_cases {
            let Some(case) = cases.iter().find(|c| c.id == *cid) else {
                out.missing.push(format!("case:{cid} (not found)"));
                continue;
            };
            if !case.is_credit_eligible() {
                out.missing.push(format!("case:{cid} (not Holds)"));
                continue;
            }
            let outcome = eval(bind_query_args(binding, case));
            out.record(format!("query:{query_name}@{cid}"), outcome, true);
        }
        return out.graded();
    }

    // Corpus existential mode over deterministic sorted Holds cases.
    let min_req = min_hits.max(1);
    let mut sorted_cases: Vec<&CaseAuditEntry> = cases
        .iter()
        .filter(|c| c.is_credit_eligible() && !c.source.trim().is_empty())
        .collect();
    sorted_cases.sort_by(|a, b| a.id.cmp(&b.id));
    for case in sorted_cases {
        let outcome = eval(bind_query_args(binding, case));
        out.record(format!("query:{query_name}@{}", case.id), outcome, false);
    }
    if out.matched.len() < min_req {
        out.missing.push(format!(
            "query:{query_name} ({}/{} hits)",
            out.matched.len(),
            min_req
        ));
    }
    out.graded()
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

    for ob in obligations {
        let covered_by = obligation_witness_cases(ob);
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

/// Witness case IDs of a declared obligation: structured `witness_cases` when present, otherwise
/// the case IDs recoverable from the legacy `matched` tags.
#[must_use]
pub fn obligation_witness_cases(ob: &ObligationRow) -> Vec<String> {
    if !ob.witness_cases.is_empty() {
        return ob.witness_cases.clone();
    }
    let mut witnesses: BTreeSet<String> = BTreeSet::new();
    for m in &ob.matched {
        if let Some(cid) = m.strip_prefix("case:") {
            witnesses.insert(cid.to_owned());
        } else if let Some((_, cid)) = m.rsplit_once('@') {
            witnesses.insert(cid.to_owned());
        } else if let Some(rest) = m.strip_prefix("refusal:")
            && let Some((_, paren)) = rest.split_once('(')
            && let Some(cid) = paren.strip_suffix(')')
        {
            witnesses.insert(cid.to_owned());
        }
    }
    witnesses.into_iter().collect()
}

/// Attributes killed mutants to their killer cases (`case::projection` keys fall back to the base
/// case ID) so corpus minimization never marks a sole mutant witness redundant.
pub fn backfill_mutants_killed<'a>(
    cases: &mut [CaseAuditEntry],
    kills: impl IntoIterator<Item = (&'a str, &'a str)>,
) {
    let index: BTreeMap<String, usize> = cases
        .iter()
        .enumerate()
        .map(|(i, c)| (c.id.clone(), i))
        .collect();
    for (mutant, killer) in kills {
        let base_id = killer.split("::").next().unwrap_or(killer);
        let Some(&i) = index.get(killer).or_else(|| index.get(base_id)) else {
            continue;
        };
        let killed = &mut cases[i].mutants_killed;
        if !killed.iter().any(|m| m == mutant) {
            killed.push(mutant.to_owned());
        }
    }
}

fn compute_leg_join(
    witness_cases: &[String],
    case_by_id: &BTreeMap<&str, &CaseAuditEntry>,
    leg_names: &[String],
) -> BTreeMap<String, bool> {
    let mut out = BTreeMap::new();
    for leg in leg_names {
        let covered = witness_cases.iter().any(|cid| {
            let base_id = cid.split("::").next().unwrap_or(cid.as_str());
            case_by_id
                .get(cid.as_str())
                .or_else(|| case_by_id.get(base_id))
                .is_some_and(|c| {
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

/// Differential blind spot: an obligation witnessed on `core-eval` (`!covered_by.is_empty()`)
/// that has 0 `Agree` coverage on one or more active non-reference execution legs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationLegBlindSpot {
    /// Obligation ID.
    pub obligation_id: String,
    /// Reference witness case IDs (sorted, capped for readability).
    pub witness_cases: Vec<String>,
    /// Active legs where none of `witness_cases` achieved `Agree` / `StaticRefusalAgree`.
    pub uncovered_legs: Vec<String>,
}

/// Identifies differential blind spots across active legs (zero extra execution cost!).
///
/// Only flags legs that actually ran at least one case (i.e. appear as `true` for at least one
/// obligation or are explicitly listed in `active_legs`).
#[must_use]
pub fn find_obligation_leg_blind_spots(
    matrix: &[ObligationLegRow],
    active_legs: &[String],
) -> Vec<ObligationLegBlindSpot> {
    let mut seen_legs = BTreeSet::new();
    let dedup_legs: Vec<&str> = active_legs
        .iter()
        .map(String::as_str)
        .filter(|l| *l != "core-eval" && seen_legs.insert(*l))
        .collect();
    if dedup_legs.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for row in matrix {
        if row.covered_by.is_empty() {
            continue;
        }
        // Only flag a differential blind spot when at least one reference/active leg actually
        // witnessed the obligation on a corpus case (prevents false positives for non-corpus
        // witnesses like `spec:syntax.kayo` from `[[fmt_pattern]] include_spec = true`).
        let has_ref_hit = row.leg_covered.get("core-eval").copied().unwrap_or(false)
            || dedup_legs
                .iter()
                .any(|&leg| row.leg_covered.get(leg).copied().unwrap_or(false));
        if !has_ref_hit {
            continue;
        }
        let uncovered_legs: Vec<String> = dedup_legs
            .iter()
            .filter(|&&leg| !row.leg_covered.get(leg).copied().unwrap_or(false))
            .map(|&leg| leg.to_owned())
            .collect();
        if !uncovered_legs.is_empty() {
            out.push(ObligationLegBlindSpot {
                obligation_id: row.obligation_id.clone(),
                witness_cases: row.covered_by.iter().take(4).cloned().collect(),
                uncovered_legs,
            });
        }
    }
    out.sort_by(|a, b| {
        b.uncovered_legs
            .len()
            .cmp(&a.uncovered_legs.len())
            .then_with(|| a.obligation_id.cmp(&b.obligation_id))
    });
    out
}

/// Coverage-feedback helper for coverage-guided fuzzing: returns uncovered root-package
/// obligation IDs from a sealed [`CoreProgram`], `[coverage]` config, and merged
/// [`RichCaseCoverage`].
#[must_use]
pub fn uncovered_obligations_for_fuzzing(
    program: &CoreProgram,
    cfg: &CoverageConfig,
    merged: &RichCaseCoverage,
) -> Vec<String> {
    let schema = CoverageSchema::from_program(program);
    let scope = super::root_scope::RootScope::new(program);
    let foreign = scope.foreign_obligations(&schema);
    let mut uncovered: BTreeSet<String> = merged
        .uncovered_obligations(&schema, cfg)
        .into_iter()
        .filter(|id| !foreign.contains(id))
        .collect();
    if cfg.fn_branches != FnBranchMode::Off {
        let hits = merged.hit_branch_ids();
        uncovered.extend(
            branch_records(program)
                .into_iter()
                .map(|b| b.id)
                .filter(|id| !hits.contains(id))
                .filter(|id| match parse_obligation_target(id) {
                    OwnedWaiverTarget::Machine(m) => scope.owns_machine(&m),
                    OwnedWaiverTarget::Fn(f) => scope.owns_fn(&f),
                    _ => false,
                }),
        );
    }
    uncovered.into_iter().collect()
}

/// One load-bearing corpus case that is the **sole** witness for one or more obligations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UniqueWitnessRow {
    /// Corpus case ID.
    pub case_id: String,
    /// Sorted list of obligations uniquely witnessed by `case_id` (deleting this case drops them).
    pub unique_obligations: Vec<String>,
}

/// Zero-cost relational corpus minimization and unique-witness attribution summary derived
/// purely from existing per-case obligation sets (zero extra evaluation!).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusMinimizationSummary {
    /// Total eligible holding corpus cases (excluding `spec-self-tests` and waived cases).
    pub total_holding_cases: usize,
    /// Total distinct obligations (World-1, declared, `[[fmt_pattern]]`, `[[property]]`, refusals,
    /// killed mutants, object legs, and pinned object proofs) witnessed by eligible corpus cases.
    pub total_covered_obligations: usize,
    /// Deterministic priority-ordered greedy set-cover achieving 100% of `total_covered_obligations`
    /// (unique-witness cases first, then highest marginal gain; tie-broken lexicographically).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub minimal_spanning_cases: Vec<String>,
    /// Load-bearing corpus cases that are the sole witness for >= 1 obligation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unique_witness_cases: Vec<UniqueWitnessRow>,
    /// Holding corpus cases not needed by `minimal_spanning_cases` (their entire obligation
    /// footprint is subsumed by the spanning subset).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub zero_marginal_cases: Vec<String>,
}

/// Picks `seeds`, then repeatedly the footprint that covers the most uncovered elements of
/// `0..universe`, until every element that some footprint contains is covered.
///
/// Ties resolve to the lowest index.
/// Coverage gains only shrink, so a stale heap entry is an upper bound and is re-queued.
pub(crate) fn greedy_set_cover(
    footprints: &[Vec<usize>],
    seeds: &[usize],
    universe: usize,
) -> Vec<usize> {
    use std::cmp::Reverse;
    let gain = |covered: &[bool], i: usize| footprints[i].iter().filter(|&&o| !covered[o]).count();
    let mut covered = vec![false; universe];
    let mut picks = seeds.to_vec();
    for &i in seeds {
        for &o in &footprints[i] {
            covered[o] = true;
        }
    }
    let mut queue: std::collections::BinaryHeap<_> = (0..footprints.len())
        .map(|i| (gain(&covered, i), Reverse(i)))
        .collect();
    while let Some((bound, Reverse(i))) = queue.pop() {
        let current = gain(&covered, i);
        if current == 0 {
            continue;
        }
        if current < bound {
            queue.push((current, Reverse(i)));
            continue;
        }
        for &o in &footprints[i] {
            covered[o] = true;
        }
        picks.push(i);
    }
    picks
}

/// Adds the `object_proofs` tags of every case in `case_obls`.
///
/// Each case is an independent program, so equal names in two cases denote different proofs and get
/// distinct per-case tags.
fn tag_object_proofs(
    case_obls: &mut BTreeMap<String, BTreeSet<String>>,
    object_proofs: &BTreeMap<String, BTreeSet<String>>,
) {
    let mut owners: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (cid, tags) in object_proofs {
        if case_obls.contains_key(cid) {
            for tag in tags {
                owners.entry(tag).or_default().push(cid);
            }
        }
    }
    for (tag, cids) in owners {
        for &cid in &cids {
            if let Some(set) = case_obls.get_mut(cid) {
                set.insert(if cids.len() == 1 {
                    tag.to_owned()
                } else {
                    format!("{tag}@{cid}")
                });
            }
        }
    }
}

/// Computes deterministic greedy set-cover (`minimal_spanning_cases`), sole-witness attribution
/// (`unique_witness_cases`), and subsumed cases (`zero_marginal_cases`) at zero extra execution
/// cost.
///
/// Accounts for World-1 rich coverage, declared `[[obligation]]` / `[[fmt_pattern]]` witnesses,
/// `[[property]]` membership, static/runtime refusals, killed mutants, agreeing object legs, and
/// `object_proofs` (`case ID -> object_proof::*` tags) so no case pinning any of them is falsely
/// marked redundant.
///
/// `cases` must hold only the cases of the analyzed domain; evidence of any other case is ignored.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "single relational post-pass collecting per-case obligation footprints and greedy set cover"
)]
pub fn compute_corpus_minimization(
    cases: &[CaseAuditEntry],
    per_case_rich: &BTreeMap<String, RichCaseCoverage>,
    obligations: &[ObligationRow],
    properties: &[super::FlowPropertySpec],
    static_refusals: &BTreeMap<String, Vec<String>>,
    runtime_refusals: &BTreeMap<String, Vec<String>>,
    object_proofs: &BTreeMap<String, BTreeSet<String>>,
) -> CorpusMinimizationSummary {
    // 1. Collect eligible holding corpus cases (exclude spec-self-tests and waived/failing cases).
    let eligible_ids: BTreeSet<&str> = cases
        .iter()
        .filter(|c| c.is_credit_eligible() && c.group_key != "spec-self-tests")
        .map(|c| c.id.as_str())
        .collect();
    if eligible_ids.is_empty() {
        return CorpusMinimizationSummary::default();
    }

    let mut case_obls: BTreeMap<String, BTreeSet<String>> = eligible_ids
        .iter()
        .map(|&cid| (cid.to_owned(), BTreeSet::new()))
        .collect();

    // 2a. World-1 dynamic rich coverage (merging `case::proj` keys onto base corpus case IDs).
    let mut merged_mcdc: BTreeMap<String, BTreeSet<u64>> = BTreeMap::new();
    let mut single_case_mcdc: BTreeSet<String> = BTreeSet::new();
    let mut per_case_mcdc: BTreeMap<String, BTreeMap<String, BTreeSet<u64>>> = BTreeMap::new();
    for (raw_cid, rich) in per_case_rich {
        let base_id = raw_cid.split("::").next().unwrap_or(raw_cid.as_str());
        let target_id = if eligible_ids.contains(raw_cid.as_str()) {
            Some(raw_cid.as_str())
        } else if eligible_ids.contains(base_id) {
            Some(base_id)
        } else {
            None
        };
        if let Some(cid) = target_id
            && let Some(set) = case_obls.get_mut(cid)
        {
            let hit_ids = rich.hit_obligation_ids();
            for hid in &hit_ids {
                if hid.starts_with("mcdc::") {
                    single_case_mcdc.insert(hid.clone());
                }
            }
            set.extend(hit_ids);
            let entry = per_case_mcdc.entry(cid.to_owned()).or_default();
            for (gkey, vecs) in &rich.guard_mcdc_vectors {
                merged_mcdc
                    .entry(gkey.clone())
                    .or_default()
                    .extend(vecs.iter().copied());
                entry
                    .entry(gkey.clone())
                    .or_default()
                    .extend(vecs.iter().copied());
            }
        }
    }

    // 2a-bis. Cross-case Guard MC/DC independence-pair witnesses: when an atom flip spans two
    // distinct cases (neither case covers `mcdc::<g>::atom_<i>` alone), pin a canonical pair
    // `(v1, v2)` as per-case obligations so neither witness is falsely marked zero-marginal.
    let mut cross_case_mcdc_vecs: BTreeMap<String, BTreeSet<u64>> = BTreeMap::new();
    for (gkey, vecs) in &merged_mcdc {
        let atom_count = vecs
            .iter()
            .map(|&v| usize::try_from(v >> 56).unwrap_or(0))
            .max()
            .unwrap_or(0)
            .min(crate::lang::coverage::MAX_MCDC_ATOMS);
        if atom_count < 2 {
            continue;
        }
        for atom_idx in 0..atom_count {
            let mid = guard_mcdc_id(gkey, atom_idx);
            if single_case_mcdc.contains(&mid) {
                continue;
            }
            if let Some((v1, v2)) =
                crate::lang::coverage::mcdc_atom_witness_vectors(vecs, atom_count, atom_idx)
            {
                let slot = cross_case_mcdc_vecs.entry(gkey.clone()).or_default();
                slot.insert(v1);
                slot.insert(v2);
            }
        }
    }
    if !cross_case_mcdc_vecs.is_empty() {
        for (cid, gmap) in &per_case_mcdc {
            if let Some(set) = case_obls.get_mut(cid) {
                for (gkey, needed) in &cross_case_mcdc_vecs {
                    if let Some(obs) = gmap.get(gkey) {
                        for &v in obs.intersection(needed) {
                            set.insert(format!("mcdc_vec::{gkey}::{v:016x}"));
                        }
                    }
                }
            }
        }
    }

    // 2b. Standalone per-case `rule_hits`, killed mutants, and agreeing object legs.
    for c in cases {
        if let Some(set) = case_obls.get_mut(c.id.as_str()) {
            for (rule, &hits) in &c.rule_hits {
                if hits > 0 {
                    set.insert(format!("rule_hit::{rule}"));
                }
            }
            for m in &c.mutants_killed {
                set.insert(format!("mutant::{m}"));
            }
            for (name, cell) in &c.legs {
                if let Some(leg) = name.strip_prefix("object:")
                    && leg != "z3"
                    && matches!(
                        cell.status,
                        LegCellStatus::Agree | LegCellStatus::StaticRefusalAgree
                    )
                {
                    set.insert(format!("object_leg::{leg}"));
                }
            }
        }
    }

    // 2c. Declared `[[obligation]]` and standalone `[[fmt_pattern]]` witnesses.
    // Explicit `case:<cid>` entries, conjunctive `query` + `cases`, and `min_hits >= 2`
    // obligations (`pin_all_witnesses`) require every witness, so each gets its own per-case tag;
    // single-hit existential witnesses (refusal/rule/query/fmt_pattern) share `declared::<id>`.
    for ob in obligations {
        if ob.pin_all_witnesses {
            for cid in &obligation_witness_cases(ob) {
                let base_id = cid.split("::").next().unwrap_or(cid.as_str());
                let key = if eligible_ids.contains(cid.as_str()) {
                    cid.as_str()
                } else {
                    base_id
                };
                if let Some(set) = case_obls.get_mut(key) {
                    set.insert(format!("declared::{}@{cid}", ob.id));
                }
            }
            continue;
        }
        let explicit_cases: Vec<&str> = ob
            .matched
            .iter()
            .filter_map(|m| m.strip_prefix("case:"))
            .collect();
        let explicit_set: BTreeSet<&str> = explicit_cases.iter().copied().collect();
        let has_existential =
            ob.matched.is_empty() || ob.matched.iter().any(|m| !m.starts_with("case:"));
        let per_case_explicit = explicit_set.len() > 1 || has_existential;
        for &cid in &explicit_cases {
            let base_id = cid.split("::").next().unwrap_or(cid);
            let key = if eligible_ids.contains(cid) {
                cid
            } else {
                base_id
            };
            if let Some(set) = case_obls.get_mut(key) {
                let tag = if per_case_explicit {
                    format!("declared::{}@{cid}", ob.id)
                } else {
                    format!("declared::{}", ob.id)
                };
                set.insert(tag);
            }
        }
        if has_existential {
            // Collect distinct existential criteria so mixed-criteria obligations (e.g.
            // `fmt_pattern = "P"` + `refusals = ["X"]`) get separate per-criterion tags and a
            // refusal/rule witness can never drop the sole query/fmt_pattern witness.
            let mut per_crit_cases: BTreeMap<String, Vec<String>> = BTreeMap::new();
            let mut has_rule_match = false;
            for m in &ob.matched {
                if m.starts_with("case:") {
                    continue;
                }
                if let Some((crit, cid)) = m.rsplit_once('@') {
                    per_crit_cases
                        .entry(crit.to_owned())
                        .or_default()
                        .push(cid.to_owned());
                } else if let Some(rest) = m.strip_prefix("refusal:")
                    && let Some((code, paren)) = rest.split_once(" (")
                    && let Some(cid) = paren.strip_suffix(')')
                {
                    per_crit_cases
                        .entry(format!("refusal:{code}"))
                        .or_default()
                        .push(cid.to_owned());
                } else if m.starts_with("rule:") {
                    has_rule_match = true;
                    per_crit_cases.entry(m.clone()).or_default();
                }
            }
            let multi_crit = per_crit_cases.len() > 1;
            if multi_crit {
                for (crit, cids) in &per_crit_cases {
                    let tag = format!("declared::{}::{crit}", ob.id);
                    if !cids.is_empty() {
                        for cid in cids {
                            let base_id = cid.split("::").next().unwrap_or(cid.as_str());
                            let key = if eligible_ids.contains(cid.as_str()) {
                                cid.as_str()
                            } else {
                                base_id
                            };
                            if let Some(set) = case_obls.get_mut(key) {
                                set.insert(tag.clone());
                            }
                        }
                    } else if crit.starts_with("rule:") {
                        for cid in &obligation_witness_cases(ob) {
                            let base_id = cid.split("::").next().unwrap_or(cid.as_str());
                            let key = if eligible_ids.contains(cid.as_str()) {
                                cid.as_str()
                            } else {
                                base_id
                            };
                            if let Some(set) = case_obls.get_mut(key) {
                                set.insert(tag.clone());
                            }
                        }
                    }
                }
            } else {
                let tag = format!("declared::{}", ob.id);
                for cid in &obligation_witness_cases(ob) {
                    let explicit_only = explicit_set.contains(cid.as_str())
                        && !has_rule_match
                        && !ob.matched.iter().any(|m| {
                            !m.starts_with("case:")
                                && (m.ends_with(&format!("@{cid}"))
                                    || m.ends_with(&format!("({cid})")))
                        });
                    if explicit_only {
                        continue;
                    }
                    let base_id = cid.split("::").next().unwrap_or(cid.as_str());
                    let key = if eligible_ids.contains(cid.as_str()) {
                        cid.as_str()
                    } else {
                        base_id
                    };
                    if let Some(set) = case_obls.get_mut(key) {
                        set.insert(tag.clone());
                    }
                }
            }
        }
    }

    // 2d. Declared `[[property]]` pairs (e.g. fmt fixed-point / convergence / equivalence).
    // Multi-case properties are conjunctive (deleting any participant breaks the property), so
    // each participant gets a distinct per-case tag.
    for prop in properties.iter().filter(|p| p.waive.is_none()) {
        for cid in &prop.cases {
            if let Some(set) = case_obls.get_mut(cid.as_str()) {
                let tag = if prop.cases.len() <= 1 {
                    format!("property::{}", prop.name)
                } else {
                    format!("property::{}@{cid}", prop.name)
                };
                set.insert(tag);
            }
        }
    }

    // 2e. Static and runtime refusal codes.
    for (code, list) in static_refusals.iter().chain(runtime_refusals.iter()) {
        let tag = format!("refusal::{code}");
        for cid in list {
            let base_id = cid.split("::").next().unwrap_or(cid.as_str());
            let key = if eligible_ids.contains(cid.as_str()) {
                cid.as_str()
            } else {
                base_id
            };
            if let Some(set) = case_obls.get_mut(key) {
                set.insert(tag.clone());
            }
        }
    }

    // 2f. Pinned object proofs.
    tag_object_proofs(&mut case_obls, object_proofs);

    // 3. Invert `(case -> obls)` to count witnesses per obligation and locate sole witnesses.
    let mut obl_witnesses: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (cid, obls) in &case_obls {
        for o in obls {
            obl_witnesses.entry(o.as_str()).or_default().push(cid.as_str());
        }
    }
    let total_covered_obligations = obl_witnesses.len();

    let mut unique_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (&obl, witnesses) in &obl_witnesses {
        if witnesses.len() == 1 {
            unique_map
                .entry(witnesses[0])
                .or_default()
                .push(obl.to_owned());
        }
    }
    let mut unique_witness_cases: Vec<UniqueWitnessRow> = unique_map
        .into_iter()
        .map(|(cid, mut obls)| {
            obls.sort();
            UniqueWitnessRow {
                case_id: cid.to_owned(),
                unique_obligations: obls,
            }
        })
        .collect();
    unique_witness_cases.sort_by(|a, b| {
        b.unique_obligations
            .len()
            .cmp(&a.unique_obligations.len())
            .then_with(|| a.case_id.cmp(&b.case_id))
    });

    // 4. Exact reduction + deterministic greedy set-cover.
    // Every unique-witness case is mandatory in any spanning subset, so those cases seed the cover.
    let ids: Vec<&String> = case_obls.keys().collect();
    let obl_index: BTreeMap<&str, usize> =
        obl_witnesses.keys().enumerate().map(|(i, &obl)| (obl, i)).collect();
    let footprints: Vec<Vec<usize>> = case_obls
        .values()
        .map(|obls| obls.iter().map(|o| obl_index[o.as_str()]).collect())
        .collect();
    let seeds: Vec<usize> = unique_witness_cases
        .iter()
        .filter_map(|row| ids.binary_search(&&row.case_id).ok())
        .collect();
    let picks = greedy_set_cover(&footprints, &seeds, obl_index.len());
    let selected_set: BTreeSet<&String> = picks.iter().map(|&i| ids[i]).collect();
    let minimal_spanning_cases: Vec<String> = picks.iter().map(|&i| ids[i].clone()).collect();

    let zero_marginal_cases: Vec<String> = case_obls
        .keys()
        .filter(|cid| !selected_set.contains(cid))
        .cloned()
        .collect();

    CorpusMinimizationSummary {
        total_holding_cases: case_obls.len(),
        total_covered_obligations,
        minimal_spanning_cases,
        unique_witness_cases,
        zero_marginal_cases,
    }
}

#[cfg(test)]
mod hub_match_tests {
    use super::{HubEdges, hub_waiver_matches_obligation};

    fn m(
        family: &str,
        target: &str,
        edges: HubEdges,
        obligation_id: &str,
        fmt_mode: Option<&str>,
    ) -> bool {
        hub_waiver_matches_obligation(None, family, target, edges, obligation_id, fmt_mode)
    }

    #[test]
    fn fmt_lr_hub_waiver_is_scoped_to_its_target() {
        let q = "fmt-lr:grammar:G1::Expr shift +";
        assert!(m("fmt_lr", "G1", HubEdges::Both, q, Some("grammar:G1+grammar:G2")));
        assert!(!m("fmt_lr", "G2", HubEdges::Both, q, Some("grammar:G1+grammar:G2")));
        let unq = "fmt-lr:Expr shift +";
        assert!(m("fmt_lr", "kayo-lang", HubEdges::Both, unq, Some("kayo-dsl-fmt")));
        assert!(!m("fmt_lr", "G1", HubEdges::Both, unq, Some("kayo-dsl-fmt")));
        assert!(!m("fmt_lr", "kayo-lang", HubEdges::Both, unq, None));
        assert!(!m("fmt_lr", "G1", HubEdges::Both, "fmt-hazard:x", Some("grammar:G1")));
    }

    #[test]
    fn hub_edges_match_exact_segments() {
        assert!(m("call_edges", "hub", HubEdges::Out, "call_edge::hub->helper", None));
        assert!(!m("call_edges", "hub", HubEdges::Out, "call_edge::hubby->helper", None));
        assert!(!m("call_edges", "hub", HubEdges::Out, "call_edge::my::hub::x->helper", None));
        assert!(m("rule_windows", "M", HubEdges::SelfOnly, "rule_win::M::a->b", None));
        assert!(!m("rule_windows", "M", HubEdges::Both, "rule_win::MM::a->b", None));
        assert!(!m("rule_windows", "a", HubEdges::Both, "rule_win::M::a->b", None));
        assert!(m("effect_edges", "M", HubEdges::Out, "effect_edge::M::r->Eff::op", None));
        assert!(!m("effect_edges", "M", HubEdges::In, "effect_edge::M::r->Eff::op", None));
        assert!(m("syntax_paths", "Expr", HubEdges::In, "syntax_path::Stmt->Expr", None));
        assert!(!m("syntax_paths", "Exp", HubEdges::Both, "syntax_path::Stmt->Expr", None));
    }

    #[test]
    fn grammar_hub_waivers_match_grammar_and_nonterm_precisely() {
        use crate::lang::coverage::ObligationId;

        // `grammar_slots` matches both grammar name AND 2nd-segment nonterminal / AST enum,
        // without falsely matching constructor variant names.
        let slot = "syntax_slot::CoreIr::CorePat::Tuple#1->CoreIr::CorePat::Var";
        assert!(m("grammar_slots", "CoreIr", HubEdges::Both, slot, None));
        assert!(m("grammar_slots", "CorePat", HubEdges::Out, slot, None));
        assert!(m("grammar_slots", "CorePat", HubEdges::In, slot, None));
        assert!(!m("grammar_slots", "Tuple", HubEdges::Both, slot, None));
        assert!(!m("grammar_slots", "Var", HubEdges::Both, slot, None));

        // `syntax_paths` matches 2nd-segment nonterminal, NOT variant name.
        let sp = "syntax_path::KayoLang::KExpr::Add->KayoLang::KExpr::Mul";
        assert!(m("syntax_paths", "KayoLang", HubEdges::Both, sp, None));
        assert!(m("syntax_paths", "KExpr", HubEdges::Both, sp, None));
        assert!(!m("syntax_paths", "Add", HubEdges::Both, sp, None));
        assert!(!m("syntax_paths", "Mul", HubEdges::Both, sp, None));

        // `grammar_negatives` matches exact grammar / nonterm / operator enum without substring leaks.
        assert!(m("grammar_negatives", "KayoLang", HubEdges::Both, "lr_error::KayoLang::KExpr", None));
        assert!(m("grammar_negatives", "KExpr", HubEdges::Both, "lr_error::KayoLang::KExpr", None));
        assert!(!m("grammar_negatives", "StrLit", HubEdges::Both, "lex_prefix::KayoLang::StrLit", None));
        assert!(m("grammar_negatives", "KayoLang", HubEdges::Both, "lex_prefix::KayoLang::StrLit", None));
        assert!(m("grammar_negatives", "KExpr", HubEdges::Both, "lr_non_assoc::KayoLang::KExpr::Eq", None));
        assert!(!m("grammar_negatives", "Eq", HubEdges::Both, "lr_non_assoc::KayoLang::KExpr::Eq", None));
        assert!(m("syntax_paths", "KayoLang::KExpr", HubEdges::Both, sp, None));
        assert!(m("grammar_slots", "CoreIr::CorePat", HubEdges::Both, slot, None));
        assert!(m("grammar_negatives", "KayoLang::KExpr", HubEdges::Both, "lr_error::KayoLang::KExpr", None));
        assert!(!m("grammar_negatives", "OtherG::KExpr", HubEdges::Both, "lr_error::KayoLang::KExpr", None));

        // Verify `ObligationId::parse` round-trips `non_vacuous::fn::<name>`, `effect::`, and `grammar_unparse::`.
        assert_eq!(
            ObligationId::parse("non_vacuous::fn::positive_only"),
            Some(ObligationId::NonVacuousFn {
                fn_name: "positive_only"
            })
        );
        assert_eq!(
            ObligationId::parse("effect::State::get"),
            Some(ObligationId::Effect {
                effect: "State",
                op: "get"
            })
        );
        assert_eq!(
            ObligationId::parse("grammar_unparse::CalcG::CalcAst::Add"),
            Some(ObligationId::GrammarUnparse {
                grammar: "CalcG",
                prod: "CalcAst::Add"
            })
        );
    }
}

#[cfg(test)]
mod witness_tests {
    use super::super::review::{CaseReviewInfo, CaseReviewStatus};
    use super::{
        BTreeMap, BTreeSet, CaseAuditEntry, CorpusMinimizationSummary, ObligationRow,
        backfill_mutants_killed, compute_corpus_minimization, greedy_set_cover,
        obligation_witness_cases,
    };
    use crate::lang::compare::LegVerdict;

    fn case(id: &str) -> CaseAuditEntry {
        CaseAuditEntry {
            id: id.to_owned(),
            path: format!("{id}.kayo"),
            group_key: "corpus".to_owned(),
            group_label: "Corpus".to_owned(),
            description: String::new(),
            outcome_kind: "finished".to_owned(),
            outcome_summary: "1".to_owned(),
            legs: BTreeMap::from([(
                "core-eval".to_owned(),
                super::super::LegCell::from_verdict(
                    &crate::lang::compare::LegVerdict::Agree,
                    Some("1".to_owned()),
                ),
            )]),
            parity_ok: true,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::from([("M::r".to_owned(), 1)]),
            review: CaseReviewInfo {
                blake3: String::new(),
                short_hash: String::new(),
                status: CaseReviewStatus::Approved,
                approved_commit: None,
                reviewer: None,
                reason: None,
                added_lines: 0,
                removed_lines: 0,
                diff: None,
                outcome_drifted: false,
            },
            source: String::new(),
        }
    }

    fn obligation(matched: &[&str], witness_cases: &[&str]) -> ObligationRow {
        ObligationRow {
            id: "ob".to_owned(),
            category: String::new(),
            description: String::new(),
            reached: true,
            matched: matched.iter().map(|&s| s.to_owned()).collect(),
            missing: Vec::new(),
            soundness_faults: Vec::new(),
            witness_cases: witness_cases.iter().map(|&s| s.to_owned()).collect(),
            pin_all_witnesses: false,
            found_by: None,
            rationale: None,
        }
    }

    #[test]
    fn a_fault_of_any_evaluated_case_fails_a_query_obligation() {
        use crate::lang::core_ir::TypeExpr;
        let core = crate::lang::elaborate_spec(
            "machine Conn { tapes { n: U8 } states { Closed, Open } rule open(): Closed -> Open { n: x => x } }
             fn port(c: Conn) -> Bool { c.n == 1 }
             query each(src: Str) -> Bool { if src == \"good\" { true } else { port(Conn::init({ n: 1 })) } }
             query once() -> Bool { port(Conn::init({ n: 1 })) }",
        )
        .expect("spec");
        let bad = core
            .try_reseal(|d| {
                let port = d.fns.iter_mut().find(|f| f.name == "port").expect("port");
                let conn = Box::new(port.params[0].ty.clone());
                let open = std::iter::once("Open".to_owned()).collect();
                port.params[0].ty = TypeExpr::MachineStates(conn, open);
            })
            .expect("a state set is not checked again when a program is sealed");
        let cases = ["good", "bad"].map(|source| CaseAuditEntry {
            source: source.to_owned(),
            ..case(source)
        });
        let claimed = ["good".to_owned(), "bad".to_owned()];
        let modes: [(&str, &[String]); 3] = [("each", &[]), ("each", &claimed), ("once", &[])];
        for (query, required) in modes {
            let run = |core| {
                super::evaluate_query_obligation(core, query, required, 1, &cases, &BTreeMap::new())
            };
            let good = run(&core);
            assert!(good.holds && good.soundness_faults.is_empty(), "{good:?}");
            let faulty = run(&bad);
            assert!(!faulty.holds, "{faulty:?}");
            assert_eq!(faulty.soundness_faults.len(), 1, "{faulty:?}");
            assert_eq!(faulty.matched.len(), usize::from(query == "each"));
        }
    }

    #[test]
    fn backfilled_mutant_kills_make_their_killer_load_bearing() {
        let mut cases = vec![case("a"), case("b")];
        let before = compute_corpus_minimization(
            &cases,
            &BTreeMap::new(),
            &[],
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
        );
        assert_eq!(before.zero_marginal_cases, vec!["b".to_owned()]);

        backfill_mutants_killed(
            &mut cases,
            [
                ("spec::m1", "b::proj"),
                ("curated-1", "b"),
                ("spec::m1", "b"),
                ("orphan", "missing"),
            ],
        );
        assert_eq!(
            cases[1].mutants_killed,
            vec!["spec::m1".to_owned(), "curated-1".to_owned()]
        );
        assert!(cases[0].mutants_killed.is_empty());

        let after = compute_corpus_minimization(
            &cases,
            &BTreeMap::new(),
            &[],
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
        );
        assert_eq!(after.minimal_spanning_cases, vec!["b".to_owned()]);
        assert_eq!(after.zero_marginal_cases, vec!["a".to_owned()]);
        assert!(
            after
                .unique_witness_cases
                .iter()
                .any(|row| row.case_id == "b"
                    && row.unique_obligations.contains(&"mutant::spec::m1".to_owned()))
        );
    }

    fn minimize(
        cases: &[CaseAuditEntry],
        proofs: &[(&str, &[&str])],
    ) -> CorpusMinimizationSummary {
        let proofs = proofs
            .iter()
            .map(|(id, tags)| ((*id).to_owned(), tags.iter().map(|&t| t.to_owned()).collect()))
            .collect();
        compute_corpus_minimization(
            cases,
            &BTreeMap::new(),
            &[],
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &proofs,
        )
    }

    fn with_leg(id: &str, leg: &str, verdict: &LegVerdict) -> CaseAuditEntry {
        let mut case = case(id);
        let cell = super::super::LegCell::from_verdict(verdict, None);
        case.legs.insert(leg.to_owned(), cell);
        case
    }

    fn unique(summary: &CorpusMinimizationSummary) -> Vec<(&str, Vec<&str>)> {
        summary
            .unique_witness_cases
            .iter()
            .map(|row| {
                let obligations = row.unique_obligations.iter().map(String::as_str).collect();
                (row.case_id.as_str(), obligations)
            })
            .collect()
    }

    #[test]
    fn sole_object_leg_witness_is_load_bearing() {
        let agree = LegVerdict::Agree;
        let mut cases = vec![
            with_leg("a", "object:native", &agree),
            with_leg("b", "object:native", &agree),
            with_leg("c", "object:kore-lean", &agree),
            with_leg("d", "object:kore-lean", &LegVerdict::NotApplicable),
            with_leg("e", "object:z3", &agree),
        ];
        let summary = minimize(&cases, &[]);
        assert_eq!(unique(&summary), [("c", vec!["object_leg::kore-lean"])]);
        assert_eq!(summary.minimal_spanning_cases, ["c", "a"]);
        assert_eq!(summary.zero_marginal_cases, ["b", "d", "e"]);

        for pin in ["gap", "waived", "xpass"] {
            pin.clone_into(&mut cases[2].outcome_kind);
            let pinned = minimize(&cases, &[("c", &["object_proof::law::l"])]);
            assert_eq!(pinned.total_holding_cases, 4, "{pin}");
            assert!(unique(&pinned).is_empty(), "{pin}");
            assert!(!pinned.zero_marginal_cases.contains(&"c".to_owned()), "{pin}");
        }
        "finished".clone_into(&mut cases[2].outcome_kind);
        cases[2].parity_ok = false;
        assert_eq!(minimize(&cases, &[]).total_holding_cases, 4);
    }

    #[test]
    fn pinned_object_proofs_are_load_bearing_even_when_names_repeat() {
        let cases = ["a", "b", "c", "d"].map(case);
        let summary = minimize(
            &cases,
            &[
                ("b", &["object_proof::law::sum", "object_proof::overlap::M::r:s"]),
                ("c", &["object_proof::law::sum"]),
                ("d", &["object_proof::bound::fn f:U8::Add"]),
                ("outside", &["object_proof::bound::fn f:U8::Add"]),
            ],
        );
        assert_eq!(
            unique(&summary),
            [
                ("b", vec!["object_proof::law::sum@b", "object_proof::overlap::M::r:s"]),
                ("c", vec!["object_proof::law::sum@c"]),
                ("d", vec!["object_proof::bound::fn f:U8::Add"]),
            ]
        );
        assert_eq!(summary.zero_marginal_cases, ["a"]);
    }

    #[test]
    fn greedy_set_cover_matches_an_exhaustive_rescan() {
        let mut state = 7_usize;
        let mut next = |bound: usize| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % bound
        };
        for _ in 0..200 {
            let footprints: Vec<Vec<usize>> = (0..12)
                .map(|_| {
                    let size = next(6);
                    (0..size).map(|_| next(15)).collect::<BTreeSet<_>>().into_iter().collect()
                })
                .collect();
            let seeds = [next(12)];
            let mut covered: BTreeSet<usize> = footprints[seeds[0]].iter().copied().collect();
            let mut expected = seeds.to_vec();
            loop {
                let gain = |i: usize| footprints[i].iter().filter(|o| !covered.contains(o)).count();
                let Some(best) = (0..12).max_by_key(|&i| (gain(i), std::cmp::Reverse(i))) else {
                    break;
                };
                if gain(best) == 0 {
                    break;
                }
                covered.extend(&footprints[best]);
                expected.push(best);
            }
            assert_eq!(greedy_set_cover(&footprints, &seeds, 15), expected);
        }
    }

    #[test]
    fn minimization_and_matrix_share_legacy_obligation_witnesses() {
        let legacy = obligation(&["case:a", "rule@b", "refusal:E1(c)", "spec:syntax.kayo"], &[]);
        assert_eq!(obligation_witness_cases(&legacy), ["a", "b", "c"]);
        let structured = obligation(&["case:a"], &["z"]);
        assert_eq!(obligation_witness_cases(&structured), ["z"]);

        let cases = vec![case("a"), case("b")];
        let summary = compute_corpus_minimization(
            &cases,
            &BTreeMap::new(),
            &[obligation(&["case:b"], &[])],
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
        );
        assert!(
            summary
                .unique_witness_cases
                .iter()
                .any(|row| row.case_id == "b" && row.unique_obligations == ["declared::ob"])
        );
    }

    #[test]
    fn grammar_negatives_lr_error_hub_waiver_matches_ast_type_targets() {
        use super::{HubEdges, hub_waiver_matches_obligation};
        let src = r#"
enum CalcAst { Num(Int) }
tokens CalcLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar CalcG: CalcLex <-> CalcAst {
    Num(n) <-> CalcAst::Num(n);
}
"#;
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        assert!(hub_waiver_matches_obligation(
            Some(&core),
            "grammar_negatives",
            "CalcG::CalcAst",
            HubEdges::Both,
            "lr_error::CalcG::CalcG",
            None,
        ));
        assert!(hub_waiver_matches_obligation(
            Some(&core),
            "grammar_negatives",
            "CalcAst",
            HubEdges::Both,
            "lr_error::CalcG::CalcG",
            None,
        ));
        assert!(!hub_waiver_matches_obligation(
            Some(&core),
            "grammar_negatives",
            "OtherG::CalcAst",
            HubEdges::Both,
            "lr_error::CalcG::CalcG",
            None,
        ));
    }

    #[test]
    fn syntax_paths_hub_digest_tracks_incoming_and_passthrough_edges_and_isolates_unrelated_nts() {
        let base_src = r#"
enum Stmt { ExprStmt(Expr), Return(Expr), Other(Int) }
enum Expr { Num(Int), Add(Expr, Expr), Wrap(Expr) }
tokens GLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: GLex <-> Stmt {
    Stmt {
        e:Expr ";" <-> Stmt::ExprStmt(e);
        o:Other ";" <-> Stmt::Other(o);
    }
    Expr {
        a:Atom <-> a;
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
    }
    Atom -> Expr {
        Num(n) <-> Expr::Num(n);
    }
    Other -> Int {
        Num(n) <-> n;
    }
}
"#;
        let base = crate::lang::elaborate_spec(base_src).expect("base");
        let d_base = crate::lang::core_hash::hub_interface_digest(&base, "syntax_paths", "G::Expr");

        // Adding an incoming parent edge `Stmt::Return -> Expr` MUST rotate `G::Expr` digest!
        let incoming = crate::lang::elaborate_spec(&base_src.replace(
            "o:Other \";\" <-> Stmt::Other(o);",
            "o:Other \";\" <-> Stmt::Other(o);\n        \"ret\" e:Expr \";\" <-> Stmt::Return(e);",
        ))
        .expect("incoming");
        assert_ne!(
            d_base,
            crate::lang::core_hash::hub_interface_digest(&incoming, "syntax_paths", "G::Expr"),
            "adding an incoming parent edge to Expr must rotate syntax_paths hub digest"
        );

        // Adding a rule to passthrough `Atom -> Expr` MUST rotate `G::Expr` digest!
        let passthrough = crate::lang::elaborate_spec(&base_src.replace(
            "Num(n) <-> Expr::Num(n);",
            "Num(n) <-> Expr::Num(n);\n        \"(\" e:Expr \")\" <-> Expr::Wrap(e);",
        ))
        .expect("passthrough");
        assert_ne!(
            d_base,
            crate::lang::core_hash::hub_interface_digest(&passthrough, "syntax_paths", "G::Expr"),
            "adding a production through BracketVar passthrough must rotate syntax_paths hub digest"
        );
    }
}

#[cfg(test)]
mod branch_id_tests {
    use super::*;
    use crate::lang::coverage::ObligationId;
    use kayo_lang_verify::lang::funnel_v2::{branch_universe, classify_branches};

    const SPEC: &str = r"
fn pick(a: Option<U8>, b: U8) -> U8 {
    match a {
        Option::Some(x) => if (x > b) { x / b } else { x },
        Option::None => 0,
    }
}
pub machine Gas {
    tapes { gas: U64 }
    rule burn(n: U64) {
        gas: g => if (g > 10) { g % n } else { g },
    } where {
        requires g >= n;
    }
}
";

    #[test]
    fn uncovered_branch_ids_match_the_branch_universe() {
        let core = crate::lang::elaborate_spec(SPEC).expect("elaborate");
        let universe = branch_universe(&core, &[]);
        let floor =
            classify_branches(&universe, &BTreeSet::new(), &BTreeMap::new(), &[], "2026-12-23");
        let expected: BTreeSet<String> =
            floor.uncovered().into_iter().map(str::to_owned).collect();
        let records: BTreeSet<String> = branch_records(&core).into_iter().map(|b| b.id).collect();
        assert_eq!(expected, records);

        let mut rich = RichCaseCoverage::default();
        let uncovered = |rich: &RichCaseCoverage| -> BTreeSet<String> {
            uncovered_obligations_for_fuzzing(&core, &CoverageConfig::default(), rich)
                .into_iter()
                .filter(|id| {
                    matches!(
                        ObligationId::parse(id),
                        Some(
                            ObligationId::Rule { .. }
                                | ObligationId::RuleReject { .. }
                                | ObligationId::FnIf { .. }
                                | ObligationId::FnArm { .. }
                                | ObligationId::If { .. }
                                | ObligationId::Arm { .. }
                                | ObligationId::Prim { .. }
                        )
                    )
                })
                .collect()
        };
        assert_eq!(uncovered(&rich), expected);

        for id in &expected {
            let target = parse_obligation_target(id);
            if id.contains("Gas") {
                assert!(matches!(target, OwnedWaiverTarget::Machine(m) if m == "Gas"), "{id}");
            } else {
                assert!(matches!(target, OwnedWaiverTarget::Fn(f) if f == "pick"), "{id}");
            }
        }

        let ok = "prim::fn::pick#0::div::ok".to_owned();
        assert!(expected.contains(&ok), "{expected:?}");
        rich.branch_hits.insert(ok.clone(), 1);
        let mut rest = expected;
        rest.remove(&ok);
        assert_eq!(uncovered(&rich), rest);
    }

    #[test]
    fn retired_rule_fire_id_is_not_a_machine_obligation() {
        assert!(matches!(
            parse_obligation_target("rule::Gas::burn::fire"),
            OwnedWaiverTarget::Fmt
        ));
    }
}

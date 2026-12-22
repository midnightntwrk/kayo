#![forbid(unsafe_code)]
//! CAS-cached, deterministic grammar-driven cross-leg parity verification (`GGEN-3`).
//!
//! Runs automatically for EVERY spec declaring `base_core.grammars` (not limited to
//! `oracle.kind == "kayo-dsl"`):
//! - **Tier 1 (Grammar-Intrinsic Batch):** single batched `evaluate_core_leg_batch_with_hooks`
//!   over cached Purdom $k=1$, Tribble $k=2$, and Pottier/Lämmel/DFA negative probes, checking
//!   `G_parse_str` (positive + negative), `G_unparse` roundtrip (`G_unparse(ast)` + re-parse),
//!   and `G_highlight(G_lex(s))` across `CoreEval` vs `Native` (plus a capped 12-probe `Lean`
//!   Tier-1 batch when `eff` includes `CompareLeg::Lean`). Native probes are literal calls to
//!   synthesized `fn(Str)` wrappers, so the persistent native runner compiles each grammar once
//!   per emitted program and reuses it for every probe set.
//! - **Tier 2 (`driver = "source"` Spec-Eval Batch):** for any `driver = "source"` spec whose
//!   `eval_fn` accepts a single `Str` (with ANY return type, e.g. `CoreDump`, `EvalResult`, etc.),
//!   runs ONE batched `eval_fn(s)` across `CoreEval` vs `Native` on the synthesized probes.
//!
//! **Soundness & CAS Hygiene:**
//! - Transient outcomes (`Incomplete`, `Error`, `NotRun`) on EITHER leg ALWAYS fail and set
//!   `any_transient = true` so transient runs are NEVER persisted to `GrammarGenSummaryKey`.
//! - Positive `G_parse_str` probes MUST return `Finished(some(...))`, positive `G_unparse`
//!   roundtrips MUST return `Finished(some(tuple(..., bool(true))))`, and negative probes MUST
//!   return `Finished(none)`.
//! - Tier-1 CAS keys omit `base_core.semantic_digest` (keying on `grammar_digest` +
//!   `probes_digest`) so editing unrelated spec functions gets true CAS early cutoff.
//!
//! **Two-Lane Boundary:** Synthetic probes are strictly a Soundness & Cross-Leg Parity oracle and
//! are NEVER credited toward `[coverage]` corpus scores.

use std::collections::BTreeMap;
use std::sync::Arc;

use kayo_cas_core::ContentDigest;
use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::ast::BinOp;
use crate::lang::cache::{
    GrammarGenBatchKey, GrammarGenSummaryKey, OutcomeBatchKey, compute_hooks_digest,
};
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_core_leg_batch_with_hooks, unavailable_reason,
};
use crate::lang::core_hash::canon_core_grammar;
use crate::lang::core_ir::{
    BinaryMode, CalleeTarget, CoreGrammar, CoreProgram, CoreTy, DeclNamespace, Expr, FloatWidth,
    FnDecl, FnOrigin, GrammarOp, IntWidth, Param, Pat, TestDecl, TypeExpr, VarId,
};
use crate::lang::flow::artifacts::Outcomes;
use crate::lang::grammar_gen::{GrammarGenConfig, cached_default_synthesis};

const MAX_TIER1_PURDOM_PROBES: usize = 40;
const MAX_TIER1_K2_PROBES: usize = 24;
const MAX_TIER1_NEG_PROBES: usize = 24;
const MAX_LEAN_POS_PROBES: usize = 8;
const MAX_LEAN_NEG_PROBES: usize = 4;

/// Persisted summary for grammar-driven cross-leg verification (`GGEN-3`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrammarFuzzSummary {
    /// Total positive + negative grammar probes evaluated across all grammars.
    pub total_probes: usize,
    /// Probes that passed all codec & cross-leg parity checks.
    pub passed: usize,
    /// Probes that failed parity, soundness, or negative rejection.
    pub failed: usize,
    /// Grammars verified.
    pub grammars_checked: Vec<String>,
    /// Exact minimal concrete counterexamples (capped at 32).
    pub failures: Vec<String>,
    /// Probes a requested leg could not express (never counted as passed or failed).
    #[serde(default)]
    pub skipped_probes: usize,
    /// Requested grammars, legs, or tiers that were not graded, with the reason.
    #[serde(default)]
    pub skipped: Vec<String>,
}

impl GrammarFuzzSummary {
    fn absorb(&mut self, other: Self) {
        self.total_probes += other.total_probes;
        self.passed += other.passed;
        self.failed += other.failed;
        self.skipped_probes += other.skipped_probes;
        self.grammars_checked.extend(other.grammars_checked);
        for f in other.failures {
            if self.failures.len() < 32 {
                self.failures.push(f);
            }
        }
        for s in other.skipped {
            if !self.skipped.contains(&s) {
                self.skipped.push(s);
            }
        }
    }
}

/// Prefix of the `kore-lean` leg error raised when the strict-expression KORE profile cannot
/// express the program; such probes are recorded as skipped rather than graded.
const KORE_LEAN_EMIT_GAP: &str = "kore-lean-emit:";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeExpectation {
    PositiveParseSome,
    PositiveUnparseRoundtrip,
    PositiveHighlight,
    NegativeParseNone,
    Tier2Parity,
}

fn digest_probes(labels_and_srcs: &[(String, String, ProbeExpectation)]) -> ContentDigest {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-ggen-probes:v1\0");
    for (label, src, _) in labels_and_srcs {
        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label.as_bytes());
        h.update(&(src.len() as u64).to_le_bytes());
        h.update(src.as_bytes());
    }
    ContentDigest::from_bytes(*h.finalize().as_bytes())
}

fn select_even<T: Clone>(items: &[T], max: usize) -> Vec<T> {
    if items.len() <= max || max == 0 {
        return items.to_vec();
    }
    let mut out = Vec::with_capacity(max);
    for i in 0..max {
        let idx = i * (items.len() - 1) / (max - 1).max(1);
        out.push(items[idx].clone());
    }
    out
}

/// Cheap read-only precheck computing whether `g` can be cleanly isolated to its transitive AST
/// `enum`/`struct` closure (zero `CoreProgram` cloning or resealing on warm CAS hits!).
/// Returns `None` if `g` transitively depends on any machine, function, constant, hook, mapping,
/// query, law, or sibling grammar.
fn tier1_needed_types(
    base_table: &crate::lang::core_hash::CoreDigestTable,
    g: &CoreGrammar,
) -> Option<std::collections::BTreeSet<String>> {
    use crate::lang::core_ir::DeclNamespace;
    use std::collections::BTreeSet;

    let mut roots = BTreeSet::new();
    roots.insert((DeclNamespace::Grammar, g.name.clone()));
    let closure = base_table.transitive_closure(&roots);

    let mut needed_types: BTreeSet<String> = BTreeSet::new();
    for (ns, name) in &closure {
        match ns {
            DeclNamespace::Type => {
                needed_types.insert(name.clone());
            }
            DeclNamespace::Grammar if name == &g.name => {}
            DeclNamespace::Tokens => {}
            _ => return None,
        }
    }
    Some(needed_types)
}

/// Materializes the isolated Tier-1 `CoreProgram` slice after a CAS summary miss.
fn materialize_tier1_slice(
    base_core: &CoreProgram,
    g: &CoreGrammar,
    needed_types: &std::collections::BTreeSet<String>,
) -> Option<Box<CoreProgram>> {
    base_core
        .try_reseal(|draft| {
            draft.enums.retain(|e| needed_types.contains(&e.name));
            draft.structs.retain(|s| needed_types.contains(&s.name));
            draft.grammars = vec![g.clone()];
            draft.fns.clear();
            draft.consts.clear();
            draft.machines.clear();
            draft.queries.clear();
            draft.hooks.clear();
            draft.tape_groups.clear();
            draft.laws.clear();
            draft.mappings.clear();
            draft.tests.clear();
        })
        .ok()
        .map(Box::new)
}

fn resolve_grammar_ast_ty(core: &CoreProgram, ast_ty: &str) -> CoreTy {
    match ast_ty {
        "Unit" => CoreTy::Unit,
        "Bool" => CoreTy::Bool,
        "Str" => CoreTy::Str,
        "Bytes" => CoreTy::Bytes,
        "Int" => CoreTy::Int(IntWidth::Int),
        "U8" => CoreTy::Int(IntWidth::U8),
        "U16" => CoreTy::Int(IntWidth::U16),
        "U32" => CoreTy::Int(IntWidth::U32),
        "U64" => CoreTy::Int(IntWidth::U64),
        "I64" => CoreTy::Int(IntWidth::I64),
        "U256" => CoreTy::Int(IntWidth::U256),
        "F32" => CoreTy::Float(FloatWidth::F32),
        "F64" => CoreTy::Float(FloatWidth::F64),
        other => {
            if core.structs.iter().any(|s| s.name == other) {
                CoreTy::Struct(other.to_owned(), Vec::new())
            } else {
                CoreTy::Enum(other.to_owned(), Vec::new())
            }
        }
    }
}

fn grammar_ast_type_expr(ast_ty: &str) -> TypeExpr {
    match ast_ty {
        "Unit" => TypeExpr::Unit,
        "Bool" => TypeExpr::Bool,
        "Str" => TypeExpr::Str,
        "Bytes" => TypeExpr::Bytes,
        "Int" => TypeExpr::Int,
        "U8" => TypeExpr::U8,
        "U16" => TypeExpr::U16,
        "U32" => TypeExpr::U32,
        "U64" => TypeExpr::U64,
        "I64" => TypeExpr::I64,
        "U256" => TypeExpr::U256,
        "F32" => TypeExpr::F32,
        "F64" => TypeExpr::F64,
        other => TypeExpr::Named(other.to_owned(), Vec::new()),
    }
}

fn str_lit(src: &str) -> Expr {
    Expr::Str(src.to_owned(), CoreTy::Str)
}

fn roundtrip_result_ty() -> CoreTy {
    CoreTy::Option(Box::new(CoreTy::Pair(
        Box::new(CoreTy::Str),
        Box::new(CoreTy::Bool),
    )))
}

fn highlight_result_ty() -> CoreTy {
    CoreTy::List(Box::new(CoreTy::Pair(
        Box::new(CoreTy::Str),
        Box::new(CoreTy::Str),
    )))
}

fn grammar_call(g: &CoreGrammar, op: GrammarOp, arg: Expr, result_ty: CoreTy) -> Expr {
    Expr::Call {
        builtin: None,
        target: CalleeTarget::Grammar {
            grammar: g.name.clone(),
            op,
        },
        callee: format!("{}{}", g.name, op.suffix()),
        args: vec![arg],
        result_ty,
    }
}

fn parse_str_expr(core: &CoreProgram, g: &CoreGrammar, src: Expr) -> Expr {
    let ast_ty = resolve_grammar_ast_ty(core, &g.ast_ty);
    grammar_call(g, GrammarOp::ParseStr, src, CoreTy::Option(Box::new(ast_ty)))
}

fn highlight_lex_expr(g: &CoreGrammar, src: Expr) -> Expr {
    let lex = grammar_call(g, GrammarOp::Lex, src, CoreTy::List(Box::new(CoreTy::Str)));
    grammar_call(g, GrammarOp::Highlight, lex, highlight_result_ty())
}

fn build_parse_str_test(
    core: &CoreProgram,
    g: &CoreGrammar,
    name: String,
    src: &str,
) -> TestDecl {
    TestDecl {
        name,
        hook_binds: Vec::new(),
        body: parse_str_expr(core, g, str_lit(src)),
    }
}

fn build_unparse_roundtrip_test(
    core: &CoreProgram,
    g: &CoreGrammar,
    name: String,
    src: &str,
) -> TestDecl {
    TestDecl {
        name,
        hook_binds: Vec::new(),
        body: unparse_roundtrip_expr(core, g, str_lit(src), 0),
    }
}

/// `parse_str(src)` re-parsed through `unparse`, yielding `Some((text, reparse == Some(ast)))`,
/// with its two local binders numbered from `first_binder`.
fn unparse_roundtrip_expr(
    core: &CoreProgram,
    g: &CoreGrammar,
    src: Expr,
    first_binder: u32,
) -> Expr {
    let ast_ty = resolve_grammar_ast_ty(core, &g.ast_ty);
    let opt_ast_ty = CoreTy::Option(Box::new(ast_ty.clone()));
    let pair_ty = CoreTy::Pair(Box::new(CoreTy::Str), Box::new(CoreTy::Bool));
    let res_ty = roundtrip_result_ty();
    let ast_var = VarId {
        id: first_binder,
        name_hint: "__ggen_ast".to_owned(),
    };
    let txt_var = VarId {
        id: first_binder + 1,
        name_hint: "__ggen_txt".to_owned(),
    };
    let parse_src = grammar_call(g, GrammarOp::ParseStr, src, opt_ast_ty.clone());
    let unparse_call = grammar_call(
        g,
        GrammarOp::Unparse,
        Expr::Var(ast_var.clone(), ast_ty.clone()),
        CoreTy::Str,
    );
    let reparse_call = grammar_call(
        g,
        GrammarOp::ParseStr,
        Expr::Var(txt_var.clone(), CoreTy::Str),
        opt_ast_ty.clone(),
    );
    let rt_eq = Expr::Binary {
        op: BinOp::Eq,
        mode: BinaryMode::Comparison,
        lhs: Box::new(reparse_call),
        rhs: Box::new(Expr::Some(
            Box::new(Expr::Var(ast_var.clone(), ast_ty)),
            opt_ast_ty,
        )),
        result_ty: CoreTy::Bool,
    };
    let some_body = Expr::Let {
        pat: Pat::Bind(txt_var.clone()),
        ty: None,
        value: Box::new(unparse_call),
        body: Box::new(Expr::Some(
            Box::new(Expr::Tuple(
                Box::new(Expr::Var(txt_var, CoreTy::Str)),
                Box::new(rt_eq),
                pair_ty,
            )),
            res_ty.clone(),
        )),
        result_ty: res_ty.clone(),
    };
    Expr::Match {
        scrutinee: Box::new(parse_src),
        arms: vec![
            (Pat::Some(Box::new(Pat::Bind(ast_var))), some_body),
            (Pat::None, Expr::None(res_ty.clone())),
        ],
        site: crate::lang::core_ir::CovSite::UNASSIGNED,
        result_ty: res_ty,
    }
}

fn build_highlight_lex_test(g: &CoreGrammar, name: String, src: &str) -> TestDecl {
    TestDecl {
        name,
        hook_binds: Vec::new(),
        body: highlight_lex_expr(g, str_lit(src)),
    }
}

fn build_eval_fn_test(eval_fn: &str, ret_ty: &CoreTy, name: String, src: &str) -> TestDecl {
    TestDecl {
        name,
        hook_binds: Vec::new(),
        body: Expr::Call {
            builtin: None,
            target: CalleeTarget::Fn(eval_fn.to_owned()),
            callee: eval_fn.to_owned(),
            args: vec![str_lit(src)],
            result_ty: ret_ty.clone(),
        },
    }
}

const PROBE_PARAM: &str = "kayo_ggen_src";
const PROBE_PARSE_FN: &str = "kayo_ggen_parse_str";
const PROBE_UNPARSE_FN: &str = "kayo_ggen_unparse_rt";
const PROBE_HIGHLIGHT_FN: &str = "kayo_ggen_highlight";

/// Tier-1 native probe shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tier1Probe {
    Parse,
    UnparseRoundtrip,
    Highlight,
}

/// Returns `core` plus one synthesized `fn(Str)` wrapper per [`Tier1Probe`] shape, so every Tier-1
/// native probe is a literal call: the persistent native runner then compiles the grammar once
/// per emitted program and reuses that runner for any probe set, instead of compiling a fresh
/// probe-specific batch crate. Returns `None` when the wrappers do not reseal (for example on a
/// name clash with a spec function), in which case probes stay inline grammar operations.
fn with_tier1_probe_fns(core: &CoreProgram, g: &CoreGrammar) -> Option<CoreProgram> {
    let src = || {
        Expr::Var(
            VarId {
                id: 0,
                name_hint: PROBE_PARAM.to_owned(),
            },
            CoreTy::Str,
        )
    };
    let pair = |b: TypeExpr| TypeExpr::pair(Box::new(TypeExpr::Str), Box::new(b));
    let probe_fns = [
        (
            PROBE_PARSE_FN,
            TypeExpr::Option(Box::new(grammar_ast_type_expr(&g.ast_ty))),
            parse_str_expr(core, g, src()),
        ),
        (
            PROBE_UNPARSE_FN,
            TypeExpr::Option(Box::new(pair(TypeExpr::Bool))),
            unparse_roundtrip_expr(core, g, src(), 1),
        ),
        (
            PROBE_HIGHLIGHT_FN,
            TypeExpr::List(Box::new(pair(TypeExpr::Str))),
            highlight_lex_expr(g, src()),
        ),
    ];
    core.try_reseal(|draft| {
        draft
            .fns
            .extend(probe_fns.into_iter().map(|(name, ret_ty, body)| FnDecl {
                name: name.to_owned(),
                origin: FnOrigin::Synthesized,
                type_params: Vec::new(),
                is_transparent: false,
                is_partial: false,
                decreases: None,
                requires: None,
                params: vec![Param {
                    name: PROBE_PARAM.to_owned(),
                    id: 0,
                    ty: TypeExpr::Str,
                }],
                ret_ty,
                body,
            }));
    })
    .ok()
}

/// Builds one Tier-1 native probe on `src`: a literal call to the [`with_tier1_probe_fns`] wrapper
/// when `wrapped`, otherwise the equivalent inline grammar operation on `core`.
fn tier1_native_test(
    core: &CoreProgram,
    g: &CoreGrammar,
    wrapped: bool,
    probe: Tier1Probe,
    name: String,
    src: &str,
) -> TestDecl {
    match (probe, wrapped) {
        (Tier1Probe::Parse, true) => {
            let ast_ty = resolve_grammar_ast_ty(core, &g.ast_ty);
            build_eval_fn_test(PROBE_PARSE_FN, &CoreTy::Option(Box::new(ast_ty)), name, src)
        }
        (Tier1Probe::Parse, false) => build_parse_str_test(core, g, name, src),
        (Tier1Probe::UnparseRoundtrip, true) => {
            build_eval_fn_test(PROBE_UNPARSE_FN, &roundtrip_result_ty(), name, src)
        }
        (Tier1Probe::UnparseRoundtrip, false) => build_unparse_roundtrip_test(core, g, name, src),
        (Tier1Probe::Highlight, true) => {
            build_eval_fn_test(PROBE_HIGHLIGHT_FN, &highlight_result_ty(), name, src)
        }
        (Tier1Probe::Highlight, false) => build_highlight_lex_test(g, name, src),
    }
}

/// Strictly grades one cross-leg parity pair (`CoreEval` vs `other_leg`):
/// - Rejects ANY transient outcome (`Incomplete`/`Error`/`NotRun`) and sets `*any_transient = true`
///   so transient runs can NEVER poison `GrammarGenSummaryKey`.
/// - Compares deterministic `Refused` outcomes exactly across legs; matching refusals pass only
///   for Tier-2 `eval_fn` parity probes and never mark the run transient.
/// - Enforces semantic expectations (`some(...)` on positive parse, `some(tuple(..., bool(true)))`
///   on positive unparse roundtrip, `none` on negative parse) so double-wrong legs never pass!
fn grade_parity_pair(
    other_leg_name: &str,
    label: &str,
    src: &str,
    expect: ProbeExpectation,
    co: &CanonicalOutcome,
    no: &CanonicalOutcome,
    any_transient: &mut bool,
) -> Result<(), String> {
    let is_transient = |o: &CanonicalOutcome| {
        matches!(
            o,
            CanonicalOutcome::Incomplete { .. }
                | CanonicalOutcome::Error { .. }
                | CanonicalOutcome::NotRun { .. }
                | CanonicalOutcome::Refused {
                    phase: crate::lang::compare::RefusalPhase::Static,
                    ..
                }
        )
    };
    if is_transient(co) || is_transient(no) {
        *any_transient = true;
        return Err(format!(
            "{label} had non-finished/transient outcome on {src:?} (core={co:?}, {other_leg_name}={no:?})"
        ));
    }
    if co != no {
        return Err(format!(
            "{label} disagreed between CoreEval and {other_leg_name} on {src:?} (core={co:?}, {other_leg_name}={no:?})"
        ));
    }
    let value = match co {
        CanonicalOutcome::Finished { value } => value,
        CanonicalOutcome::Refused { .. } if expect == ProbeExpectation::Tier2Parity => {
            // Both legs deterministically agreed on `Refused { phase: Runtime, .. }` for a Tier-2 probe.
            return Ok(());
        }
        CanonicalOutcome::Refused { code, .. } => {
            return Err(format!(
                "{label} refused `{code}` on both legs for {src:?} (expected a finished {expect:?} result)"
            ));
        }
        other => {
            return Err(format!(
                "{label} produced no comparable outcome on {src:?} ({other:?})"
            ));
        }
    };
    match expect {
        ProbeExpectation::PositiveParseSome => {
            if !value.starts_with("some(") {
                return Err(format!(
                    "{label} returned {value} (expected `some(...)`) on valid Purdom probe {src:?}"
                ));
            }
        }
        ProbeExpectation::PositiveUnparseRoundtrip => {
            if !(value.starts_with("some(tuple(") && value.ends_with(", bool(true)))")) {
                return Err(format!(
                    "{label} unparse roundtrip failed ({value}) on {src:?}"
                ));
            }
        }
        ProbeExpectation::NegativeParseNone => {
            if value != "none" {
                return Err(format!(
                    "{label} unexpectedly accepted negative probe {src:?} (got {value})"
                ));
            }
        }
        ProbeExpectation::PositiveHighlight | ProbeExpectation::Tier2Parity => {}
    }
    Ok(())
}

/// Evaluates a single CAS-cached cross-leg parity batch (`CoreEval` vs `other_leg`) and records
/// strict graded results into `g_summary` / `any_transient`.
#[expect(clippy::too_many_arguments, reason = "shared CAS cross-leg batch runner for Tier 1 and Tier 2")]
#[inline(never)]
fn run_parity_batch(
    base_core: &CoreProgram,
    g: &CoreGrammar,
    g_digest: ContentDigest,
    other_leg: CompareLeg,
    other_leg_name: &str,
    base_digest: &str,
    tier: &str,
    eval_fn: &str,
    hooks_digest: &str,
    wasm_hooks: &BTreeMap<String, Arc<kayo_hooks::WasmHookRuntime>>,
    outcomes_cache: &Outcomes<'_>,
    tests: &[TestDecl],
    meta: &[(String, String, ProbeExpectation)],
    g_summary: &mut GrammarFuzzSummary,
    any_transient: &mut bool,
) -> Result<(), LangError> {
    if tests.is_empty() {
        return Ok(());
    }
    let probes_digest = digest_probes(meta);
    let refs: Vec<&TestDecl> = tests.iter().collect();
    let core_outs = outcomes_cache.batch(
        OutcomeBatchKey::GrammarGen(GrammarGenBatchKey {
            leg: CompareLeg::CoreEval,
            base_digest,
            grammar_name: &g.name,
            grammar_digest: g_digest,
            tier,
            eval_fn,
            probe_count: tests.len() as u64,
            probes_digest,
            hooks_digest,
        }),
        tests.len(),
        || evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, base_core, &refs, wasm_hooks),
    )?;
    let other_outs = outcomes_cache.batch(
        OutcomeBatchKey::GrammarGen(GrammarGenBatchKey {
            leg: other_leg,
            base_digest,
            grammar_name: &g.name,
            grammar_digest: g_digest,
            tier,
            eval_fn,
            probe_count: tests.len() as u64,
            probes_digest,
            hooks_digest,
        }),
        tests.len(),
        || evaluate_core_leg_batch_with_hooks(other_leg, base_core, &refs, wasm_hooks),
    )?;
    for ((label, src, expect), (co, oo)) in meta.iter().zip(core_outs.iter().zip(other_outs.iter()))
    {
        if other_leg == CompareLeg::KoreLean
            && let CanonicalOutcome::Error { message } = oo
            && message.starts_with(KORE_LEAN_EMIT_GAP)
        {
            g_summary.skipped_probes += 1;
            let note = format!("{}: {other_leg_name} cannot express grammar probes ({message})", g.name);
            if !g_summary.skipped.contains(&note) {
                g_summary.skipped.push(note);
            }
            continue;
        }
        g_summary.total_probes += 1;
        match grade_parity_pair(other_leg_name, label, src, *expect, co, oo, any_transient) {
            Ok(()) => g_summary.passed += 1,
            Err(msg) => {
                g_summary.failed += 1;
                if g_summary.failures.len() < 32 {
                    g_summary.failures.push(msg);
                }
            }
        }
    }
    Ok(())
}

/// Runs deterministic CAS-cached grammar-driven cross-leg parity checks (`CoreEval` vs `Native`,
/// plus capped Tier-1 `Lean` / `kore-lean` checks when `legs` requests them) across every Tier-A
/// grammar in `base_core.grammars` (plus Tier-2 `driver = "source"` `eval_fn` parity when
/// `eval_fn_opt` points to a single-`Str`-parameter function). Requested legs, grammars, and
/// tiers that are not graded are listed in [`GrammarFuzzSummary::skipped`].
///
/// # Errors
/// Returns [`LangError`] on unexpected artifact cache I/O failures.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "orchestrates Tier-1 grammar-intrinsic (Native + optional Lean) and Tier-2 source-eval CAS batches"
)]
pub(super) fn run_grammar_cross_leg_parity(
    base_core: &CoreProgram,
    eval_fn_opt: Option<&str>,
    legs: &[CompareLeg],
    wasm_hooks: &BTreeMap<String, Arc<kayo_hooks::WasmHookRuntime>>,
    outcomes_cache: &Outcomes<'_>,
) -> Result<GrammarFuzzSummary, LangError> {
    if base_core.grammars.is_empty() {
        return Ok(GrammarFuzzSummary::default());
    }
    let mut aggregate = GrammarFuzzSummary::default();
    let mut runnable = |leg: CompareLeg| {
        if !legs.contains(&leg) {
            return false;
        }
        match unavailable_reason(leg) {
            None => true,
            Some(reason) => {
                aggregate
                    .skipped
                    .push(format!("{} leg requested but not run: {reason}", leg.as_str()));
                false
            }
        }
    };
    let run_native = runnable(CompareLeg::Native);
    let run_lean = runnable(CompareLeg::Lean);
    let run_kore_lean = runnable(CompareLeg::KoreLean);
    if !run_native && !run_lean && !run_kore_lean {
        return Ok(aggregate);
    }

    let hooks_digest = compute_hooks_digest(wasm_hooks);
    let legs_tag = std::iter::once("core-eval")
        .chain(run_native.then_some("native"))
        .chain(run_lean.then_some("lean"))
        .chain(run_kore_lean.then_some("kore-lean"))
        .collect::<Vec<_>>()
        .join(",");
    let default_cfg = GrammarGenConfig::default();

    // Resolve optional Tier-2 `driver = "source"` evaluator (`fn(Str) -> AnyCoreTy`).
    let tier2_fn: Option<(&str, CoreTy)> = eval_fn_opt.and_then(|name| {
        base_core
            .fns
            .iter()
            .find(|f| {
                f.name == name
                    && f.params.len() == 1
                    && f.params[0].ty == TypeExpr::Str
                    && f.type_params.is_empty()
            })
            .map(|f| (f.name.as_str(), f.body.ty().clone()))
    });
    if let Some(name) = eval_fn_opt {
        if tier2_fn.is_none() {
            aggregate.skipped.push(format!(
                "tier-2 `{name}` not run: not a monomorphic single-`Str` function"
            ));
        } else if !run_native {
            aggregate
                .skipped
                .push(format!("tier-2 `{name}` not run: requires the native leg"));
        }
    }
    let eval_fn_key = tier2_fn.as_ref().map_or("", |(n, _)| *n);

    let base_table = base_core.digest_table();

    for g in &base_core.grammars {
        if g.is_data_dependent() {
            aggregate.skipped.push(format!(
                "grammar `{}` not probed: data-dependent grammars have no synthesized probes",
                g.name
            ));
            continue;
        }
        if let Some(scanner) = g.scanner_machine() {
            aggregate.skipped.push(format!(
                "grammar `{}` not probed: scanner-backed by machine `{scanner}`",
                g.name
            ));
            continue;
        }
        if g.lr_table.as_ref().is_some_and(|t| t.state_limit_exceeded) {
            aggregate.skipped.push(format!(
                "grammar `{}` not probed: LALR(1) state limit exceeded",
                g.name
            ));
            continue;
        }
        // Use the grammar's transitive Merkle-SCC digest (`DefDigest::transitive`) so edits to
        // AST `enum`/`struct` definitions referenced by `g` properly invalidate Tier-1 CAS while
        // edits to unrelated spec functions keep true early cutoff!
        let g_digest = base_table
            .defs
            .get(&(DeclNamespace::Grammar, g.name.clone()))
            .map_or_else(|| canon_core_grammar(g), |d| d.transitive);
        // Cheap read-only slice eligibility check BEFORE `read_json` so warm CAS hits never
        // clone or reseal `base_core`!
        let needed_types = tier1_needed_types(&base_table, g);
        let summary_base_digest = if eval_fn_key.is_empty() && needed_types.is_some() {
            ""
        } else {
            base_core.semantic_digest.as_str()
        };
        let summary_key_for =
            |base_digest: &str, tc: &crate::lang::cache::ToolchainId| {
                GrammarGenSummaryKey {
                    base_digest,
                    grammar_name: &g.name,
                    grammar_digest: g_digest,
                    eval_fn: eval_fn_key,
                    legs_tag: &legs_tag,
                    hooks_digest: &hooks_digest,
                    max_k2: default_cfg.max_k2 as u64,
                    max_negatives: default_cfg.max_negatives as u64,
                }
                .to_cache_key(tc.clone())
            };

        if let Some(cached) = outcomes_cache
            .read_json::<GrammarFuzzSummary>(|tc| summary_key_for(summary_base_digest, tc))?
        {
            aggregate.absorb(cached);
            continue;
        }

        let sliced_tier1 = needed_types
            .as_ref()
            .and_then(|needed| materialize_tier1_slice(base_core, g, needed));
        // If `tier1_needed_types` predicted sliceability (`summary_base_digest == ""`) but
        // `materialize_tier1_slice` fell back to `base_core`, check the unsliced summary slot
        // before running synthesis so fallback entries do not suffer permanent cache misses.
        if summary_base_digest.is_empty()
            && sliced_tier1.is_none()
            && let Some(cached) = outcomes_cache.read_json::<GrammarFuzzSummary>(|tc| {
                summary_key_for(base_core.semantic_digest.as_str(), tc)
            })?
        {
            aggregate.total_probes += cached.total_probes;
            aggregate.passed += cached.passed;
            aggregate.failed += cached.failed;
            aggregate.grammars_checked.extend(cached.grammars_checked);
            for f in cached.failures {
                if aggregate.failures.len() < 32 {
                    aggregate.failures.push(f);
                }
            }
            continue;
        }
        let tier1_core = sliced_tier1.as_deref().unwrap_or(base_core);
        let tier1_base_digest = if sliced_tier1.is_some() {
            ""
        } else {
            base_core.semantic_digest.as_str()
        };

        let synth = cached_default_synthesis(g);
        // Prioritize Purdom k=1 production coverage BEFORE Tribble k=2 so large grammars
        // (e.g. KayoLang) cover maximal distinct productions on Native rather than starving
        // Purdom behind 512 k=2 sentences.
        let purdom_texts: Vec<String> = synth
            .purdom
            .sentences
            .iter()
            .map(|s| s.text.clone())
            .collect();
        let mut pos_probes = select_even(&purdom_texts, MAX_TIER1_PURDOM_PROBES);
        let mut seen_pos: std::collections::BTreeSet<String> = pos_probes.iter().cloned().collect();
        let k2_texts: Vec<String> = synth
            .k2
            .iter()
            .map(|s| s.text.clone())
            .filter(|t| !seen_pos.contains(t))
            .collect();
        for s in select_even(&k2_texts, MAX_TIER1_K2_PROBES) {
            if seen_pos.insert(s.clone()) {
                pos_probes.push(s);
            }
        }
        let neg_probes: Vec<String> = select_even(
            &synth
                .negatives
                .iter()
                .map(|n| n.text.clone())
                .collect::<Vec<_>>(),
            MAX_TIER1_NEG_PROBES,
        );

        let mut g_summary = GrammarFuzzSummary {
            grammars_checked: vec![g.name.clone()],
            ..GrammarFuzzSummary::default()
        };
        let mut any_transient = false;

        // --- Tier 1 (Native): `G_parse_str` + `G_unparse` roundtrip + `G_highlight(G_lex)` ---
        if run_native {
            let probe_core = with_tier1_probe_fns(tier1_core, g).map(Box::new);
            let wrapped = probe_core.is_some();
            let mut t1_tests: Vec<TestDecl> = Vec::new();
            let mut t1_meta: Vec<(String, String, ProbeExpectation)> = Vec::new();
            for (i, src) in pos_probes.iter().enumerate() {
                t1_tests.push(tier1_native_test(
                    tier1_core,
                    g,
                    wrapped,
                    Tier1Probe::Parse,
                    format!("__ggen_pos_{i}"),
                    src,
                ));
                t1_meta.push((
                    format!("{}::parse_str(pos#{i})", g.name),
                    src.clone(),
                    ProbeExpectation::PositiveParseSome,
                ));
                t1_tests.push(tier1_native_test(
                    tier1_core,
                    g,
                    wrapped,
                    Tier1Probe::UnparseRoundtrip,
                    format!("__ggen_unp_{i}"),
                    src,
                ));
                t1_meta.push((
                    format!("{}::unparse_rt(pos#{i})", g.name),
                    src.clone(),
                    ProbeExpectation::PositiveUnparseRoundtrip,
                ));
                t1_tests.push(tier1_native_test(
                    tier1_core,
                    g,
                    wrapped,
                    Tier1Probe::Highlight,
                    format!("__ggen_hl_{i}"),
                    src,
                ));
                t1_meta.push((
                    format!("{}::highlight(lex(pos#{i}))", g.name),
                    src.clone(),
                    ProbeExpectation::PositiveHighlight,
                ));
            }
            for (i, src) in neg_probes.iter().enumerate() {
                t1_tests.push(tier1_native_test(
                    tier1_core,
                    g,
                    wrapped,
                    Tier1Probe::Parse,
                    format!("__ggen_neg_{i}"),
                    src,
                ));
                t1_meta.push((
                    format!("{}::parse_str(neg#{i})", g.name),
                    src.clone(),
                    ProbeExpectation::NegativeParseNone,
                ));
            }
            run_parity_batch(
                probe_core.as_deref().unwrap_or(tier1_core),
                g,
                g_digest,
                CompareLeg::Native,
                "Native",
                tier1_base_digest,
                "tier1-intrinsic",
                "",
                &hooks_digest,
                wasm_hooks,
                outcomes_cache,
                &t1_tests,
                &t1_meta,
                &mut g_summary,
                &mut any_transient,
            )?;
        }

        // --- Tier 1 (Lean / kore-lean, capped 12 probes): `G_parse_str` + `G_highlight(G_lex)` ---
        let capped_legs = [
            (run_lean, CompareLeg::Lean, "Lean", "tier1-lean", "l"),
            (run_kore_lean, CompareLeg::KoreLean, "kore-lean", "tier1-kore-lean", "k"),
        ];
        for (enabled, leg, leg_name, tier, tag) in capped_legs {
            if !enabled {
                continue;
            }
            let capped_pos = select_even(&pos_probes, MAX_LEAN_POS_PROBES);
            let capped_neg = select_even(&neg_probes, MAX_LEAN_NEG_PROBES);
            let mut l_tests: Vec<TestDecl> = Vec::new();
            let mut l_meta: Vec<(String, String, ProbeExpectation)> = Vec::new();
            let label = leg.as_str();
            for (i, src) in capped_pos.iter().enumerate() {
                l_tests.push(build_parse_str_test(
                    tier1_core,
                    g,
                    format!("__ggen_{tag}pos_{i}"),
                    src,
                ));
                l_meta.push((
                    format!("{}::{label}::parse_str(pos#{i})", g.name),
                    src.clone(),
                    ProbeExpectation::PositiveParseSome,
                ));
                l_tests.push(build_highlight_lex_test(
                    g,
                    format!("__ggen_{tag}hl_{i}"),
                    src,
                ));
                l_meta.push((
                    format!("{}::{label}::highlight(lex(pos#{i}))", g.name),
                    src.clone(),
                    ProbeExpectation::PositiveHighlight,
                ));
            }
            for (i, src) in capped_neg.iter().enumerate() {
                l_tests.push(build_parse_str_test(
                    tier1_core,
                    g,
                    format!("__ggen_{tag}neg_{i}"),
                    src,
                ));
                l_meta.push((
                    format!("{}::{label}::parse_str(neg#{i})", g.name),
                    src.clone(),
                    ProbeExpectation::NegativeParseNone,
                ));
            }
            run_parity_batch(
                tier1_core,
                g,
                g_digest,
                leg,
                leg_name,
                tier1_base_digest,
                tier,
                "",
                &hooks_digest,
                wasm_hooks,
                outcomes_cache,
                &l_tests,
                &l_meta,
                &mut g_summary,
                &mut any_transient,
            )?;
        }

        // --- Tier 2: `driver = "source"` Spec-Eval Cross-Leg Batch (dynamic `f.ret_ty`) ---
        if run_native && let Some((eval_fn, ret_ty)) = &tier2_fn {
            let mut t2_tests: Vec<TestDecl> = Vec::new();
            let mut t2_meta: Vec<(String, String, ProbeExpectation)> = Vec::new();
            for (i, src) in pos_probes.iter().take(24).enumerate() {
                t2_tests.push(build_eval_fn_test(
                    eval_fn,
                    ret_ty,
                    format!("__ggen_t2_pos_{i}"),
                    src,
                ));
                t2_meta.push((
                    format!("{eval_fn}(pos#{i})"),
                    src.clone(),
                    ProbeExpectation::Tier2Parity,
                ));
            }
            for (i, src) in neg_probes.iter().take(16).enumerate() {
                t2_tests.push(build_eval_fn_test(
                    eval_fn,
                    ret_ty,
                    format!("__ggen_t2_neg_{i}"),
                    src,
                ));
                t2_meta.push((
                    format!("{eval_fn}(neg#{i})"),
                    src.clone(),
                    ProbeExpectation::Tier2Parity,
                ));
            }
            run_parity_batch(
                base_core,
                g,
                g_digest,
                CompareLeg::Native,
                "Native",
                &base_core.semantic_digest,
                "tier2-source-eval",
                eval_fn,
                &hooks_digest,
                wasm_hooks,
                outcomes_cache,
                &t2_tests,
                &t2_meta,
                &mut g_summary,
                &mut any_transient,
            )?;
        }

        // Never persist summaries containing transient `Incomplete`/`Error`/`NotRun` outcomes,
        // and key the stored summary by whether Tier-1 actually ran on a materialized slice so
        // an unsliced fallback never pollutes the `base_digest = ""` early-cutoff slot.
        if !any_transient {
            let store_base_digest = if eval_fn_key.is_empty() && sliced_tier1.is_some() {
                ""
            } else {
                base_core.semantic_digest.as_str()
            };
            outcomes_cache.store_json(|tc| summary_key_for(store_base_digest, tc), &g_summary)?;
        }

        aggregate.absorb(g_summary);
    }

    Ok(aggregate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::MemoryCache;

    #[test]
    fn grammar_fuzz_cross_leg_parity_and_cas_caching_on_tier1_and_tier2() {
        let src = r#"
enum Expr { Num(Int), Add(Expr, Expr), Mul(Expr, Expr) }
tokens Lex {
    #[skip] LineComment = "//[^\n]*",
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            left Expr::Mul;
            left Expr::Add;
        }
    }
}
fn eval_expr(e: Expr) -> Int {
    match e {
        Expr::Num(n) => n,
        Expr::Add(a, b) => eval_expr(a) + eval_expr(b),
        Expr::Mul(a, b) => eval_expr(a) * eval_expr(b),
    }
}
fn run_source(s: Str) -> Option<Int> {
    match ExprG_parse_str(s) {
        Option::Some(e) => Option::Some(eval_expr(e)),
        Option::None => Option::None,
    }
}
"#;
        let core = crate::lang::elaborate_spec(src).expect("elaborate ExprG");
        let mem = MemoryCache::new();
        let outcomes = Outcomes::new(Some(&mem));
        let hooks = BTreeMap::new();

        // Cold run: exercises Tier-1 (`parse_str` + `unparse` roundtrip + `highlight(lex)`)
        // including multi-NT `TypedNonTerm` prec parens & Comment-before-Ws, plus Tier-2 `run_source`!
        let s1 = run_grammar_cross_leg_parity(
            &core,
            Some("run_source"),
            &[CompareLeg::CoreEval, CompareLeg::Native],
            &hooks,
            &outcomes,
        )
        .expect("cold grammar cross-leg parity");
        assert!(
            s1.failures.is_empty(),
            "CoreEval vs Native parity failed: {:?}",
            s1.failures
        );
        assert!(
            s1.total_probes >= 25,
            "expected >=25 probes, got {}",
            s1.total_probes
        );
        assert_eq!(s1.passed, s1.total_probes);
        assert_eq!(s1.grammars_checked, vec!["ExprG".to_owned()]);

        // Warm run: 100% CAS summary hit, identical result!
        let s2 = run_grammar_cross_leg_parity(
            &core,
            Some("run_source"),
            &[CompareLeg::CoreEval, CompareLeg::Native],
            &hooks,
            &outcomes,
        )
        .expect("warm grammar cross-leg parity");
        assert_eq!(s1, s2);
    }

    #[test]
    fn tier1_native_probes_are_literal_wrapper_calls_matching_inline_grammar_ops() {
        let core = crate::lang::elaborate_spec(
            r#"
enum Expr { Num(Int), Add(Expr, Expr) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar G: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        "(" e:Expr ")" <-> e;
        precedence { left Expr::Add; }
    }
}
fn unrelated() -> Int { 1 }
"#,
        )
        .expect("spec");
        let g = &core.grammars[0];
        let base_table = core.digest_table();
        let needed = tier1_needed_types(&base_table, g).expect("grammar closure is isolated");
        let sliced =
            materialize_tier1_slice(&core, g, &needed).expect("grammar closure materializes");
        let probe_core = with_tier1_probe_fns(&sliced, g).expect("probe wrappers reseal");
        let shapes = [
            Tier1Probe::Parse,
            Tier1Probe::UnparseRoundtrip,
            Tier1Probe::Highlight,
        ];
        let mut wrapped = Vec::new();
        let mut inline = Vec::new();
        for src in ["1 + (2 + 3)", "1 +", "", " ( 4 ) "] {
            for probe in shapes {
                let n = wrapped.len();
                let wrapped_test =
                    tier1_native_test(&sliced, g, true, probe, format!("__ggen_w{n}"), src);
                assert!(
                    crate::lang::compare::supports_native_request(&probe_core, &wrapped_test),
                    "{probe:?} on {src:?} must be a literal native runner request"
                );
                wrapped.push(wrapped_test);
                inline.push(tier1_native_test(
                    &sliced,
                    g,
                    false,
                    probe,
                    format!("__ggen_i{n}"),
                    src,
                ));
            }
        }
        let hooks = BTreeMap::new();
        let wrapped_refs: Vec<&TestDecl> = wrapped.iter().collect();
        let inline_refs: Vec<&TestDecl> = inline.iter().collect();
        let inline_outs =
            evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &sliced, &inline_refs, &hooks);
        assert!(
            inline_outs
                .iter()
                .all(|o| matches!(o, CanonicalOutcome::Finished { .. })),
            "{inline_outs:?}"
        );
        for leg in [CompareLeg::CoreEval, CompareLeg::Native] {
            assert_eq!(
                evaluate_core_leg_batch_with_hooks(leg, &probe_core, &wrapped_refs, &hooks),
                inline_outs,
                "{leg:?}"
            );
        }
    }

    #[test]
    fn grammar_fuzz_sabotage_double_error_double_none_and_transient_outcomes_never_pass() {
        let mut any_transient = false;
        let err = CanonicalOutcome::Error {
            message: "rustc failed".to_owned(),
        };
        assert!(
            grade_parity_pair(
                "Native",
                "t",
                "0",
                ProbeExpectation::PositiveParseSome,
                &err,
                &err,
                &mut any_transient,
            )
            .is_err(),
            "double-Error must NEVER pass"
        );
        assert!(any_transient, "Error outcome must flag any_transient");

        let mut transient_inc = false;
        let inc = CanonicalOutcome::Incomplete {
            reason: "timeout".to_owned(),
        };
        assert!(
            grade_parity_pair(
                "Native",
                "t",
                "0",
                ProbeExpectation::Tier2Parity,
                &inc,
                &inc,
                &mut transient_inc,
            )
            .is_err(),
            "double-Incomplete must NEVER pass"
        );
        assert!(transient_inc);

        let mut transient_fin = false;
        let none = CanonicalOutcome::Finished {
            value: "none".to_owned(),
        };
        assert!(
            grade_parity_pair(
                "Native",
                "pos",
                "1 + 2",
                ProbeExpectation::PositiveParseSome,
                &none,
                &none,
                &mut transient_fin,
            )
            .is_err(),
            "double-None on positive Purdom probe must NEVER pass"
        );
        assert!(!transient_fin);

        let some_bad = CanonicalOutcome::Finished {
            value: "some(ctor(E::Num(int(0))))".to_owned(),
        };
        assert!(
            grade_parity_pair(
                "Native",
                "neg",
                "1 +",
                ProbeExpectation::NegativeParseNone,
                &some_bad,
                &some_bad,
                &mut transient_fin,
            )
            .is_err(),
            "double-Some on negative probe must NEVER pass"
        );
    }

    #[test]
    fn grammar_fuzz_refusals_are_deterministic_not_transient() {
        let refused = |code: &str| CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: crate::lang::compare::RefusalPhase::Runtime,
        };
        let mut any_transient = false;
        assert_eq!(
            grade_parity_pair(
                "Native",
                "t2",
                "1 +",
                ProbeExpectation::Tier2Parity,
                &refused("parse-error"),
                &refused("parse-error"),
                &mut any_transient,
            ),
            Ok(()),
            "matching Tier-2 refusals must pass"
        );
        assert!(
            grade_parity_pair(
                "Native",
                "t2",
                "1 +",
                ProbeExpectation::Tier2Parity,
                &refused("parse-error"),
                &refused("int-overflow"),
                &mut any_transient,
            )
            .is_err(),
            "differing refusal codes must disagree"
        );
        assert!(
            grade_parity_pair(
                "Native",
                "pos",
                "1",
                ProbeExpectation::PositiveParseSome,
                &refused("parse-error"),
                &refused("parse-error"),
                &mut any_transient,
            )
            .is_err(),
            "a refused positive parse probe must fail"
        );
        assert!(!any_transient, "refusals must never mark a run transient");
    }

    #[test]
    fn grammar_fuzz_tier1_transitive_digest_invalidates_on_ast_edit_but_cuts_off_unrelated_fn() {
        let base = crate::lang::elaborate_spec(
            r#"
enum Expr { Num(Int) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar G: Lex <-> Expr { Expr { Num(n) <-> Expr::Num(n); } }
fn unrelated() -> Int { 1 }
"#,
        )
        .expect("base");
        let fn_edited = crate::lang::elaborate_spec(
            r#"
enum Expr { Num(Int) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar G: Lex <-> Expr { Expr { Num(n) <-> Expr::Num(n); } }
fn unrelated() -> Int { 2 }
"#,
        )
        .expect("fn_edited");
        let ast_edited = crate::lang::elaborate_spec(
            r#"
enum Expr { Num(U64) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: U64 = "[0-9]+", }
grammar G: Lex <-> Expr { Expr { Num(n) <-> Expr::Num(n); } }
fn unrelated() -> Int { 1 }
"#,
        )
        .expect("ast_edited");
        let ast_only_edited = crate::lang::elaborate_spec(
            r#"
enum Expr { Num(Int), Extra }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar G: Lex <-> Expr { Expr { Num(n) <-> Expr::Num(n); } }
fn unrelated() -> Int { 1 }
"#,
        )
        .expect("ast_only_edited");

        let d = |c: &CoreProgram| {
            c.digest_table()
                .defs
                .get(&(DeclNamespace::Grammar, "G".to_owned()))
                .expect("grammar G digest")
                .transitive
        };
        assert_eq!(
            d(&base),
            d(&fn_edited),
            "editing an unrelated fn must preserve Tier-1 grammar transitive digest (early cutoff)"
        );
        assert_ne!(
            d(&base),
            d(&ast_edited),
            "editing referenced AST enum + token must invalidate Tier-1 grammar transitive digest"
        );
        assert_ne!(
            d(&base),
            d(&ast_only_edited),
            "editing ONLY the referenced AST enum (without touching grammar block!) must invalidate Tier-1 CAS"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "covers persistent cache, ephemeral toolchain, and runtime/static Refused parity")]
    fn grammar_fuzz_p1_13_to_p1_15_persistent_ephemeral_and_tier2_refused_parity() {
        use crate::lang::cache::ArtifactCache;
        struct StrictPersistentCache(MemoryCache);
        impl ArtifactCache for StrictPersistentCache {
            fn is_persistent(&self) -> bool {
                true
            }
            fn get_blob(
                &self,
                digest: &ContentDigest,
            ) -> Result<Option<crate::lang::cache::CacheBlob>, crate::lang::cache::CacheError> {
                self.0.get_blob(digest)
            }
            fn put_blob(
                &self,
                kind: crate::lang::cache::CacheArtifactKind,
                schema: u16,
                deps: &[ContentDigest],
                payload: &[u8],
            ) -> Result<ContentDigest, crate::lang::cache::CacheError> {
                self.0.put_blob(kind, schema, deps, payload)
            }
            fn get_ref(
                &self,
                domain: &str,
                key: &crate::lang::cache::CacheKey,
            ) -> Result<Option<ContentDigest>, crate::lang::cache::CacheError> {
                self.0.get_ref(domain, key)
            }
            fn put_ref(
                &self,
                domain: &str,
                key: &crate::lang::cache::CacheKey,
                digest: ContentDigest,
            ) -> Result<(), crate::lang::cache::CacheError> {
                if !key.toolchain.is_persistable() {
                    return Err(crate::lang::cache::CacheError::EphemeralToolchain {
                        namespace: domain.to_owned(),
                        exe_digest: key.toolchain.exe_digest.clone(),
                    });
                }
                self.0.put_ref(domain, key, digest)
            }
            fn acquire_lease(
                &self,
                domain: &str,
            ) -> Result<crate::lang::cache::CacheLeaseGuard, crate::lang::cache::CacheError> {
                self.0.acquire_lease(domain)
            }
        }

        // P1-14: Agreeing deterministic Tier-2 `Refused { Runtime }` passes without marking transient.
        let r1 = CanonicalOutcome::Refused {
            phase: crate::lang::compare::RefusalPhase::Runtime,
            code: "parse-failed".to_owned(),
        };
        let mut any_transient = false;
        let res = grade_parity_pair(
            "Native",
            "eval_source(neg#0)",
            "bad input",
            ProbeExpectation::Tier2Parity,
            &r1,
            &r1,
            &mut any_transient,
        );
        assert!(res.is_ok(), "agreeing Tier-2 runtime Refused must pass: {res:?}");
        assert!(
            !any_transient,
            "agreeing deterministic Tier-2 runtime Refused must NOT set any_transient"
        );
        let static_ref = CanonicalOutcome::Refused {
            code: "static-harness-bug".to_owned(),
            phase: crate::lang::compare::RefusalPhase::Static,
        };
        let mut static_transient = false;
        assert!(
            grade_parity_pair(
                "Native",
                "eval_source(neg#0)",
                "bad input",
                ProbeExpectation::Tier2Parity,
                &static_ref,
                &static_ref,
                &mut static_transient,
            )
            .is_err(),
            "RefusalPhase::Static harness bug on Tier-2 probe must NEVER pass"
        );
        assert!(static_transient);

        // P1-13: `Outcomes::store_json` / `read_json` never crash when cache is persistent
        // (`is_persistent() == true`) and toolchain is ephemeral!
        let persistent = StrictPersistentCache(MemoryCache::new());
        let outcomes = Outcomes::new(Some(&persistent));
        let sample = GrammarFuzzSummary {
            total_probes: 3,
            passed: 3,
            failed: 0,
            grammars_checked: vec!["G".to_owned()],
            failures: Vec::new(),
            ..GrammarFuzzSummary::default()
        };
        let key_fn = |tc: &crate::lang::cache::ToolchainId| {
            GrammarGenSummaryKey {
                base_digest: "b",
                grammar_name: "G",
                grammar_digest: ContentDigest::from_bytes([1u8; 32]),
                eval_fn: "",
                legs_tag: "core-eval,native",
                hooks_digest: "h",
                max_k2: 16,
                max_negatives: 16,
            }
            .to_cache_key(tc.clone())
        };
        outcomes
            .store_json(key_fn, &sample)
            .expect("store_json must never fail on persistent cache even with ephemeral toolchain");
        let _ = outcomes
            .read_json::<GrammarFuzzSummary>(key_fn)
            .expect("read_json must never fail on persistent cache");
    }
}

#![forbid(unsafe_code)]
//! Live Z3 SMT verification for `kayo-lang` specifications (`kayo dsl prove`).
//!
//! Discharges three classes of proof obligations against live `z3 -in -smt2`:
//! 1. **Pure equational `law`s** (`forall x: T, ... . P(x)`): proves universal validity (`unsat`
//!    on `¬P`) or returns a concrete Z3 counterexample model (`sat`).
//! 2. **1-step inductive machine laws** (`forall [s1, s2] in M::steps. P(s1, s2)`): verifies
//!    every rule transition of machine `M` (including tape patterns, automatic framing of
//!    untouched tapes, and `where` `requires`/`let` clauses), reporting `Proved` when all rules
//!    preserve `P` or `Refuted` naming the exact violating rule and counterexample state.
//! 3. **Rule guard disjointness & static checked-arithmetic bounds**: discharges syntactically
//!    unresolved overlapping rule pairs (`guard_a ∧ guard_b` `unsat`) and checks fixed-width
//!    checked `+`/`-`/`*` sites under rule/function `requires` preconditions.

use crate::lang::ast::{
    BinOp, Expr, FnDecl, LawBody, LawDecl, Pat, RuleDecl, TypeExpr, UnOp, WhereClause,
};
use crate::lang::check::rules_provably_disjoint;
use crate::lang::core_ir::{CoreMachine, CoreProgram};
use crate::lang::span::LangError;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

const U256_MAX_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const U256_MOD_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";

/// Verdict for a single `law` obligation discharged by Z3.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LawProofStatus {
    /// Negation of the law is `unsat` — universally valid.
    Proved,
    /// Negation of the law is `sat` — concrete counterexample found.
    Refuted,
    /// Z3 returned `unknown` or the law uses constructs outside the SMT fragment.
    Unknown,
}

/// Proof result for one `law` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LawProofEntry {
    /// Law identifier.
    pub name: String,
    /// Prover status.
    pub status: LawProofStatus,
    /// Concrete counterexample or diagnostic note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Z3 verdict for a syntactically unresolved pair of rules in the same machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OverlapZ3Status {
    /// `guard_a ∧ guard_b` is `unsat` — Z3 proved the two rules are disjoint.
    Disjoint,
    /// `guard_a ∧ guard_b` is `sat` — concrete state where both rules can fire.
    Overlapping,
    /// Guards use constructs outside the SMT fragment or Z3 returned `unknown`.
    Unknown,
}

/// Z3 overlap-disjointness result for one rule pair.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OverlapProofEntry {
    /// Machine name.
    pub machine: String,
    /// First rule name.
    pub rule_a: String,
    /// Second rule name.
    pub rule_b: String,
    /// Disjointness verdict.
    pub status: OverlapZ3Status,
    /// Witness state or diagnostic note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Advisory warning when Z3 finds a reachable overflow/underflow for a checked fixed-width op.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BoundsWarning {
    /// Location (`Machine::rule` or `fn name`).
    pub location: String,
    /// Human-readable operation description (e.g. `U64::Add`).
    pub op: String,
    /// Concrete Z3 counterexample model triggering overflow/underflow.
    pub counterexample: String,
}

/// Summary report from [`prove_core_laws_with_z3`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProveReport {
    /// Total `law` declarations inspected.
    pub total: usize,
    /// Number of laws proved (`unsat` negation).
    pub proved: usize,
    /// Number of laws refuted with a concrete counterexample.
    pub refuted: usize,
    /// Number of laws outside the SMT fragment or `unknown`.
    pub unknown: usize,
    /// Per-law results.
    pub laws: Vec<LawProofEntry>,
    /// Z3 guard-disjointness checks for syntactically unresolved rule pairs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub overlaps: Vec<OverlapProofEntry>,
    /// Number of checked fixed-width arithmetic sites proven overflow-free by Z3.
    #[serde(default)]
    pub bounds_safe: usize,
    /// Checked fixed-width arithmetic sites where Z3 found a reachable overflow/underflow.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bounds_warnings: Vec<BoundsWarning>,
}

impl ProveReport {
    /// Returns `true` when zero laws were refuted.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.refuted == 0
    }

    /// Number of syntactically unresolved rule pairs proven disjoint by Z3.
    #[must_use]
    pub fn overlaps_proven_disjoint(&self) -> usize {
        self.overlaps
            .iter()
            .filter(|o| o.status == OverlapZ3Status::Disjoint)
            .count()
    }

    /// Render a concise human-readable proof summary.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "dsl prove (Z3): {} laws ({} proved, {} refuted, {} unknown) | {} overlaps ({} z3-disjoint) | bounds ({} safe, {} possible-overflow)",
            self.total,
            self.proved,
            self.refuted,
            self.unknown,
            self.overlaps.len(),
            self.overlaps_proven_disjoint(),
            self.bounds_safe,
            self.bounds_warnings.len(),
        );
        for l in &self.laws {
            match &l.detail {
                Some(d) => {
                    let _ = writeln!(out, "  [law {:?}] {}: {d}", l.status, l.name);
                }
                None => {
                    let _ = writeln!(out, "  [law {:?}] {}", l.status, l.name);
                }
            }
        }
        for o in &self.overlaps {
            match &o.detail {
                Some(d) => {
                    let _ = writeln!(
                        out,
                        "  [overlap {:?}] {}: {} <-> {}: {d}",
                        o.status, o.machine, o.rule_a, o.rule_b
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "  [overlap {:?}] {}: {} <-> {}",
                        o.status, o.machine, o.rule_a, o.rule_b
                    );
                }
            }
        }
        for w in &self.bounds_warnings {
            let _ = writeln!(
                out,
                "  [bounds warn] {} ({}): {}",
                w.location, w.op, w.counterexample
            );
        }
        out
    }
}

/// Returns `true` when the `z3` solver binary is available on `PATH`.
#[must_use]
pub fn z3_available() -> bool {
    Command::new("z3")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Discharge every `law`, syntactically unresolved rule overlap, and checked-arithmetic
/// bounds obligation in `core` using live `z3`.
///
/// # Errors
///
/// Returns [`LangError`] if `z3` is not installed or fails to execute.
pub fn prove_core_laws_with_z3(core: &CoreProgram) -> Result<ProveReport, LangError> {
    let fns_by_name: BTreeMap<&str, &FnDecl> =
        core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let consts_by_name: BTreeMap<&str, (&Expr, &TypeExpr)> = core
        .consts
        .iter()
        .map(|c| (c.name.as_str(), (&c.value, &c.ty)))
        .collect();

    let mut entries = Vec::with_capacity(core.laws.len());
    let mut proved = 0_usize;
    let mut refuted = 0_usize;
    let mut unknown = 0_usize;

    for law in &core.laws {
        let entry = discharge_single_law(law, core, &fns_by_name, &consts_by_name)?;
        match entry.status {
            LawProofStatus::Proved => proved += 1,
            LawProofStatus::Refuted => refuted += 1,
            LawProofStatus::Unknown => unknown += 1,
        }
        entries.push(entry);
    }

    let overlaps = prove_overlaps_with_z3(core, &fns_by_name, &consts_by_name)?;
    let (bounds_safe, bounds_warnings) =
        prove_arithmetic_bounds_with_z3(core, &fns_by_name, &consts_by_name)?;

    Ok(ProveReport {
        total: entries.len(),
        proved,
        refuted,
        unknown,
        laws: entries,
        overlaps,
        bounds_safe,
        bounds_warnings,
    })
}

/// Variable and step-state bindings used during SMT-LIB2 encoding.
#[derive(Clone, Default)]
struct SmtEnv {
    /// Variable name -> `(smt_expr, kayo_type)`.
    vars: BTreeMap<String, (String, TypeExpr)>,
    /// Step state variable name (`s1`, `s2`) -> tape constant prefix (`"pre_"`, `"post_"`).
    step_states: BTreeMap<String, String>,
    /// Known tape types for resolving `s.tapes.<name>`.
    tape_tys: BTreeMap<String, TypeExpr>,
}

enum Z3Outcome {
    Unsat,
    Sat(String),
    Unknown(String),
}

fn run_z3(smt: &str) -> Result<Z3Outcome, LangError> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| LangError::Backend {
            backend: "z3-prove",
            detail: format!("failed to spawn `z3`: {e}"),
        })?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt.as_bytes())
            .map_err(|e| LangError::Backend {
                backend: "z3-prove",
                detail: e.to_string(),
            })?;
    }
    let output = child.wait_with_output().map_err(|e| LangError::Backend {
        backend: "z3-prove",
        detail: e.to_string(),
    })?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let first_line = stdout.lines().next().unwrap_or("").trim();
    match first_line {
        "unsat" => Ok(Z3Outcome::Unsat),
        "sat" => {
            let model: String = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
            Ok(Z3Outcome::Sat(model.trim().to_owned()))
        }
        other => Ok(Z3Outcome::Unknown(other.to_owned())),
    }
}

fn init_smt_preamble(core: &CoreProgram) -> String {
    let mut smt = String::new();
    smt.push_str("(set-logic ALL)\n");
    smt.push_str("(set-option :timeout 5000)\n");
    for h in &core.hooks {
        for hf in &h.fns {
            let Ok(params) = hf
                .params
                .iter()
                .map(|p| smt_sort(&p.ty))
                .collect::<Result<Vec<_>, _>>()
            else {
                continue;
            };
            let Ok(ret) = smt_sort(&hf.ret_ty) else {
                continue;
            };
            let _ = writeln!(
                smt,
                "(declare-fun hook_{}_{} ({}) {ret})",
                h.name,
                hf.name,
                params.join(" ")
            );
        }
    }
    smt
}

fn discharge_single_law(
    law: &LawDecl,
    core: &CoreProgram,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<LawProofEntry, LangError> {
    match &law.body {
        LawBody::Expr(e) => discharge_pure_law(law, &[], e, core, fns, consts),
        LawBody::ForallVal { params, body } => {
            discharge_pure_law(law, params, body, core, fns, consts)
        }
        LawBody::Steps {
            s1,
            s2,
            machine,
            body,
            ..
        } => discharge_steps_law(law, s1, s2, machine, body, core, fns, consts),
        LawBody::Runs { .. } => Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Unknown,
            detail: Some("multi-step M::runs law requires inductive Lean proof".to_owned()),
        }),
    }
}

fn discharge_pure_law(
    law: &LawDecl,
    law_params: &[crate::lang::ast::Param],
    prop_expr: &Expr,
    core: &CoreProgram,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<LawProofEntry, LangError> {
    let mut smt = init_smt_preamble(core);
    let mut env = SmtEnv::default();

    for p in law_params {
        let Ok(sort) = smt_sort(&p.ty) else {
            return Ok(LawProofEntry {
                name: law.name.clone(),
                status: LawProofStatus::Unknown,
                detail: Some(format!("unsupported quantifier sort `{:?}` for SMT", p.ty)),
            });
        };
        let sym = format!("v_{}", p.name);
        let _ = writeln!(smt, "(declare-const {sym} {sort})");
        if let Some((lo, hi)) = int_bounds(&p.ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
        }
        env.vars.insert(p.name.clone(), (sym, p.ty.clone()));
    }

    let Ok(prop_smt) = encode_expr(prop_expr, &env, fns, consts, 0) else {
        return Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Unknown,
            detail: Some("law expression outside QF_NIA/LIA SMT fragment".to_owned()),
        });
    };
    let _ = writeln!(smt, "(assert (not {prop_smt}))");
    smt.push_str("(check-sat)\n(get-model)\n");

    match run_z3(&smt)? {
        Z3Outcome::Unsat => Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Proved,
            detail: None,
        }),
        Z3Outcome::Sat(model) => Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Refuted,
            detail: Some(format!("counterexample: {model}")),
        }),
        Z3Outcome::Unknown(other) => Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Unknown,
            detail: Some(format!("z3 returned `{other}`")),
        }),
    }
}

#[expect(clippy::too_many_arguments)]
fn discharge_steps_law(
    law: &LawDecl,
    s1: &str,
    s2: &str,
    machine_name: &str,
    prop_expr: &Expr,
    core: &CoreProgram,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<LawProofEntry, LangError> {
    let Some(machine) = core.machines.iter().find(|m| m.name == machine_name) else {
        return Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Unknown,
            detail: Some(format!("machine `{machine_name}` not found")),
        });
    };

    if machine.rules.is_empty() {
        return Ok(LawProofEntry {
            name: law.name.clone(),
            status: LawProofStatus::Proved,
            detail: Some("vacuously true (machine has 0 rules)".to_owned()),
        });
    }

    let mut proved_rules = 0_usize;
    for rule in &machine.rules {
        let mut smt = init_smt_preamble(core);
        let mut env = SmtEnv::default();
        declare_machine_tapes(&mut smt, &mut env, machine, true);

        if !encode_rule_pre_and_post(&mut smt, &mut env, machine, rule, "r_", true, fns, consts) {
            return Ok(LawProofEntry {
                name: law.name.clone(),
                status: LawProofStatus::Unknown,
                detail: Some(format!(
                    "rule `{}::{}` outside QF_NIA/LIA SMT fragment",
                    machine.name, rule.name
                )),
            });
        }

        env.step_states.insert(s1.to_owned(), "pre_".to_owned());
        env.step_states.insert(s2.to_owned(), "post_".to_owned());

        let Ok(prop_smt) = encode_expr(prop_expr, &env, fns, consts, 0) else {
            return Ok(LawProofEntry {
                name: law.name.clone(),
                status: LawProofStatus::Unknown,
                detail: Some("M::steps law predicate outside QF_NIA/LIA SMT fragment".to_owned()),
            });
        };
        let _ = writeln!(smt, "(assert (not {prop_smt}))");
        smt.push_str("(check-sat)\n(get-model)\n");

        match run_z3(&smt)? {
            Z3Outcome::Unsat => {
                proved_rules += 1;
            }
            Z3Outcome::Sat(model) => {
                return Ok(LawProofEntry {
                    name: law.name.clone(),
                    status: LawProofStatus::Refuted,
                    detail: Some(format!(
                        "rule `{}::{}` violates law; counterexample: {model}",
                        machine.name, rule.name
                    )),
                });
            }
            Z3Outcome::Unknown(other) => {
                return Ok(LawProofEntry {
                    name: law.name.clone(),
                    status: LawProofStatus::Unknown,
                    detail: Some(format!(
                        "z3 returned `{other}` on rule `{}::{}`",
                        machine.name, rule.name
                    )),
                });
            }
        }
    }

    Ok(LawProofEntry {
        name: law.name.clone(),
        status: LawProofStatus::Proved,
        detail: Some(format!("proved inductively across {proved_rules} rule(s)")),
    })
}

fn declare_machine_tapes(
    smt: &mut String,
    env: &mut SmtEnv,
    machine: &CoreMachine,
    with_post: bool,
) {
    for tape in &machine.tapes {
        env.tape_tys.insert(tape.name.clone(), tape.ty.clone());
        let Ok(sort) = smt_sort(&tape.ty) else {
            continue;
        };
        let pre = format!("pre_{}", tape.name);
        let _ = writeln!(smt, "(declare-const {pre} {sort})");
        if let Some((lo, hi)) = int_bounds(&tape.ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {pre}) (<= {pre} {hi})))");
        }
        if with_post {
            let post = format!("post_{}", tape.name);
            let _ = writeln!(smt, "(declare-const {post} {sort})");
            if let Some((lo, hi)) = int_bounds(&tape.ty) {
                let _ = writeln!(smt, "(assert (and (<= {lo} {post}) (<= {post} {hi})))");
            }
        }
    }
}

/// Encode a rule's pattern bindings, `where` clauses, and (optionally) post-state transitions.
/// Returns `false` if any required guard or post-state expression cannot be encoded in SMT.
#[expect(clippy::too_many_arguments)]
fn encode_rule_pre_and_post(
    smt: &mut String,
    env: &mut SmtEnv,
    machine: &CoreMachine,
    rule: &RuleDecl,
    local_prefix: &str,
    emit_post: bool,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> bool {
    let mut local_env = env.clone();

    if let Some((inp_name, inp_ty)) = &rule.input {
        let Ok(sort) = smt_sort(inp_ty) else {
            return false;
        };
        let sym = format!("{local_prefix}in_{inp_name}");
        let _ = writeln!(smt, "(declare-const {sym} {sort})");
        if let Some((lo, hi)) = int_bounds(inp_ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
        }
        local_env.vars.insert(inp_name.clone(), (sym, inp_ty.clone()));
    }
    for (inp_name, inp_ty) in &rule.extra_inputs {
        if let Ok(sort) = smt_sort(inp_ty) {
            let sym = format!("{local_prefix}in_{inp_name}");
            let _ = writeln!(smt, "(declare-const {sym} {sort})");
            if let Some((lo, hi)) = int_bounds(inp_ty) {
                let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
            }
            local_env.vars.insert(inp_name.clone(), (sym, inp_ty.clone()));
        }
    }

    // Bind readonly tapes directly by name so `where` clauses and RHS expressions can reference them.
    for tape in &machine.tapes {
        if tape.readonly && smt_sort(&tape.ty).is_ok() {
            local_env
                .vars
                .insert(tape.name.clone(), (format!("pre_{}", tape.name), tape.ty.clone()));
        }
    }

    // 1. Bind pre-state tape patterns (supporting non-linear pattern variables via equality).
    let mut mutated_tapes = BTreeMap::new();
    for diff in &rule.diffs {
        let Some(tape) = machine.tapes.iter().find(|t| t.name == diff.tape) else {
            return false;
        };
        if smt_sort(&tape.ty).is_err() {
            if matches!(diff.pat, Pat::Wild(_) | Pat::Var(_, _)) {
                continue;
            }
            return false;
        }
        let pre_sym = format!("pre_{}", tape.name);
        if !bind_pat_smt(smt, &mut local_env, &diff.pat, &pre_sym, &tape.ty) {
            return false;
        }
        if let Some(after) = &diff.after {
            mutated_tapes.insert(tape.name.clone(), after);
        }
    }

    // 2. Encode `where` clauses (`requires`, `let`; `emit` does not constrain state).
    let mut let_idx = 0_usize;
    for clause in &rule.where_clauses {
        match clause {
            WhereClause::Requires(expr, _) => {
                let Ok(cond) = encode_expr(expr, &local_env, fns, consts, 0) else {
                    return false;
                };
                let _ = writeln!(smt, "(assert {cond})");
            }
            WhereClause::Let(pat, expr, _) => {
                if !bind_let_expr_smt(
                    smt,
                    &mut local_env,
                    pat,
                    expr,
                    local_prefix,
                    &mut let_idx,
                    fns,
                    consts,
                ) {
                    return false;
                }
            }
            WhereClause::Emit(_, _) => {}
        }
    }

    // 3. Encode post-state transitions + automatic framing of untouched tapes.
    if emit_post {
        for tape in &machine.tapes {
            if smt_sort(&tape.ty).is_err() {
                continue;
            }
            let pre = format!("pre_{}", tape.name);
            let post = format!("post_{}", tape.name);
            if let Some(after_expr) = mutated_tapes.get(&tape.name) {
                let Ok(rhs_smt) = encode_expr(after_expr, &local_env, fns, consts, 0) else {
                    return false;
                };
                let _ = writeln!(smt, "(assert (= {post} {rhs_smt}))");
            } else {
                let _ = writeln!(smt, "(assert (= {post} {pre}))");
            }
        }
    }

    // Propagate local bindings back if caller needs them (e.g. bounds verification).
    *env = local_env;
    true
}

#[expect(clippy::too_many_arguments)]
fn bind_let_expr_smt(
    smt: &mut String,
    env: &mut SmtEnv,
    pat: &Pat,
    expr: &Expr,
    local_prefix: &str,
    let_idx: &mut usize,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> bool {
    match (pat, expr) {
        (_, Expr::Let { pat: inner_pat, value, body, .. }) => {
            // Unwrap sequential `let` bindings (e.g. lowered `compose` step bodies).
            // Non-scalar sub-machine calls are skipped safely; if a law later references them,
            // `encode_expr` cleanly returns `Err` -> `Unknown`.
            let _ = bind_let_expr_smt(
                smt,
                env,
                inner_pat,
                value,
                local_prefix,
                let_idx,
                fns,
                consts,
            );
            bind_let_expr_smt(smt, env, pat, body, local_prefix, let_idx, fns, consts)
        }
        (Pat::Tuple(pa, pb, _), Expr::Tuple(ea, eb, _)) => {
            let _ = bind_let_expr_smt(smt, env, pa, ea, local_prefix, let_idx, fns, consts);
            let _ = bind_let_expr_smt(smt, env, pb, eb, local_prefix, let_idx, fns, consts);
            true
        }
        _ => {
            let Ok(val_smt) = encode_expr(expr, env, fns, consts, 0) else {
                return false;
            };
            let ty = infer_simple_type(expr, env, fns, consts).unwrap_or(TypeExpr::Int);
            let Ok(sort) = smt_sort(&ty) else {
                return false;
            };
            let tmp = format!("{local_prefix}let_{}", *let_idx);
            *let_idx += 1;
            let _ = writeln!(smt, "(declare-const {tmp} {sort})");
            let _ = writeln!(smt, "(assert (= {tmp} {val_smt}))");
            bind_pat_smt(smt, env, pat, &tmp, &ty)
        }
    }
}

fn bind_pat_smt(
    smt: &mut String,
    env: &mut SmtEnv,
    pat: &Pat,
    scrutinee_smt: &str,
    ty: &TypeExpr,
) -> bool {
    match pat {
        Pat::Wild(_) => true,
        Pat::Var(name, _) => {
            if let Some((existing, _)) = env.vars.get(name) {
                let _ = writeln!(smt, "(assert (= {existing} {scrutinee_smt}))");
            } else {
                env.vars
                    .insert(name.clone(), (scrutinee_smt.to_owned(), ty.clone()));
            }
            true
        }
        Pat::Int(n, _) => {
            let lit = fmt_smt_int(*n);
            let _ = writeln!(smt, "(assert (= {scrutinee_smt} {lit}))");
            true
        }
        Pat::BigInt(u, _) => {
            let _ = writeln!(smt, "(assert (= {scrutinee_smt} {}))", u.to_dec_string());
            true
        }
        Pat::Bool(b, _) => {
            let lit = if *b { "true" } else { "false" };
            let _ = writeln!(smt, "(assert (= {scrutinee_smt} {lit}))");
            true
        }
        _ => false,
    }
}

fn prove_overlaps_with_z3(
    core: &CoreProgram,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<Vec<OverlapProofEntry>, LangError> {
    let mut results = Vec::new();
    for m in &core.machines {
        let auto_rules: Vec<&RuleDecl> = m
            .rules
            .iter()
            .filter(|r| r.input.is_none() && !r.has_input_parens)
            .collect();
        for i in 0..auto_rules.len() {
            for j in (i + 1)..auto_rules.len() {
                let a = auto_rules[i];
                let b = auto_rules[j];
                if rules_provably_disjoint(a, b) {
                    continue;
                }
                let entry = check_rule_pair_disjoint_z3(core, m, a, b, fns, consts)?;
                results.push(entry);
            }
        }
    }
    Ok(results)
}

fn check_rule_pair_disjoint_z3(
    core: &CoreProgram,
    machine: &CoreMachine,
    a: &RuleDecl,
    b: &RuleDecl,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<OverlapProofEntry, LangError> {
    let mut smt = init_smt_preamble(core);
    let mut base_env = SmtEnv::default();
    declare_machine_tapes(&mut smt, &mut base_env, machine, false);

    let mut env_a = base_env.clone();
    let mut env_b = base_env;
    let ok_a = encode_rule_pre_and_post(&mut smt, &mut env_a, machine, a, "a_", false, fns, consts);
    let ok_b = encode_rule_pre_and_post(&mut smt, &mut env_b, machine, b, "b_", false, fns, consts);
    if !ok_a || !ok_b {
        return Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Unknown,
            detail: Some("rule patterns/guards outside QF_NIA/LIA SMT fragment".to_owned()),
        });
    }

    smt.push_str("(check-sat)\n(get-model)\n");
    match run_z3(&smt)? {
        Z3Outcome::Unsat => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Disjoint,
            detail: Some("Z3 proved guards mutually unsatisfiable".to_owned()),
        }),
        Z3Outcome::Sat(model) => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Overlapping,
            detail: Some(format!("overlap witness: {model}")),
        }),
        Z3Outcome::Unknown(other) => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Unknown,
            detail: Some(format!("z3 returned `{other}`")),
        }),
    }
}

fn prove_arithmetic_bounds_with_z3(
    core: &CoreProgram,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Result<(usize, Vec<BoundsWarning>), LangError> {
    let mut safe = 0_usize;
    let mut warnings = Vec::new();

    // 1. Check pure functions with fixed-width integer parameters.
    for f in &core.fns {
        if f.is_partial || f.params.is_empty() {
            continue;
        }
        let mut smt = init_smt_preamble(core);
        let mut env = SmtEnv::default();
        let mut all_smt = true;
        for p in &f.params {
            if let Ok(sort) = smt_sort(&p.ty) {
                let sym = format!("p_{}", p.name);
                let _ = writeln!(smt, "(declare-const {sym} {sort})");
                if let Some((lo, hi)) = int_bounds(&p.ty) {
                    let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
                }
                env.vars.insert(p.name.clone(), (sym, p.ty.clone()));
            } else {
                all_smt = false;
                break;
            }
        }
        if !all_smt {
            continue;
        }
        if let Some(req) = &f.requires {
            let Ok(req_smt) = encode_expr(req, &env, fns, consts, 0) else {
                continue;
            };
            let _ = writeln!(smt, "(assert {req_smt})");
        }
        let mut sites = Vec::new();
        collect_checked_arith_sites(&f.body, &env, fns, consts, &mut sites);
        for (op_label, expr_smt, lo, hi) in sites {
            check_single_bound_site(
                &smt,
                &format!("fn {}", f.name),
                &op_label,
                &expr_smt,
                &lo,
                &hi,
                &mut safe,
                &mut warnings,
            )?;
        }
    }

    // 2. Check machine rule RHS expressions under rule pattern + `where` preconditions.
    for m in &core.machines {
        for r in &m.rules {
            let mut smt = init_smt_preamble(core);
            let mut env = SmtEnv::default();
            declare_machine_tapes(&mut smt, &mut env, m, false);
            if !encode_rule_pre_and_post(&mut smt, &mut env, m, r, "b_", false, fns, consts) {
                continue;
            }
            let loc = format!("{}::{}", m.name, r.name);
            for diff in &r.diffs {
                let Some(after) = &diff.after else {
                    continue;
                };
                let mut sites = Vec::new();
                collect_checked_arith_sites(after, &env, fns, consts, &mut sites);
                for (op_label, expr_smt, lo, hi) in sites {
                    check_single_bound_site(
                        &smt,
                        &loc,
                        &op_label,
                        &expr_smt,
                        &lo,
                        &hi,
                        &mut safe,
                        &mut warnings,
                    )?;
                }
            }
        }
    }

    Ok((safe, warnings))
}

#[expect(clippy::too_many_arguments)]
fn check_single_bound_site(
    base_smt: &str,
    location: &str,
    op_label: &str,
    expr_smt: &str,
    lo: &str,
    hi: &str,
    safe: &mut usize,
    warnings: &mut Vec<BoundsWarning>,
) -> Result<(), LangError> {
    let mut query = String::from(base_smt);
    let _ = writeln!(
        query,
        "(assert (or (< {expr_smt} {lo}) (> {expr_smt} {hi})))\n(check-sat)\n(get-model)"
    );
    match run_z3(&query)? {
        Z3Outcome::Unsat => {
            *safe += 1;
        }
        Z3Outcome::Sat(model) => {
            warnings.push(BoundsWarning {
                location: location.to_owned(),
                op: op_label.to_owned(),
                counterexample: model,
            });
        }
        Z3Outcome::Unknown(_) => {}
    }
    Ok(())
}

fn collect_checked_arith_sites(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
    out: &mut Vec<(String, String, String, String)>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs, .. } => {
            collect_checked_arith_sites(lhs, env, fns, consts, out);
            collect_checked_arith_sites(rhs, env, fns, consts, out);
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                && let Some(ty) = infer_fixed_int_type(expr, env, fns, consts)
                && let Some((lo, hi)) = int_bounds(&ty)
                && let Ok(expr_smt) = encode_expr(expr, env, fns, consts, 0)
            {
                out.push((format!("{ty:?}::{op:?}"), expr_smt, lo, hi));
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            collect_checked_arith_sites(cond, env, fns, consts, out);
            collect_checked_arith_sites(then_br, env, fns, consts, out);
            collect_checked_arith_sites(else_br, env, fns, consts, out);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_checked_arith_sites(inner, env, fns, consts, out);
        }
        _ => {}
    }
}

fn infer_fixed_int_type(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Option<TypeExpr> {
    let ty = infer_simple_type(expr, env, fns, consts)?;
    if int_bounds(&ty).is_some() {
        Some(ty)
    } else {
        None
    }
}

fn infer_simple_type(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Bool(_, _) => Some(TypeExpr::Bool),
        Expr::BigInt(_, _) => Some(TypeExpr::U256),
        Expr::Var(name, _) => env
            .vars
            .get(name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| consts.get(name.as_str()).map(|(_, ty)| (*ty).clone())),
        Expr::Binary { op, lhs, rhs, .. } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => Some(TypeExpr::Bool),
            _ => infer_fixed_int_type(lhs, env, fns, consts)
                .or_else(|| infer_fixed_int_type(rhs, env, fns, consts))
                .or(Some(TypeExpr::Int)),
        },
        Expr::Call { callee, .. } => fns.get(callee.as_str()).map(|f| f.ret_ty.clone()),
        Expr::If { then_br, .. } => infer_simple_type(then_br, env, fns, consts),
        _ => None,
    }
}

fn smt_sort(ty: &TypeExpr) -> Result<&'static str, ()> {
    match ty {
        TypeExpr::Bool => Ok("Bool"),
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => Ok("Int"),
        _ => Err(()),
    }
}

fn int_bounds(ty: &TypeExpr) -> Option<(String, String)> {
    match ty {
        TypeExpr::U8 => Some(("0".to_owned(), "255".to_owned())),
        TypeExpr::U16 => Some(("0".to_owned(), "65535".to_owned())),
        TypeExpr::U32 => Some(("0".to_owned(), "4294967295".to_owned())),
        TypeExpr::U64 => Some(("0".to_owned(), "18446744073709551615".to_owned())),
        TypeExpr::I64 => Some((
            "(- 9223372036854775808)".to_owned(),
            "9223372036854775807".to_owned(),
        )),
        TypeExpr::U256 => Some(("0".to_owned(), U256_MAX_DEC.to_owned())),
        _ => None,
    }
}

fn fmt_smt_int(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

#[expect(clippy::too_many_lines)]
fn encode_expr(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
    depth: usize,
) -> Result<String, ()> {
    if depth > 12 {
        return Err(());
    }
    match expr {
        Expr::Int(n, _) => Ok(fmt_smt_int(*n)),
        Expr::BigInt(u, _) => Ok(u.to_dec_string()),
        Expr::Bool(b, _) => Ok(if *b { "true" } else { "false" }.to_owned()),
        Expr::Var(name, _) => {
            if let Some((sym, _)) = env.vars.get(name) {
                Ok(sym.clone())
            } else if let Some((c_expr, _)) = consts.get(name.as_str()) {
                encode_expr(c_expr, env, fns, consts, depth + 1)
            } else {
                Err(())
            }
        }
        Expr::Field { base, field, .. } => {
            // Match `s.tapes.<tape>` for M::steps predicates!
            if let Expr::Field {
                base: inner,
                field: mid,
                ..
            } = base.as_ref()
                && mid == "tapes"
                && let Expr::Var(step_var, _) = inner.as_ref()
                && let Some(prefix) = env.step_states.get(step_var)
                && let Some(ty) = env.tape_tys.get(field)
                && smt_sort(ty).is_ok()
            {
                return Ok(format!("{prefix}{field}"));
            }
            Err(())
        }
        Expr::Unary { op, expr, .. } => {
            let e = encode_expr(expr, env, fns, consts, depth + 1)?;
            match op {
                UnOp::Not => Ok(format!("(not {e})")),
                UnOp::Neg => Ok(format!("(- {e})")),
            }
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = encode_expr(lhs, env, fns, consts, depth + 1)?;
            let r = encode_expr(rhs, env, fns, consts, depth + 1)?;
            match op {
                BinOp::Add => Ok(format!("(+ {l} {r})")),
                BinOp::Sub => Ok(format!("(- {l} {r})")),
                BinOp::Mul => Ok(format!("(* {l} {r})")),
                BinOp::Div => Ok(format!("(ite (= {r} 0) 0 (div {l} {r}))")),
                BinOp::Rem => Ok(format!("(ite (= {r} 0) {l} (mod {l} {r}))")),
                BinOp::Eq => Ok(format!("(= {l} {r})")),
                BinOp::Ne => Ok(format!("(not (= {l} {r}))")),
                BinOp::Lt => Ok(format!("(< {l} {r})")),
                BinOp::Le => Ok(format!("(<= {l} {r})")),
                BinOp::Gt => Ok(format!("(> {l} {r})")),
                BinOp::Ge => Ok(format!("(>= {l} {r})")),
                BinOp::And => Ok(format!("(and {l} {r})")),
                BinOp::Or => Ok(format!("(or {l} {r})")),
                BinOp::Implies => Ok(format!("(=> {l} {r})")),
                _ => Err(()),
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = encode_expr(cond, env, fns, consts, depth + 1)?;
            let t = encode_expr(then_br, env, fns, consts, depth + 1)?;
            let e = encode_expr(else_br, env, fns, consts, depth + 1)?;
            Ok(format!("(ite {c} {t} {e})"))
        }
        Expr::Let {
            pat: Pat::Var(name, _),
            ty: ann_ty,
            value,
            body,
            ..
        } => {
            let v_smt = encode_expr(value, env, fns, consts, depth + 1)?;
            let ty = ann_ty
                .as_deref()
                .cloned()
                .or_else(|| infer_simple_type(value, env, fns, consts))
                .unwrap_or(TypeExpr::Int);
            let sym = format!("lv_{name}_{depth}");
            let mut sub_env = env.clone();
            sub_env.vars.insert(name.clone(), (sym.clone(), ty));
            let b_smt = encode_expr(body, &sub_env, fns, consts, depth + 1)?;
            Ok(format!("(let (({sym} {v_smt})) {b_smt})"))
        }
        Expr::Call { callee, args, .. } => {
            let f = fns.get(callee.as_str()).ok_or(())?;
            if f.params.len() != args.len() {
                return Err(());
            }
            let mut bindings = Vec::new();
            let mut sub_env = env.clone();
            for (p, a) in f.params.iter().zip(args) {
                let ea = encode_expr(a, env, fns, consts, depth + 1)?;
                let sym = format!("fn_{}_{}_{depth}", callee, p.name);
                bindings.push(format!("({sym} {ea})"));
                sub_env.vars.insert(p.name.clone(), (sym, p.ty.clone()));
            }
            let body_smt = encode_expr(&f.body, &sub_env, fns, consts, depth + 1)?;
            if bindings.is_empty() {
                Ok(body_smt)
            } else {
                Ok(format!("(let ({}) {body_smt})", bindings.join(" ")))
            }
        }
        Expr::QualCall { ns, op, args, .. } => {
            let arg_slice: &[Expr] = args.as_deref().unwrap_or(&[]);
            let mod_base: Option<&str> = match ns.as_str() {
                "U8" => Some("256"),
                "U16" => Some("65536"),
                "U32" => Some("4294967296"),
                "U64" => Some("18446744073709551616"),
                "U256" => Some(U256_MOD_DEC),
                _ => None,
            };
            if let Some(m) = mod_base
                && arg_slice.len() == 2
            {
                let a = encode_expr(&arg_slice[0], env, fns, consts, depth + 1)?;
                let b = encode_expr(&arg_slice[1], env, fns, consts, depth + 1)?;
                match op.as_str() {
                    "wrapping_add" => return Ok(format!("(mod (+ {a} {b}) {m})")),
                    "wrapping_sub" => return Ok(format!("(mod (- {a} {b}) {m})")),
                    "wrapping_mul" => return Ok(format!("(mod (* {a} {b}) {m})")),
                    _ => {}
                }
            }
            let enc_args: Result<Vec<_>, _> = arg_slice
                .iter()
                .map(|a| encode_expr(a, env, fns, consts, depth + 1))
                .collect();
            let enc_args = enc_args?;
            if enc_args.is_empty() {
                Ok(format!("hook_{ns}_{op}"))
            } else {
                Ok(format!("(hook_{ns}_{op} {})", enc_args.join(" ")))
            }
        }
        _ => Err(()),
    }
}

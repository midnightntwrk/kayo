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
use crate::lang::core_ir::{CoreMachine, CoreProgram, IntWidth};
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

/// Registry of uninterpreted pure function declarations & opaque string-literal handles
/// collected during rule-disjointness encoding (`check_rule_pair_disjoint_z3` only).
///
/// Soundness invariant:
/// - `Z3Outcome::Unsat` is mathematically sound whether `used_uf` is `true` or `false`
///   (if no interpretation of pure functions satisfies `guard_A ∧ guard_B`, the real functions
///   cannot either).
/// - `Z3Outcome::Sat` when `used_uf == true` MUST be reported as `OverlapZ3Status::Unknown`,
///   NEVER as `OverlapZ3Status::Overlapping` (prevents spurious counterexamples).
#[derive(Default)]
struct UfState {
    decls: BTreeMap<String, (Vec<&'static str>, &'static str)>,
    str_lits: BTreeMap<String, String>,
    used_uf: bool,
}

impl UfState {
    fn register_fn(
        &mut self,
        sym: String,
        param_sorts: Vec<&'static str>,
        ret_sort: &'static str,
    ) {
        self.used_uf = true;
        self.decls.entry(sym).or_insert((param_sorts, ret_sort));
    }

    fn intern_str_lit(&mut self, s: &str) -> String {
        self.used_uf = true;
        if let Some(existing) = self.str_lits.get(s) {
            return existing.clone();
        }
        let id = self.str_lits.len();
        let sym = format!("uf_str_lit_{id}");
        self.str_lits.insert(s.to_owned(), sym.clone());
        sym
    }

    fn emit_decls(&self) -> String {
        let mut out = String::new();
        for (sym, (params, ret)) in &self.decls {
            let _ = writeln!(out, "(declare-fun {sym} ({}) {ret})", params.join(" "));
        }
        for sym in self.str_lits.values() {
            let _ = writeln!(out, "(declare-const {sym} Int)");
        }
        if self.str_lits.len() >= 2 {
            let all: Vec<&str> = self.str_lits.values().map(String::as_str).collect();
            let _ = writeln!(out, "(assert (distinct {}))", all.join(" "));
        }
        out
    }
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
    hooks: BTreeMap<String, crate::lang::ast::HookFnSig>,
    /// Optional pure-function UF registry (enabled strictly in `check_rule_pair_disjoint_z3`).
    uf: Option<std::rc::Rc<std::cell::RefCell<UfState>>>,
}

impl SmtEnv {
    fn new(core: &CoreProgram) -> Self {
        let mut env = Self::default();
        for hook in &core.hooks {
            for f in &hook.fns {
                env.hooks
                    .insert(format!("hook_{}_{}", hook.name, f.name), f.clone());
            }
        }
        env
    }

    fn new_with_uf(core: &CoreProgram) -> Self {
        let mut env = Self::new(core);
        env.uf = Some(std::rc::Rc::new(std::cell::RefCell::new(UfState::default())));
        env
    }

    fn allow_uf(&self) -> bool {
        self.uf.is_some()
    }

    fn bound(&self, name: &str) -> bool {
        self.vars.contains_key(name) || self.step_states.contains_key(name)
    }

    fn rebinds(&self, pat: &Pat) -> bool {
        let mut rebound = false;
        super::compose::collect_pat_binders(
            pat,
            None,
            &super::usefulness::PatternDecls::default(),
            &mut |name, _, _, _| {
                rebound |= name.is_some_and(|n| self.bound(n));
            },
        );
        rebound
    }

    fn globals(&self) -> Self {
        Self {
            hooks: self.hooks.clone(),
            uf: self.uf.clone(),
            ..Self::default()
        }
    }
}

fn smt_sort_with_uf(ty: &TypeExpr, allow_uf: bool) -> Result<&'static str, ()> {
    if let Ok(s) = smt_sort(ty) {
        Ok(s)
    } else if allow_uf {
        Ok("Int")
    } else {
        Err(())
    }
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
    let mut env = SmtEnv::new(core);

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
        if let Some((lo, hi)) = runtime_bounds(&p.ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
        }
        env.vars.insert(p.name.clone(), (sym, p.ty.clone()));
    }

    let Ok(prop_smt) = encode_expr(prop_expr, &env, fns, consts, 0).and_then(Term::proposition)
    else {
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
        let mut env = SmtEnv::new(core);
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

        // Rule locals shadow constants in the transition, but are out of scope in the law.
        env.vars.clear();
        env.step_states.insert(s1.to_owned(), "pre_".to_owned());
        env.step_states.insert(s2.to_owned(), "post_".to_owned());

        let Ok(prop_smt) = encode_expr(prop_expr, &env, fns, consts, 0).and_then(Term::proposition)
        else {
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
    let allow_uf = env.allow_uf();
    for tape in &machine.tapes {
        env.tape_tys.insert(tape.name.clone(), tape.ty.clone());
        let Ok(sort) = smt_sort_with_uf(&tape.ty, allow_uf) else {
            continue;
        };
        let pre = format!("pre_{}", tape.name);
        let _ = writeln!(smt, "(declare-const {pre} {sort})");
        if let Some((lo, hi)) = runtime_bounds(&tape.ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {pre}) (<= {pre} {hi})))");
        }
        if with_post {
            let post = format!("post_{}", tape.name);
            let _ = writeln!(smt, "(declare-const {post} {sort})");
            if let Some((lo, hi)) = runtime_bounds(&tape.ty) {
                let _ = writeln!(smt, "(assert (and (<= {lo} {post}) (<= {post} {hi})))");
            }
        }
    }
}

fn declare_rule_inputs(
    smt: &mut String,
    local_env: &mut SmtEnv,
    machine: &CoreMachine,
    rule: &RuleDecl,
    local_prefix: &str,
) -> bool {
    for (name, ty) in rule.input.iter().chain(&rule.extra_inputs) {
        let Ok(sort) = smt_sort(ty) else { return false };
        let sym = format!("{local_prefix}in_{name}");
        let _ = writeln!(smt, "(declare-const {sym} {sort})");
        if let Some((lo, hi)) = runtime_bounds(ty) {
            let _ = writeln!(smt, "(assert (and (<= {lo} {sym}) (<= {sym} {hi})))");
        }
        if local_env
            .vars
            .insert(name.clone(), (sym, ty.clone()))
            .is_some()
        {
            return false;
        }
    }
    if let Some(st) = &rule.state_trans {
        let pat = super::compose::state_pat_to_pat(&machine.name, &st.from, st.span);
        let mut decls = super::usefulness::PatternDecls::default();
        decls.variants.insert(&machine.name, &machine.states);
        let mut valid = true;
        super::compose::collect_pat_binders(&pat, None, &decls, &mut |name, _, ty, _| {
            if let Some(name) = name {
                if !matches!(ty, Some(TypeExpr::Int)) {
                    valid = false;
                    return;
                }
                let sym = format!("{local_prefix}state_{name}");
                let _ = writeln!(smt, "(declare-const {sym} Int)");
                valid &= local_env
                    .vars
                    .insert(name.to_owned(), (sym, TypeExpr::Int))
                    .is_none();
            }
        });
        if !valid {
            return false;
        }
    }

    true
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
    for tape in &machine.tapes {
        local_env.vars.insert(
            tape.name.clone(),
            (format!("pre_{}", tape.name), tape.ty.clone()),
        );
    }

    if !declare_rule_inputs(smt, &mut local_env, machine, rule, local_prefix) {
        return false;
    }

    // 1. Bind pre-state tape patterns (supporting non-linear pattern variables via equality).
    let mut mutated_tapes = BTreeMap::new();
    for diff in &rule.diffs {
        let Some(tape) = machine.tapes.iter().find(|t| t.name == diff.tape) else {
            return false;
        };
        let pre_sym = format!("pre_{}", tape.name);
        if smt_sort(&tape.ty).is_err() {
            if local_env.allow_uf() && matches!(diff.pat, Pat::Var(..) | Pat::Wild(_)) {
                if !bind_pat_smt(smt, &mut local_env, &diff.pat, &pre_sym, &tape.ty) {
                    return false;
                }
                if let Some(after) = &diff.after {
                    mutated_tapes.insert(tape.name.clone(), after);
                }
                continue;
            }
            if can_omit_binding(&diff.pat, &local_env, consts) {
                continue;
            }
            return false;
        }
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
                let Ok(cond) =
                    encode_expr(expr, &local_env, fns, consts, 0).and_then(Term::proposition)
                else {
                    return false;
                };
                let _ = writeln!(smt, "(assert {cond})");
            }
            WhereClause::Let(pat, expr, _) => {
                if !bind_let_expr_smt(
                    smt,
                    &local_env.clone(),
                    &mut local_env,
                    pat,
                    expr,
                    None,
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
                let Ok(rhs_smt) = encode_expr(after_expr, &local_env, fns, consts, 0)
                    .and_then(|t| t.coerce(&tape.ty))
                else {
                    return false;
                };
                let _ = writeln!(
                    smt,
                    "(assert {})\n(assert (= {post} {}))",
                    rhs_smt.defined, rhs_smt.value
                );
            } else {
                let _ = writeln!(smt, "(assert (= {post} {pre}))");
            }
        }
    }

    // Propagate local bindings back if caller needs them (e.g. bounds verification).
    *env = local_env;
    true
}

fn can_omit_binding(pat: &Pat, env: &SmtEnv, consts: &BTreeMap<&str, (&Expr, &TypeExpr)>) -> bool {
    match pat {
        Pat::Wild(_) => true,
        // Opaque tapes still shadow constants. A pattern that rebinds one cannot
        // expose a scalar value: encode_expr refuses any use of the opaque type.
        Pat::Var(n, _) => env.vars.get(n).map_or_else(
            || !consts.contains_key(n.as_str()),
            |(_, ty)| smt_sort(ty).is_err(),
        ),
        Pat::Tuple(a, b, _) => can_omit_binding(a, env, consts) && can_omit_binding(b, env, consts),
        _ => false,
    }
}

#[expect(clippy::too_many_arguments)]
fn bind_let_expr_smt(
    smt: &mut String,
    scope: &SmtEnv,
    dest: &mut SmtEnv,
    pat: &Pat,
    expr: &Expr,
    annotation: Option<&TypeExpr>,
    local_prefix: &str,
    let_idx: &mut usize,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
) -> bool {
    if dest.rebinds(pat) {
        return false;
    }
    if annotation.is_none() {
        match (pat, expr) {
            (
                Pat::Tuple(..),
                Expr::Let {
                    pat: inner,
                    ty,
                    value,
                    body,
                    ..
                },
            ) => {
                let mut nested = scope.clone();
                return bind_let_expr_smt(
                    smt,
                    scope,
                    &mut nested,
                    inner,
                    value,
                    ty.as_deref(),
                    local_prefix,
                    let_idx,
                    fns,
                    consts,
                ) && bind_let_expr_smt(
                    smt,
                    &nested,
                    dest,
                    pat,
                    body,
                    None,
                    local_prefix,
                    let_idx,
                    fns,
                    consts,
                );
            }
            (Pat::Tuple(pa, pb, _), Expr::Tuple(ea, eb, _)) => {
                return bind_let_expr_smt(
                    smt,
                    scope,
                    dest,
                    pa,
                    ea,
                    None,
                    local_prefix,
                    let_idx,
                    fns,
                    consts,
                ) && bind_let_expr_smt(
                    smt,
                    scope,
                    dest,
                    pb,
                    eb,
                    None,
                    local_prefix,
                    let_idx,
                    fns,
                    consts,
                );
            }
            (Pat::Wild(_), _) => return true,
            (Pat::Tuple(..), Expr::Call { .. }) | (Pat::Var(..), Expr::StructLit { .. }) => {
                return can_omit_binding(pat, dest, consts);
            }
            _ => {}
        }
    }
    let Ok(val_smt) = encode_expr(expr, scope, fns, consts, 0).and_then(|v| match annotation {
        Some(ty) => v.coerce(ty),
        None => Ok(v),
    }) else {
        return false;
    };
    let ty = val_smt.ty;
    let Ok(sort) = smt_sort_with_uf(&ty, scope.allow_uf()) else {
        return false;
    };
    let tmp = format!("{local_prefix}let_{}", *let_idx);
    *let_idx += 1;
    let _ = writeln!(smt, "(declare-const {tmp} {sort})");
    let _ = writeln!(
        smt,
        "(assert {})\n(assert (= {tmp} {}))",
        val_smt.defined, val_smt.value
    );
    if let Pat::Var(name, _) = pat {
        dest.vars.insert(name.clone(), (tmp, ty));
        return true;
    }
    bind_pat_smt(smt, dest, pat, &tmp, &ty)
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
            if let Some((existing, previous)) = env.vars.get(name) {
                if smt_sort_with_uf(previous, env.allow_uf()).is_err() {
                    return false;
                }
                if smt_sort(previous).is_err()
                    && let Some(uf) = &env.uf
                {
                    uf.borrow_mut().used_uf = true;
                }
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
    let preamble = init_smt_preamble(core);
    let mut body_smt = String::new();
    let mut base_env = SmtEnv::new_with_uf(core);
    declare_machine_tapes(&mut body_smt, &mut base_env, machine, false);

    let mut env_a = base_env.clone();
    let mut env_b = base_env.clone();
    let ok_a = encode_rule_pre_and_post(&mut body_smt, &mut env_a, machine, a, "a_", false, fns, consts);
    let ok_b = encode_rule_pre_and_post(&mut body_smt, &mut env_b, machine, b, "b_", false, fns, consts);
    if !ok_a || !ok_b {
        return Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Unknown,
            detail: Some("rule patterns/guards outside SMT fragment".to_owned()),
        });
    }

    let (uf_decls, used_uf) = base_env.uf.as_ref().map_or((String::new(), false), |u| {
        let st = u.borrow();
        (st.emit_decls(), st.used_uf)
    });
    let mut smt = String::with_capacity(preamble.len() + uf_decls.len() + body_smt.len() + 32);
    smt.push_str(&preamble);
    smt.push_str(&uf_decls);
    smt.push_str(&body_smt);
    smt.push_str("(check-sat)\n(get-model)\n");
    match run_z3(&smt)? {
        Z3Outcome::Unsat => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Disjoint,
            detail: Some(if used_uf {
                "Z3 proved guards mutually unsatisfiable (pure-function UF)".to_owned()
            } else {
                "Z3 proved guards mutually unsatisfiable".to_owned()
            }),
        }),
        Z3Outcome::Sat(model) if !used_uf => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Overlapping,
            detail: Some(format!("overlap witness: {model}")),
        }),
        Z3Outcome::Sat(_) => Ok(OverlapProofEntry {
            machine: machine.name.clone(),
            rule_a: a.name.clone(),
            rule_b: b.name.clone(),
            status: OverlapZ3Status::Unknown,
            detail: Some(
                "pure-function UF found non-exact model; exact overlap unconfirmed".to_owned(),
            ),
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
        let mut env = SmtEnv::new(core);
        let mut all_smt = true;
        for p in &f.params {
            if let Ok(sort) = smt_sort(&p.ty) {
                let sym = format!("p_{}", p.name);
                let _ = writeln!(smt, "(declare-const {sym} {sort})");
                if let Some((lo, hi)) = runtime_bounds(&p.ty) {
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
            let Ok(req_smt) = encode_expr(req, &env, fns, consts, 0).and_then(Term::proposition)
            else {
                continue;
            };
            let _ = writeln!(smt, "(assert {req_smt})");
        }
        let mut sites = Vec::new();
        collect_checked_arith_sites(&f.body, &env, fns, consts, &[], &mut sites);
        for (op_label, bad_cond) in sites {
            check_single_bound_site(
                &smt,
                &format!("fn {}", f.name),
                &op_label,
                &bad_cond,
                &mut safe,
                &mut warnings,
            )?;
        }
    }

    // 2. Check machine rule RHS expressions under rule pattern + `where` preconditions.
    for m in &core.machines {
        for r in &m.rules {
            let mut smt = init_smt_preamble(core);
            let mut env = SmtEnv::new(core);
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
                collect_checked_arith_sites(after, &env, fns, consts, &[], &mut sites);
                for (op_label, bad_cond) in sites {
                    check_single_bound_site(
                        &smt,
                        &loc,
                        &op_label,
                        &bad_cond,
                        &mut safe,
                        &mut warnings,
                    )?;
                }
            }
        }
    }

    Ok((safe, warnings))
}

fn check_single_bound_site(
    base_smt: &str,
    location: &str,
    op_label: &str,
    bad_cond: &str,
    safe: &mut usize,
    warnings: &mut Vec<BoundsWarning>,
) -> Result<(), LangError> {
    let mut query = String::from(base_smt);
    let _ = writeln!(query, "(assert {bad_cond})\n(check-sat)\n(get-model)");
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

fn with_path(path: &[String], cond: String) -> String {
    if path.is_empty() {
        cond
    } else {
        format!("(and {} {cond})", path.join(" "))
    }
}

fn collect_checked_arith_sites(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
    path: &[String],
    out: &mut Vec<(String, String)>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs, .. } => {
            collect_checked_arith_sites(lhs, env, fns, consts, path, out);
            collect_checked_arith_sites(rhs, env, fns, consts, path, out);
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                && let Ok(term) = encode_expr(expr, env, fns, consts, 0)
                && let Some((lo, hi)) = int_bounds(&term.ty)
            {
                let bad = format!("(or (< {} {lo}) (> {} {hi}))", term.value, term.value);
                out.push((format!("{:?}::{op:?}", term.ty), with_path(path, bad)));
            } else if matches!(op, BinOp::Div | BinOp::Rem)
                && let Ok(rhs_term) = encode_expr(rhs, env, fns, consts, 0)
                && let Ok(term) = encode_expr(expr, env, fns, consts, 0)
                && let Some((lo, hi)) = runtime_bounds(&term.ty)
            {
                let r = &rhs_term.value;
                let v = &term.value;
                let bad = format!("(or (= {r} 0) (and (not (= {r} 0)) (or (< {v} {lo}) (> {v} {hi}))))");
                out.push((format!("{:?}::{op:?}", term.ty), with_path(path, bad)));
            }
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } => {
            for a in args {
                collect_checked_arith_sites(a, env, fns, consts, path, out);
            }
            if matches!(op.as_str(), "trunc_div" | "trunc_rem")
                && let [_, rhs] = args.as_slice()
                && let Ok(rhs_term) = encode_expr(rhs, env, fns, consts, 0)
                && let Ok(term) = encode_expr(expr, env, fns, consts, 0)
                && let Some((lo, hi)) = runtime_bounds(&term.ty)
            {
                let r = &rhs_term.value;
                let v = &term.value;
                let bad = format!("(or (= {r} 0) (and (not (= {r} 0)) (or (< {v} {lo}) (> {v} {hi}))))");
                out.push((format!("{ns}::{op}"), with_path(path, bad)));
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            collect_checked_arith_sites(cond, env, fns, consts, path, out);
            if let Ok(cond_term) = encode_expr(cond, env, fns, consts, 0)
                && cond_term.ty == TypeExpr::Bool
            {
                let mut then_path = path.to_vec();
                then_path.push(cond_term.value.clone());
                collect_checked_arith_sites(then_br, env, fns, consts, &then_path, out);
                let mut else_path = path.to_vec();
                else_path.push(format!("(not {})", cond_term.value));
                collect_checked_arith_sites(else_br, env, fns, consts, &else_path, out);
            } else {
                collect_checked_arith_sites(then_br, env, fns, consts, path, out);
                collect_checked_arith_sites(else_br, env, fns, consts, path, out);
            }
        }
        Expr::Unary { expr: inner, .. } => {
            collect_checked_arith_sites(inner, env, fns, consts, path, out);
        }
        _ => {}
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

/// Truncating division (`trunc_div`) for signed integers, defined when `rhs != 0`.
/// SMT-LIB `div` is Euclidean, so negative operands are folded onto non-negative ones.
fn smt_tdiv(lhs: &str, rhs: &str, depth: usize) -> String {
    let (n, d) = (format!("tdl_{depth}"), format!("tdr_{depth}"));
    format!(
        "(let (({n} {lhs}) ({d} {rhs})) (ite (>= {n} 0) \
         (ite (> {d} 0) (div {n} {d}) (- (div {n} (- {d})))) \
         (ite (> {d} 0) (- (div (- {n}) {d})) (div (- {n}) (- {d})))))"
    )
}

/// Truncating remainder (`trunc_rem`) for signed integers, defined when `rhs != 0`.
fn smt_trem(lhs: &str, rhs: &str, depth: usize) -> String {
    let (n, d) = (format!("trl_{depth}"), format!("trr_{depth}"));
    let quot = smt_tdiv(&n, &d, depth);
    format!("(let (({n} {lhs}) ({d} {rhs})) (- {n} (* {d} {quot})))")
}

fn runtime_bounds(ty: &TypeExpr) -> Option<(String, String)> {
    if *ty == TypeExpr::Int {
        Some((fmt_smt_int(i128::MIN), fmt_smt_int(i128::MAX)))
    } else {
        int_bounds(ty)
    }
}

fn mask_smt(width: IntWidth, value: &str) -> String {
    match width {
        IntWidth::Int => value.to_owned(),
        IntWidth::I64 => format!(
            "(- (mod (+ {value} 9223372036854775808) 18446744073709551616) 9223372036854775808)"
        ),
        IntWidth::U256 => format!("(mod {value} {U256_MOD_DEC})"),
        w => format!(
            "(mod {value} {})",
            1_u128 << w.bit_width().unwrap_or_default()
        ),
    }
}

struct Term {
    value: String,
    ty: TypeExpr,
    defined: String,
}

impl Term {
    fn atom(value: String, ty: TypeExpr) -> Self {
        Self {
            value,
            ty,
            defined: "true".to_owned(),
        }
    }

    fn proposition(self) -> Result<String, ()> {
        if self.ty != TypeExpr::Bool {
            return Err(());
        }
        Ok(format!("(and {} {})", self.defined, self.value))
    }

    fn width(&self) -> Result<IntWidth, ()> {
        if smt_sort(&self.ty)? != "Int" {
            return Err(());
        }
        Ok(IntWidth::from_type(&self.ty))
    }

    fn coerce(mut self, ty: &TypeExpr) -> Result<Self, ()> {
        if self.ty != *ty {
            if self.width()? == IntWidth::U256 && *ty == TypeExpr::Int {
                return Err(());
            }
            self.ty = ty.clone();
            self.value = mask_smt(self.width()?, &self.value);
        }
        Ok(self)
    }

    fn checked(mut self) -> Result<Self, ()> {
        let (lo, hi) = runtime_bounds(&self.ty).ok_or(())?;
        self.defined = format!("(and {} (<= {lo} {} {hi}))", self.defined, self.value);
        Ok(self)
    }

    fn binary(self, op: BinOp, rhs: Self, depth: usize, allow_uf: bool) -> Result<Self, ()> {
        let (l, r) = (&self.value, &rhs.value);
        let defined = match op {
            BinOp::And | BinOp::Implies => {
                format!("(and {} (=> {l} {}))", self.defined, rhs.defined)
            }
            BinOp::Or => format!("(and {} (=> (not {l}) {}))", self.defined, rhs.defined),
            _ => format!("(and {} {})", self.defined, rhs.defined),
        };
        if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ) {
            let (lw, rw) = (self.width()?, rhs.width()?);
            if (lw == IntWidth::U256) != (rw == IntWidth::U256) {
                return Err(());
            }
            let ty = if lw == IntWidth::Int { rhs.ty } else { self.ty };
            let (value, defined) = match op {
                BinOp::Add => (format!("(+ {l} {r})"), defined),
                BinOp::Sub => (format!("(- {l} {r})"), defined),
                BinOp::Mul => (format!("(* {l} {r})"), defined),
                BinOp::Div => (
                    format!("(div {l} {r})"),
                    format!("(and {defined} (not (= {r} 0)))"),
                ),
                BinOp::Rem => (
                    format!("(mod {l} {r})"),
                    format!("(and {defined} (not (= {r} 0)))"),
                ),
                _ => return Err(()),
            };
            let _ = depth;
            return Self { value, ty, defined }.checked();
        }
        let opaque_eq = allow_uf
            && matches!(op, BinOp::Eq | BinOp::Ne)
            && self.ty == rhs.ty
            && smt_sort(&self.ty).is_err();
        if !opaque_eq
            && (smt_sort(&self.ty)? != smt_sort(&rhs.ty)?
                || (self.ty != rhs.ty && (self.ty == TypeExpr::U256 || rhs.ty == TypeExpr::U256)))
        {
            return Err(());
        }
        let value = match op {
            BinOp::Eq => format!("(= {l} {r})"),
            BinOp::Ne => format!("(not (= {l} {r}))"),
            BinOp::Lt => format!("(< {l} {r})"),
            BinOp::Le => format!("(<= {l} {r})"),
            BinOp::Gt => format!("(> {l} {r})"),
            BinOp::Ge => format!("(>= {l} {r})"),
            BinOp::And => format!("(and {l} {r})"),
            BinOp::Or => format!("(or {l} {r})"),
            BinOp::Implies => format!("(=> {l} {r})"),
            _ => return Err(()),
        };
        Ok(Self {
            value,
            ty: TypeExpr::Bool,
            defined,
        })
    }

    fn bind(mut self, bindings: &[String], requirements: &[String]) -> Self {
        if !bindings.is_empty() {
            let vars = bindings.join(" ");
            self.value = format!("(let ({vars}) {})", self.value);
            self.defined = format!("(let ({vars}) {})", self.defined);
        }
        if !requirements.is_empty() {
            self.defined = format!("(and {} {})", requirements.join(" "), self.defined);
        }
        self
    }
}

#[expect(clippy::too_many_lines)]
fn encode_expr(
    expr: &Expr,
    env: &SmtEnv,
    fns: &BTreeMap<&str, &FnDecl>,
    consts: &BTreeMap<&str, (&Expr, &TypeExpr)>,
    depth: usize,
) -> Result<Term, ()> {
    if depth > 12 {
        return Err(());
    }
    let encode = |e| encode_expr(e, env, fns, consts, depth + 1);
    match expr {
        Expr::Int(n, _) => Ok(Term::atom(fmt_smt_int(*n), TypeExpr::Int)),
        Expr::BigInt(u, _) => Ok(Term::atom(u.to_dec_string(), TypeExpr::U256)),
        Expr::Bool(b, _) => Ok(Term::atom(b.to_string(), TypeExpr::Bool)),
        Expr::Str(s, _) => {
            let uf = env.uf.as_ref().ok_or(())?;
            let sym = uf.borrow_mut().intern_str_lit(s);
            Ok(Term::atom(sym, TypeExpr::Str))
        }
        Expr::Var(name, _) => {
            if let Some((sym, ty)) = env.vars.get(name) {
                smt_sort_with_uf(ty, env.allow_uf())?;
                Ok(Term::atom(sym.clone(), ty.clone()))
            } else {
                let (value, ty) = consts.get(name.as_str()).ok_or(())?;
                encode_expr(value, &env.globals(), fns, consts, depth + 1)?.coerce(ty)
            }
        }
        Expr::Field { base, field, .. } => {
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
                return Ok(Term::atom(format!("{prefix}{field}"), ty.clone()));
            }
            Err(())
        }
        Expr::Unary { op, expr, .. } => {
            let mut term = encode(expr)?;
            match op {
                UnOp::Not if term.ty == TypeExpr::Bool => {
                    term.value = format!("(not {})", term.value);
                    Ok(term)
                }
                UnOp::Neg if term.width()? != IntWidth::U256 => {
                    term.value = format!("(- {})", term.value);
                    term.checked()
                }
                _ => Err(()),
            }
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            encode(lhs)?.binary(*op, encode(rhs)?, depth, env.allow_uf())
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = encode(cond)?;
            let t = encode(then_br)?;
            let e = encode(else_br)?;
            if c.ty != TypeExpr::Bool || t.ty != e.ty {
                return Err(());
            }
            Ok(Term {
                value: format!("(ite {} {} {})", c.value, t.value, e.value),
                ty: t.ty,
                defined: format!(
                    "(and {} (ite {} {} {}))",
                    c.defined, c.value, t.defined, e.defined
                ),
            })
        }
        Expr::Let {
            pat: Pat::Var(name, _),
            ty,
            value,
            body,
            ..
        } => {
            if env.bound(name) {
                return Err(());
            }
            let mut val = encode(value)?;
            if let Some(ann) = ty {
                val = val.coerce(ann)?;
            }
            let sym = format!("lv_{name}_{depth}");
            let mut sub = env.clone();
            sub.vars.insert(name.clone(), (sym.clone(), val.ty));
            let result = encode_expr(body, &sub, fns, consts, depth + 1)?;
            Ok(result.bind(&[format!("({sym} {})", val.value)], &[val.defined]))
        }
        Expr::Call { callee, args, .. } => {
            let f = fns.get(callee.as_str()).ok_or(())?;
            if f.params.len() != args.len() {
                return Err(());
            }
            let mut arg_terms = Vec::with_capacity(args.len());
            for (p, a) in f.params.iter().zip(args) {
                arg_terms.push(encode(a)?.coerce(&p.ty)?);
            }
            // 1. Try exact body inlining first (so non-recursive helpers like `is_digit` inline to exact ranges!)
            if f.decreases.is_none() {
                let mut bindings = Vec::new();
                let mut requirements = Vec::new();
                let mut sub = env.globals();
                for (p, arg) in f.params.iter().zip(&arg_terms) {
                    let sym = format!("fn_{}_{}_{depth}", callee, p.name);
                    bindings.push(format!("({sym} {})", arg.value));
                    requirements.push(arg.defined.clone());
                    sub.vars.insert(p.name.clone(), (sym, p.ty.clone()));
                }
                if let Ok(mut body) =
                    encode_expr(&f.body, &sub, fns, consts, depth + 1).and_then(|b| b.coerce(&f.ret_ty))
                {
                    if let Some(req) = &f.requires {
                        if let Ok(pre) =
                            encode_expr(req, &sub, fns, consts, depth + 1).and_then(Term::proposition)
                        {
                            body.defined = format!("(and {pre} {})", body.defined);
                            return Ok(body.bind(&bindings, &requirements));
                        }
                    } else {
                        return Ok(body.bind(&bindings, &requirements));
                    }
                }
            }
            // 2. Sound fallback for rule-disjointness only: abstract pure `fn` via uninterpreted function
            let uf = env.uf.as_ref().ok_or(())?;
            let ret_sort = smt_sort_with_uf(&f.ret_ty, true)?;
            let mut param_sorts = Vec::with_capacity(f.params.len());
            let mut values = Vec::with_capacity(arg_terms.len());
            let mut reqs = vec!["true".to_owned()];
            for (p, arg) in f.params.iter().zip(arg_terms) {
                param_sorts.push(smt_sort_with_uf(&p.ty, true)?);
                values.push(arg.value);
                reqs.push(arg.defined);
            }
            let sym = format!("uf_fn_{callee}");
            uf.borrow_mut().register_fn(sym.clone(), param_sorts, ret_sort);
            let value = if values.is_empty() {
                sym
            } else {
                format!("({sym} {})", values.join(" "))
            };
            Ok(Term {
                value,
                ty: f.ret_ty.clone(),
                defined: format!("(and {})", reqs.join(" ")),
            })
        }
        Expr::QualCall { ns, op, args, .. } => {
            let args = args
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .map(encode)
                .collect::<Result<Vec<_>, _>>()?;
            encode_qualified(ns, op, args, env, depth)
        }
        _ => Err(()),
    }
}

fn encode_qualified(
    ns: &str,
    op: &str,
    args: Vec<Term>,
    env: &SmtEnv,
    depth: usize,
) -> Result<Term, ()> {
    let symbol = format!("hook_{ns}_{op}");
    if let Some(sig) = env.hooks.get(&symbol) {
        if args.len() != sig.params.len() {
            return Err(());
        }
        let mut values = Vec::new();
        let mut requirements = vec!["true".to_owned()];
        for (arg, p) in args.into_iter().zip(&sig.params) {
            let arg = arg.coerce(&p.ty)?;
            values.push(arg.value);
            requirements.push(arg.defined);
        }
        let value = if values.is_empty() {
            symbol
        } else {
            format!("({symbol} {})", values.join(" "))
        };
        let ty = sig.ret_ty.clone();
        let value = if ty == TypeExpr::Bool {
            value
        } else {
            mask_smt(IntWidth::from_type(&ty), &value)
        };
        return Ok(Term {
            value,
            ty,
            defined: format!("(and {})", requirements.join(" ")),
        });
    }
    if matches!(ns, "U8" | "U16" | "U32" | "U64" | "I64")
        && op == "to_int"
        && let [a] = args.as_slice()
    {
        return Ok(Term {
            value: a.value.clone(),
            ty: TypeExpr::Int,
            defined: a.defined.clone(),
        });
    }
    if let Some(uf) = &env.uf
        && let Some(ret_ty) = pure_stdlib_uf_ret_ty(ns, op, args.len())
    {
        let ret_sort = smt_sort_with_uf(&ret_ty, true)?;
        let mut param_sorts = Vec::with_capacity(args.len());
        let mut values = Vec::with_capacity(args.len());
        let mut reqs = vec!["true".to_owned()];
        for arg in args {
            param_sorts.push(smt_sort_with_uf(&arg.ty, true)?);
            values.push(arg.value);
            reqs.push(arg.defined);
        }
        let sym = format!("uf_std_{ns}_{op}");
        uf.borrow_mut().register_fn(sym.clone(), param_sorts, ret_sort);
        let value = if values.is_empty() {
            sym
        } else {
            format!("({sym} {})", values.join(" "))
        };
        return Ok(Term {
            value,
            ty: ret_ty,
            defined: format!("(and {})", reqs.join(" ")),
        });
    }
    encode_width_qualified(ns, op, &args, depth)
}

fn encode_width_qualified(ns: &str, op: &str, args: &[Term], depth: usize) -> Result<Term, ()> {
    let ty = match ns {
        "U8" => TypeExpr::U8,
        "U16" => TypeExpr::U16,
        "U32" => TypeExpr::U32,
        "U64" => TypeExpr::U64,
        "I64" => TypeExpr::I64,
        "U256" => TypeExpr::U256,
        "Int" => TypeExpr::Int,
        _ => return Err(()),
    };
    let [a, b] = args else {
        return Err(());
    };
    if ty != TypeExpr::U256 && (a.width()? == IntWidth::U256 || b.width()? == IntWidth::U256) {
        return Err(());
    }
    if matches!(op, "trunc_div" | "trunc_rem") {
        let signed = matches!(ty, TypeExpr::I64 | TypeExpr::Int);
        let value = match (op, signed) {
            ("trunc_div", false) => format!("(div {} {})", a.value, b.value),
            ("trunc_rem", false) => format!("(mod {} {})", a.value, b.value),
            ("trunc_div", true) => smt_tdiv(&a.value, &b.value, depth),
            _ => smt_trem(&a.value, &b.value, depth),
        };
        let defined = format!("(and {} {} (not (= {} 0)))", a.defined, b.defined, b.value);
        return Term { value, ty, defined }.checked();
    }
    if matches!(ty, TypeExpr::I64 | TypeExpr::Int) {
        return Err(());
    }
    let operator = match op {
        "wrapping_add" => "+",
        "wrapping_sub" => "-",
        "wrapping_mul" => "*",
        _ => return Err(()),
    };
    let value = mask_smt(
        IntWidth::from_type(&ty),
        &format!("({operator} {} {})", a.value, b.value),
    );
    Ok(Term {
        value,
        ty,
        defined: format!("(and {} {})", a.defined, b.defined),
    })
}

fn pure_stdlib_uf_ret_ty(ns: &str, op: &str, arity: usize) -> Option<TypeExpr> {
    match (ns, op, arity) {
        ("Str" | "List" | "Bytes", "len", 1) => Some(TypeExpr::U64),
        ("Str", "slice", 3) | ("Str", "concat", 2) => Some(TypeExpr::Str),
        ("Str", "starts_with" | "ends_with", 2)
        | ("Map" | "Set", "contains", 2) => Some(TypeExpr::Bool),
        ("Str", "byte_at", 2) | ("Bytes", "get", 2) => {
            Some(TypeExpr::Option(Box::new(TypeExpr::U8)))
        }
        ("Bytes", "get_or", 3) => Some(TypeExpr::U8),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{LawProofStatus, prove_core_laws_with_z3, z3_available};
    use crate::lang::elaborate_spec;

    fn law_status(src: &str) -> LawProofStatus {
        let core = elaborate_spec(src).expect("elaborate law fixture");
        let report = prove_core_laws_with_z3(&core).expect("run z3");
        report.laws[0].status.clone()
    }

    #[test]
    fn division_and_remainder_are_checked_euclidean() {
        if !z3_available() {
            return;
        }
        assert_eq!(
            law_status("law rem_nonneg: forall n: Int . n % 256 >= 0;"),
            LawProofStatus::Proved,
            "Euclidean remainder is always non-negative for non-zero divisor"
        );
        assert_eq!(
            law_status("law rem_trunc_sign: forall n: Int . (n < 0) ==> (Int::trunc_rem(n, 2) <= 0);"),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status("law div_euclid_neg: forall n: Int . (n < 0 && n >= 0 - 4) ==> (n / 4 == 0 - 1);"),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status("law div_trunc: forall n: Int . (n < 0 && n > 0 - 4) ==> (Int::trunc_div(n, 4) == 0);"),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_rem: forall a: Int, b: Int . (b != 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Refuted,
            "the host minimum divided by -1 overflows"
        );
        assert_eq!(
            law_status(
                "law div_rem_safe: forall a: Int, b: Int . (b > 0 && a >= 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_rem_signed: forall a: Int, b: Int . (a >= 0 - 1000 && a <= 1000 && b != 0 && b >= 0 - 1000 && b <= 1000) ==> ((b * (a / b)) + (a % b) == a && (a % b) >= 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status("law div_zero_refuted: forall a: Int . (a / 0 == 0);"),
            LawProofStatus::Refuted,
            "division by zero is undefined/refused"
        );
        assert_eq!(
            law_status("law rem_zero_refuted: forall a: Int . (a % 0 == a);"),
            LawProofStatus::Refuted,
            "remainder by zero is undefined/refused"
        );
        let core = elaborate_spec(
            "fn bad_div(a: U8, b: U8) -> U8 { a / b }\n\
             fn guarded_div(a: U8, b: U8) -> U8 { if b == 0 { 0 } else { a / b } }\n\
             fn req_div(a: U64, b: U64) -> U64 requires b > 0 { a / b }\n\
             fn bad_i64_div(a: I64, b: I64) -> I64 requires b != 0 { a / b }",
        )
        .expect("elaborate bounds fixtures");
        let report = prove_core_laws_with_z3(&core).expect("run z3 bounds");
        let warned: Vec<&str> = report
            .bounds_warnings
            .iter()
            .map(|w| w.location.as_str())
            .collect();
        assert!(warned.contains(&"fn bad_div"), "warned={warned:?}");
        assert!(warned.contains(&"fn bad_i64_div"), "warned={warned:?}");
        assert!(!warned.contains(&"fn guarded_div"), "warned={warned:?}");
        assert!(!warned.contains(&"fn req_div"), "warned={warned:?}");
    }
}

#![forbid(unsafe_code)]
//! Live Z3 SMT verification for `kayo-lang` specifications (`kayo dsl prove`), hardened
//! with deterministic `rlimit` + `smt.random_seed`, `ToolError` separation, vacuity checks,
//! `core_eval` counterexample replay, and opt-in `ArtifactCache` persistence.
//!
//! Discharges three classes of proof obligations against live `z3 -in -smt2`:
//! 1. **Pure equational `law`s** (`forall x: T, ... . P(x)`): proves universal validity (`unsat`
//!    on `¬P`, verified non-vacuous) or reports `Refuted` when `core_eval` confirms the Z3
//!    counterexample model (`sat`).
//!    A model that `core_eval` does not confirm is reported as `Unknown`.
//! 2. **1-step inductive machine laws** (`forall [s1, s2] in M::steps. P(s1, s2)`): verifies
//!    every rule transition of machine `M`, reporting `Proved` when all rules preserve `P` (with
//!    at least one non-vacuous case) or `Refuted` naming the violating rule and witness state.
//! 3. **Rule guard disjointness & static checked-arithmetic bounds**: discharges syntactically
//!    unresolved overlapping rule pairs (`guard_a ∧ guard_b` `unsat`) and checks fixed-width
//!    checked arithmetic and divisor sites under rule/function `requires` preconditions.
//!
//! Every query of one batch runs in one persistent `z3 -in -smt2` worker (`Z3Session`).
//! Each query starts with `(reset)` and ends with a nonce-tagged `(echo ...)`, so the solver state
//! observed by a query depends only on that query.
//! Any unframed output, solver error, stderr output, or transport failure destroys the worker.
//! Queries are bounded only by the deterministic `:rlimit`; any wall-clock `:timeout` option is
//! stripped before submission.
//! The parent-side wall-clock guard only catches hung solvers and yields an uncached `Unknown`.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{BufReader, BufWriter, Write as _};
use std::process::{ChildStdin, ChildStdout};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use super::ast;
use super::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId, Z3LawCaseScripts, Z3LawVerdictKey,
    Z3ObligationClass, Z3QueryOutcomeKey, Z3RuleWindowKey,
};
use super::check::check_and_elaborate;
use super::core_eval::{EvalOutcome, Val, eval_program};
use super::core_hash::CoreDigestTable;
use super::core_ir::{
    CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, FloatWidth, FnOrigin, IntWidth, LawBody,
    LawDecl, Pat, TestDecl, TypeExpr, VarId,
};
use super::ide_contract::{CancelToken, IdeProviderError, TryLawRequest, TryLawVerdict};
use super::instantiate::{InstantiationSpec, has_index_params, with_const_args};
use super::parser::parse_program;
use super::slice::SliceProfile;
use super::smt_ir::{Law, Plan, Z3_DEFAULT_RLIMIT, Z3_ENC_VERSION};

fn lower_smt_plan(core: &CoreProgram) -> Plan {
    Plan::lower(core).0
}
use super::span::{LangError, Span};
use super::u256::KayoU256;

/// Named ref-table namespace for cached Z3 law verdicts.
pub const Z3_VERDICT_REF_NAMESPACE: &str = Z3LawVerdictKey::DOMAIN;

/// Blob schema version for cached Z3 law verdicts.
pub const Z3_VERDICT_SCHEMA: u16 = Z3LawVerdictKey::SCHEMA;

/// Named ref-table namespace for cached decided Z3 outcomes of overlap and bounds obligations.
pub const Z3_QUERY_REF_NAMESPACE: &str = Z3QueryOutcomeKey::DOMAIN;

/// Blob schema version for cached Z3 overlap and bounds outcomes.
pub const Z3_QUERY_SCHEMA: u16 = Z3QueryOutcomeKey::SCHEMA;

/// Named ref-table namespace for cached Z3 depth-2 rule-window reachability verdicts.
pub const Z3_RULE_WINDOW_REF_NAMESPACE: &str = Z3RuleWindowKey::DOMAIN;

/// Blob schema version for cached Z3 rule-window verdicts.
pub const Z3_RULE_WINDOW_SCHEMA: u16 = Z3RuleWindowKey::SCHEMA;

/// Parent-side wall-clock guard per Z3 worker, measured from spawn.
const Z3_WALL_GUARD: Duration = Duration::from_secs(900);

/// Workers older than this are retired before the next query, so every query keeps at least
/// `Z3_WALL_GUARD - Z3_RECYCLE_AGE` of wall-clock headroom.
const Z3_RECYCLE_AGE: Duration = Duration::from_secs(300);

const Z3_STDERR_TAIL_BYTES: usize = 64 * 1024;

const Z3_SYNC_TAG_PREFIX: &str = "kayo-z3-sync";

pub use super::ide::{LawProofEntry, LawProofStatus};

/// Single Z3 explicit law verification row shared with audit summaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofLawRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Law name.
    pub law_name: String,
    /// Exact verified theorem or explicit waiver for a solver-unknown law.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub discharge: Option<String>,
    /// Status (`proved`, `refuted`, `unknown`).
    pub status: String,
    /// Counterexample or witness detail.
    pub detail: String,
}

/// Single emitted Lean theorem row shared with audit summaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofLeanRow {
    /// Case ID or spec name.
    pub case_id: String,
    /// Lean theorem identifier for the checked obligation.
    pub theorem_name: String,
    /// Constructor restrictions for conditional mapping theorems.
    #[serde(default)]
    pub domain: Vec<String>,
    /// Obligation kind.
    pub kind: String,
    /// Generated, compiled, or kernel-audited proof status.
    pub status: String,
    /// True only after verifying the generated module and its axioms.
    pub zero_sorry: bool,
}

/// Registers the Z3 law prover callback with [`super::ide::register_law_prover`].
pub fn register_ide_law_prover() {
    super::ide::register_law_prover(|core, cache| {
        let res = if let Some(c) = cache {
            prove_core_laws_with_z3_cached(core, c, &ToolchainId::current())
        } else {
            prove_core_laws_with_z3(core)
        };
        res.map_or_else(|_| Vec::new(), |r| r.laws)
    });
}

/// Z3 verdict for a syntactically unresolved pair of rules in the same machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Advisory warning when Z3 finds a reachable overflow/underflow for a checked fixed-width op.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundsWarning {
    /// Location (`Machine::rule` or `fn name`).
    pub location: String,
    /// Human-readable operation description (e.g. `U64::Add`).
    pub op: String,
    /// Concrete Z3 counterexample model triggering overflow/underflow.
    pub counterexample: String,
}

/// Summary report from [`prove_core_laws_with_z3`] or [`prove_core_laws_with_z3_cached`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    /// Total `law` declarations inspected.
    pub total: usize,
    /// Number of laws proved (`unsat` negation, non-vacuous).
    pub proved: usize,
    /// Number of laws refuted with a concrete counterexample (or refused as vacuous).
    pub refuted: usize,
    /// Number of laws outside the SMT fragment or `unknown`.
    pub unknown: usize,
    /// Number of laws where Z3 returned a solver/process tool error, or whose replay has a soundness
    /// fault.
    #[serde(default)]
    pub tool_errors: usize,
    /// Number of law verdicts, overlap outcomes, and bounds outcomes served directly from
    /// `ArtifactCache`.
    #[serde(default)]
    pub cache_hits: usize,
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
    /// Declarations with checked arithmetic that SMT lowering cannot express, so no bounds
    /// obligation was checked.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported_bounds: Vec<String>,
    /// Non-vacuity of every law of [`Self::laws`]: `true` when Z3 falsified every vacuity
    /// mutant of the law (the law body with one guarded literal occurrence weakened to a
    /// constant, see `Mutants`), or the law has none; `false` when a mutant is valid, undecided,
    /// not lowered, or the body has a form the mutant walker does not model. A law whose
    /// non-vacuity is `false` is never [`LawProofStatus::Proved`]: a valid mutant makes it
    /// [`LawProofStatus::Refuted`] with a detail starting with `vacuous`, an undecided one
    /// [`LawProofStatus::Unknown`] with a detail starting with [`NON_VACUITY_UNVERIFIED`].
    #[serde(default)]
    pub non_vacuous: BTreeMap<String, bool>,
}

/// Detail prefix of a law whose implication premises Z3 could not show satisfiable.
pub const NON_VACUITY_UNVERIFIED: &str = "non-vacuity unverified";

/// Whether the verdict `entry` carries non-vacuity: it is neither a vacuity refusal nor a law
/// whose implication premises could not be shown satisfiable (see
/// [`ProveReport::non_vacuous`]).
#[must_use]
pub fn entry_non_vacuous(entry: &LawProofEntry) -> bool {
    let detail = entry.detail.as_deref().unwrap_or_default();
    !(entry.status == LawProofStatus::Refuted && detail.starts_with("vacuous")
        || detail.starts_with(NON_VACUITY_UNVERIFIED))
}

fn fold_non_vacuity_entry(entry: &mut LawProofEntry, verdict: &NonVacuity) -> bool {
    let (status, detail) = match (verdict, &entry.status) {
        (NonVacuity::Vacuous(premise), LawProofStatus::Proved | LawProofStatus::Refuted) => (
            LawProofStatus::Refuted,
            format!(
                "vacuous law: it still holds with literal occurrence #{premise} weakened \
                 (an unsatisfiable guard, an unreachable branch, or a disjunct that \
                 holds alone)"
            ),
        ),
        (NonVacuity::Unverified(why), LawProofStatus::Proved) => (
            LawProofStatus::Unknown,
            format!("{NON_VACUITY_UNVERIFIED}: {why}"),
        ),
        _ => return false,
    };
    entry.detail = Some(match entry.detail.take() {
        Some(old) if entry.status == LawProofStatus::Refuted => format!("{detail}; {old}"),
        _ => detail,
    });
    entry.status = status;
    true
}

impl ProveReport {
    /// Records [`Self::non_vacuous`] and demotes every law whose premises are not all witnessed.
    fn fold_non_vacuity(&mut self, verdicts: &BTreeMap<String, NonVacuity>) {
        for entry in &mut self.laws {
            let verdict = verdicts.get(&entry.name).unwrap_or(&NonVacuity::Witnessed);
            self.non_vacuous
                .insert(entry.name.clone(), *verdict == NonVacuity::Witnessed);
            let prev = entry.status.clone();
            if !fold_non_vacuity_entry(entry, verdict) {
                continue;
            }
            match prev {
                LawProofStatus::Proved => self.proved -= 1,
                LawProofStatus::Refuted => self.refuted -= 1,
                LawProofStatus::Unknown
                | LawProofStatus::ToolError
                | LawProofStatus::SoundnessFault => {}
            }
            if entry.status == LawProofStatus::Refuted {
                self.refuted += 1;
            } else {
                self.unknown += 1;
            }
        }
    }

    fn record_bound(&mut self, location: &str, op: String, result: Z3Outcome) {
        let counterexample = match result {
            Z3Outcome::Unsat => {
                self.bounds_safe += 1;
                return;
            }
            Z3Outcome::Sat(model) => model,
            Z3Outcome::Unknown(msg) => format!("unknown ({msg})"),
            Z3Outcome::ToolError(msg) => {
                self.tool_errors += 1;
                format!("tool error ({msg})")
            }
        };
        self.bounds_warnings.push(BoundsWarning {
            location: location.to_owned(),
            op,
            counterexample,
        });
    }

    /// Returns `true` when zero laws were refuted and zero tool errors occurred.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.refuted == 0 && self.tool_errors == 0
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
        let unlowered = match self.unsupported_bounds.len() {
            0 => String::new(),
            n => format!(", {n} unlowered"),
        };
        let _ = writeln!(
            out,
            "dsl prove (Z3): {} laws ({} proved, {} refuted, {} unknown, {} tool_err) | {} overlaps ({} z3-disjoint) | bounds ({} safe, {} possible-overflow{unlowered})",
            self.total,
            self.proved,
            self.refuted,
            self.unknown,
            self.tool_errors,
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
        for location in &self.unsupported_bounds {
            let _ = writeln!(out, "  [bounds unlowered] {location}");
        }
        out
    }
}

/// Returns the first trimmed line of `--version` of the process-wide resolved `z3`.
#[must_use]
pub fn z3_version() -> Option<String> {
    kayo_process::tools::resolved_z3().map(|z3| z3.version.clone())
}

/// Returns `true` when the `z3` solver binary is available on `PATH`.
#[must_use]
pub fn z3_available() -> bool {
    z3_version().is_some()
}

/// Discharge every `law`, syntactically unresolved rule overlap, and checked-arithmetic
/// bounds obligation in `core` using live `z3`.
///
/// # Errors
///
/// Returns [`LangError`] if `core` is unsealed or `z3` fails to spawn.
pub fn prove_core_laws_with_z3(core: &CoreProgram) -> Result<ProveReport, LangError> {
    let program = z3_program(core)?;
    prove_core_laws_impl(&program, None, None, &assumed_premises(&program))
}

/// Discharge every `law`, overlap, and bounds obligation in `core` using live `z3`, reusing
/// cached `Proved` / `Refuted` law verdicts and cached `sat` / `unsat` overlap and bounds
/// outcomes from `cache`.
///
/// Never caches `Unknown` or `ToolError` results. Cache keys bind `toolchain` (with `z3_version`
/// folded in), the resolved `z3` path and version, `Z3_ENC_VERSION`, `Z3_DEFAULT_RLIMIT`, the
/// schema version, and the exact SMT scripts issued.
/// Overlap and bounds outcomes key the script as `(prefix_digest, goal_digest, framing_tag)`;
/// laws also bind the Merkle-SCC transitive digest
/// and the intermediate-safety and premises-only scripts.
///
/// # Errors
///
/// Returns [`LangError`] if `core` is unsealed or `z3` fails to spawn.
pub fn prove_core_laws_with_z3_cached(
    core: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
) -> Result<ProveReport, LangError> {
    let mut effective_tc = toolchain.clone();
    effective_tc.z3_version =
        kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
    let program = z3_program(core)?;
    let assumed = assumed_premises(&program);
    prove_core_laws_impl(&program, Some(cache), Some(&effective_tc), &assumed)
}

/// SMT law name of member `law` of `law_group` `group`.
#[must_use]
pub fn law_group_member_name(group: &str, law: &str) -> String {
    format!("{group}::{law}")
}

/// The program Z3 lowers for `core`: every closed use of a generic machine monomorphized, every
/// law over a generic machine that depends on a generic parameter kept open (see
/// [`CoreProgram::has_open_laws`]), so its verdict covers every instance,
/// every `fn` with const parameters kept open, so its bounds hold for every accepted argument,
/// every non-premise `law_group` member hoisted to a top-level obligation named
/// [`law_group_member_name`], and every non-premise `abi` law hoisted once per implementing
/// machine as [`abi_law_name`] (the checker keeps the `abi`'s generic parameters out of its
/// laws, so a law the SMT lowering cannot express is reported `Unknown`, never omitted).
///
/// # Errors
/// Returns the instantiation refusal, a `z3-prove` error for a generic machine template left
/// without a closed instance or a hoisted name that collides with another SMT law, and reseal
/// failures.
pub fn z3_program(core: &CoreProgram) -> Result<Cow<'_, CoreProgram>, LangError> {
    let uses = InstantiationSpec::closed_uses(core);
    if core.has_open_laws() {
        return open_program(core, &uses);
    }
    let generic = |p: &CoreProgram| {
        p.machines
            .iter()
            .find(|m| !m.generic_params.is_empty())
            .cloned()
    };
    let instantiated = if uses.is_empty() && !has_index_params(core) {
        Ok(Cow::Borrowed(core))
    } else {
        core.instantiate(&uses).map(Cow::Owned)
    };
    let program = match instantiated {
        Ok(program) if generic(&program).is_none() => program,
        other => match closed_with_plan(core) {
            Some(closed) => Cow::Owned(closed),
            None => other?,
        },
    };
    if let Some(m) = generic(&program) {
        return Err(no_closed_instance(&m.name));
    }
    hoisted(program)
}

/// [`z3_program`] of a program with open laws, whose closed uses are `uses`.
fn open_program<'a>(
    core: &CoreProgram,
    uses: &[InstantiationSpec],
) -> Result<Cow<'a, CoreProgram>, LangError> {
    let program = core.instantiate_open(uses)?;
    // The laws of an `abi` are hoisted per instance, so a template needs one to have them.
    let instance = |name: &str| {
        let mut templates = program
            .machines
            .iter()
            .filter_map(|m| m.template.as_ref().map(|t| t.name.as_str()));
        templates.any(|t| t == name)
    };
    let missing = program
        .machines
        .iter()
        .find(|m| !m.generic_params.is_empty() && m.primary_abi(&program).is_some() && !instance(&m.name));
    if let Some(m) = missing {
        return Err(no_closed_instance(&m.name));
    }
    hoisted(Cow::Owned(program))
}

fn no_closed_instance(machine: &str) -> LangError {
    LangError::Backend {
        backend: "z3-prove",
        detail: format!(
            "generic machine `{machine}` has no closed instance to lower; name it with closed arguments"
        ),
    }
}

/// `program` with every `law_group` member and `abi` law that Z3 discharges at the top level.
fn hoisted(program: Cow<'_, CoreProgram>) -> Result<Cow<'_, CoreProgram>, LangError> {
    let mut members: Vec<LawDecl> = program
        .law_groups
        .iter()
        .flat_map(|g| {
            g.laws.iter().filter(|l| !l.is_premise).map(|l| {
                let mut hoisted = l.clone();
                hoisted.name = law_group_member_name(&g.name, &l.name);
                hoisted
            })
        })
        .collect();
    members.extend(abi_laws(&program)?);
    if members.is_empty() {
        return Ok(program);
    }
    let smt_plan = lower_smt_plan(&program);
    let mut taken: BTreeSet<&str> = smt_plan.laws.iter().map(|l| l.name.as_str()).collect();
    if let Some(dup) = members.iter().find(|l| !taken.insert(l.name.as_str())) {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: format!(
                "hoisted law `{}` collides with another SMT law",
                dup.name
            ),
        });
    }
    reseal_scratch(&program, |d| d.laws.extend(members)).map(Cow::Owned)
}

/// The closed form of `core` with an SMT plan, when it has an instance of every generic machine.
///
/// [`CoreProgram::instantiate`] does not follow the arguments of a `fn` with const parameters, so
/// an instance that only such a function names exists only here.
fn closed_with_plan(core: &CoreProgram) -> Option<CoreProgram> {
    let closed = core.executable().ok()?;
    let has_instance = |name: &str| {
        let mut templates = closed.machines.iter().filter_map(|m| m.template.as_ref().map(|t| t.name.as_str()));
        templates.any(|t| t == name)
    };
    let mut templates = core.machines.iter().filter(|m| !m.generic_params.is_empty());
    if !templates.all(|m| has_instance(&m.name)) {
        return None;
    }
    reseal_scratch(closed, |_| {}).ok()
}

/// `program` with `edit` applied, resealed as a module-free scratch program: hoisted and
/// synthetic laws have no source module, and Z3 lowering never reads provenance, so a loaded
/// multi-module package reseals like a single-source one.
fn reseal_scratch(
    program: &CoreProgram,
    edit: impl FnOnce(&mut super::core_ir::CoreProgramData),
) -> Result<CoreProgram, LangError> {
    program.try_reseal(|d| {
        edit(d);
        d.decl_modules = super::ast::DeclModules::default();
    })
}

/// SMT law name of `abi` law `law` instantiated for implementing machine `machine`.
#[must_use]
pub fn abi_law_name(abi: &str, machine: &str, law: &str) -> String {
    format!("{abi}::{machine}::{law}")
}

/// Every non-premise law of every `abi` a machine of `program` implements, named
/// [`abi_law_name`], with the machine's `abi` arguments substituted in its binder types.
fn abi_laws(program: &CoreProgram) -> Result<Vec<LawDecl>, LangError> {
    let mut out = Vec::new();
    for m in program
        .machines
        .iter()
        .filter(|m| m.generic_params.is_empty())
    {
        for iface_ty in m.abi_ifaces(program) {
            let TypeExpr::Named(abi, args) = iface_ty else {
                continue;
            };
            let iface = program
                .abis
                .iter()
                .find(|a| &a.name == abi && a.kind == super::core_ir::IfaceKind::Abi)
                .ok_or_else(|| LangError::Backend {
                    backend: "z3-prove",
                    detail: format!("machine `{}` implements unknown abi `{abi}`", m.name),
                })?;
            let params: Vec<String> = iface
                .generic_params
                .iter()
                .map(|g| g.name().to_owned())
                .collect();
            if params.len() != args.len() {
                return Err(LangError::Backend {
                    backend: "z3-prove",
                    detail: format!(
                        "machine `{}` implements abi `{abi}` with {} argument(s), expected {}",
                        m.name,
                        args.len(),
                        params.len()
                    ),
                });
            }
            for law in iface.laws.iter().filter(|l| !l.is_premise) {
                let mut hoisted = law.clone();
                hoisted.name = abi_law_name(abi, &m.name, &law.name);
                if let LawBody::ForallVal { params: ps, .. } = &mut hoisted.body {
                    for p in ps {
                        super::resolve::substitute(&mut p.ty, &params, args)
                            .map_err(|e| e.at(crate::lang::span::Span::default()))?;
                    }
                }
                out.push(hoisted);
            }
        }
    }
    Ok(out)
}

/// SMT law name of `effect` law `law` instantiated for implementing handler machine `machine`.
#[must_use]
pub fn effect_handler_law_name(effect: &str, machine: &str, law: &str) -> String {
    format!("{effect}::{machine}::{law}")
}

fn resolve_handler_machine<'a>(
    core: &'a CoreProgram,
    handler_machine: &str,
) -> Result<&'a super::core_ir::CoreMachine, LangError> {
    if let Some(m) = core.machines.iter().find(|m| m.name == handler_machine) {
        return Ok(m);
    }
    let matches: Vec<&super::core_ir::CoreMachine> = core
        .machines
        .iter()
        .filter(|m| core.decl_modules.source_name(&m.name) == handler_machine)
        .collect();
    match matches.as_slice() {
        [only] => Ok(only),
        [] => Err(LangError::Backend {
            backend: "z3-prove",
            detail: format!("unknown handler machine `{handler_machine}`"),
        }),
        many => Err(LangError::Backend {
            backend: "z3-prove",
            detail: format!(
                "ambiguous handler machine `{handler_machine}` ({})",
                many.iter()
                    .map(|m| m.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn type_expr_to_core_ty(ty: &TypeExpr, core: &CoreProgram) -> CoreTy {
    use super::core_ir::{CoreGenericArg, MachineRef};
    match ty {
        TypeExpr::Unit => CoreTy::Unit,
        TypeExpr::Bool => CoreTy::Bool,
        TypeExpr::Str => CoreTy::Str,
        TypeExpr::Bytes => CoreTy::Bytes,
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int => CoreTy::Int(IntWidth::from_type(ty)),
        TypeExpr::F32 => CoreTy::Float(FloatWidth::F32),
        TypeExpr::F64 => CoreTy::Float(FloatWidth::F64),
        TypeExpr::Option(inner) => CoreTy::Option(Box::new(type_expr_to_core_ty(inner, core))),
        TypeExpr::List(inner) => CoreTy::List(Box::new(type_expr_to_core_ty(inner, core))),
        TypeExpr::Set(inner) => CoreTy::Set(Box::new(type_expr_to_core_ty(inner, core))),
        TypeExpr::Result(ok, err) => CoreTy::Result(
            Box::new(type_expr_to_core_ty(ok, core)),
            Box::new(type_expr_to_core_ty(err, core)),
        ),
        TypeExpr::Map(k, v) => CoreTy::Map(
            Box::new(type_expr_to_core_ty(k, core)),
            Box::new(type_expr_to_core_ty(v, core)),
        ),
        TypeExpr::Tuple(a, b, _) => CoreTy::Pair(
            Box::new(type_expr_to_core_ty(a, core)),
            Box::new(type_expr_to_core_ty(b, core)),
        ),
        TypeExpr::Trace(inner) => {
            if let TypeExpr::Named(name, args) = inner.as_ref() {
                CoreTy::Trace(MachineRef {
                    name: name.clone(),
                    args: args
                        .iter()
                        .map(|a| {
                            if let TypeExpr::ConstNat(e) = a {
                                CoreGenericArg::Nat(e.clone())
                            } else {
                                CoreGenericArg::Type(type_expr_to_core_ty(a, core))
                            }
                        })
                        .collect(),
                    states: None,
                })
            } else {
                CoreTy::List(Box::new(type_expr_to_core_ty(inner, core)))
            }
        }
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(name, _) = inner.as_ref() {
                CoreTy::Struct(format!("__pool_{name}"), Vec::new())
            } else {
                type_expr_to_core_ty(inner, core)
            }
        }
        TypeExpr::ConstNat(e) => CoreTy::Nat(e.clone()),
        TypeExpr::MachineStates(inner, _) => type_expr_to_core_ty(inner, core),
        TypeExpr::Named(name, args) => {
            let core_args: Vec<CoreTy> = args
                .iter()
                .map(|a| type_expr_to_core_ty(a, core))
                .collect();
            if core.enums.iter().any(|e| e.name == *name) {
                CoreTy::Enum(name.clone(), core_args)
            } else {
                CoreTy::Struct(name.clone(), core_args)
            }
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn substitute_core_ty(ty: &mut CoreTy, map: &BTreeMap<String, CoreTy>) {
    use super::core_ir::CoreGenericArg;
    if map.is_empty() {
        return;
    }
    match ty {
        CoreTy::TypeParam(name) => {
            if let Some(replacement) = map.get(name) {
                *ty = replacement.clone();
            }
        }
        CoreTy::Struct(name, args) if args.is_empty() => {
            if let Some(replacement) = map.get(name) {
                *ty = replacement.clone();
            }
        }
        CoreTy::Struct(_, args) | CoreTy::Enum(_, args) => {
            for a in args {
                substitute_core_ty(a, map);
            }
        }
        CoreTy::List(inner) | CoreTy::Option(inner) | CoreTy::Set(inner) => {
            substitute_core_ty(inner, map);
        }
        CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
            substitute_core_ty(a, map);
            substitute_core_ty(b, map);
        }
        CoreTy::MachineState(mref)
        | CoreTy::Trace(mref)
        | CoreTy::Step(mref)
        | CoreTy::Tapes(mref) => {
            for a in &mut mref.args {
                if let CoreGenericArg::Type(t) = a {
                    substitute_core_ty(t, map);
                }
            }
        }
        CoreTy::Unit
        | CoreTy::Bool
        | CoreTy::Str
        | CoreTy::Bytes
        | CoreTy::Int(_)
        | CoreTy::Float(_)
        | CoreTy::Nat(_) => {}
    }
}

struct EffectLawRewriter<'a> {
    implemented_effects: &'a BTreeSet<String>,
    synth_fns: &'a BTreeMap<String, String>,
    ty_params: &'a [String],
    ty_args: &'a [TypeExpr],
    core_ty_map: &'a BTreeMap<String, CoreTy>,
}

impl EffectLawRewriter<'_> {
    fn rewrite_ty(&self, ty: &mut CoreTy) {
        substitute_core_ty(ty, self.core_ty_map);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive CoreExpr rewrite across all expression forms"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn rewrite_expr(&self, expr: &mut Expr) -> Result<(), LangError> {
        use super::core_ir::{CalleeTarget, CoreGenericArg, QualTarget, QueryClause};
        match expr {
            Expr::Unit(ty)
            | Expr::Int(_, ty)
            | Expr::BigInt(_, ty)
            | Expr::Float(_, _, ty)
            | Expr::Bool(_, ty)
            | Expr::Str(_, ty)
            | Expr::Var(_, ty)
            | Expr::Const(_, ty)
            | Expr::ConstParam { ty, .. }
            | Expr::None(ty) => self.rewrite_ty(ty),
            Expr::Coerce {
                value, result_ty, ..
            } => {
                self.rewrite_expr(value)?;
                self.rewrite_ty(result_ty);
            }
            Expr::Tuple(a, b, ty) => {
                self.rewrite_expr(a)?;
                self.rewrite_expr(b)?;
                self.rewrite_ty(ty);
            }
            Expr::Quantifier {
                pred, result_ty, ..
            } => {
                self.rewrite_expr(pred)?;
                self.rewrite_ty(result_ty);
            }
            Expr::Some(inner, ty)
            | Expr::Ok(inner, ty)
            | Expr::Err(inner, ty)
            | Expr::Try(inner, _, ty)
            | Expr::Field {
                base: inner,
                result_ty: ty,
                ..
            }
            | Expr::Unary {
                expr: inner,
                result_ty: ty,
                ..
            }
            | Expr::IsPat {
                expr: inner,
                result_ty: ty,
                ..
            } => {
                self.rewrite_expr(inner)?;
                self.rewrite_ty(ty);
            }
            Expr::MachineInit {
                generic_args,
                fields,
                hook_binds,
                result_ty,
                ..
            } => {
                for a in generic_args {
                    if let CoreGenericArg::Type(t) = a {
                        self.rewrite_ty(t);
                    }
                }
                for (_, v) in fields {
                    self.rewrite_expr(v)?;
                }
                for hb in hook_binds {
                    for a in &mut hb.args {
                        self.rewrite_expr(a)?;
                    }
                    self.rewrite_expr(&mut hb.result)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::MachineRun {
                generic_args,
                fields,
                handle_arms,
                hook_binds,
                result_ty,
                ..
            } => {
                for a in generic_args {
                    if let CoreGenericArg::Type(t) = a {
                        self.rewrite_ty(t);
                    }
                }
                for (_, v) in fields {
                    self.rewrite_expr(v)?;
                }
                for arm in handle_arms {
                    self.rewrite_expr(&mut arm.arg)?;
                }
                for hb in hook_binds {
                    for a in &mut hb.args {
                        self.rewrite_expr(a)?;
                    }
                    self.rewrite_expr(&mut hb.result)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::ListFold {
                list,
                init,
                body,
                result_ty,
                ..
            } => {
                self.rewrite_expr(list)?;
                self.rewrite_expr(init)?;
                self.rewrite_expr(body)?;
                self.rewrite_ty(result_ty);
            }
            Expr::QualCall {
                target,
                args,
                result_ty,
                ..
            } => {
                if let Some(arg_list) = args.as_mut() {
                    for a in arg_list {
                        self.rewrite_expr(a)?;
                    }
                }
                self.rewrite_ty(result_ty);
                if let QualTarget::Hook { effect, op } = target
                    && self.implemented_effects.contains(effect)
                    && let Some(synth_fn) = self.synth_fns.get(op)
                {
                    let call_args = args.take().unwrap_or_default();
                    let ty = result_ty.clone();
                    *expr = Expr::Call {
                        builtin: None,
                        target: CalleeTarget::Fn(synth_fn.clone()),
                        callee: synth_fn.clone(),
                        generic_args: Vec::new(),
                        args: call_args,
                        result_ty: ty,
                    };
                }
            }
            Expr::CtorStruct {
                fields, result_ty, ..
            } => {
                for (_, v) in fields {
                    self.rewrite_expr(v)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::StructLit {
                base,
                fields,
                result_ty,
                ..
            } => {
                if let Some(b) = base {
                    self.rewrite_expr(b)?;
                }
                for (_, v) in fields {
                    self.rewrite_expr(v)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::List(items, ty) => {
                for item in items {
                    self.rewrite_expr(item)?;
                }
                self.rewrite_ty(ty);
            }
            Expr::ListCons {
                head,
                tail,
                result_ty,
            } => {
                self.rewrite_expr(head)?;
                self.rewrite_expr(tail)?;
                self.rewrite_ty(result_ty);
            }
            Expr::Call {
                generic_args,
                args,
                result_ty,
                ..
            } => {
                for a in generic_args {
                    if let CoreGenericArg::Type(t) = a {
                        self.rewrite_ty(t);
                    }
                }
                for a in args {
                    self.rewrite_expr(a)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::MethodCall {
                base,
                args,
                result_ty,
                ..
            } => {
                self.rewrite_expr(base)?;
                for a in args {
                    self.rewrite_expr(a)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::Assert {
                cond,
                rest,
                result_ty,
            } => {
                self.rewrite_expr(cond)?;
                if let Some(r) = rest {
                    self.rewrite_expr(r)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::Let {
                ty,
                value,
                body,
                result_ty,
                ..
            } => {
                if let Some(ann) = ty
                    && !self.ty_params.is_empty()
                {
                    super::resolve::substitute(ann, self.ty_params, self.ty_args)
                        .map_err(|e| e.at(Span::default()))?;
                }
                self.rewrite_expr(value)?;
                self.rewrite_expr(body)?;
                self.rewrite_ty(result_ty);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                result_ty,
                ..
            } => {
                self.rewrite_expr(cond)?;
                self.rewrite_expr(then_br)?;
                self.rewrite_expr(else_br)?;
                self.rewrite_ty(result_ty);
            }
            Expr::Match {
                scrutinee,
                arms,
                result_ty,
                ..
            } => {
                self.rewrite_expr(scrutinee)?;
                for (_, arm_body) in arms {
                    self.rewrite_expr(arm_body)?;
                }
                self.rewrite_ty(result_ty);
            }
            Expr::TemporalMatch {
                trace,
                clauses,
                then_br,
                else_br,
                result_ty,
                ..
            } => {
                self.rewrite_expr(trace)?;
                for clause in clauses {
                    match clause {
                        QueryClause::Requires(e) | QueryClause::Let(_, e) => {
                            self.rewrite_expr(e)?;
                        }
                        QueryClause::RequiresForall { pred, .. } => {
                            self.rewrite_expr(pred)?;
                        }
                    }
                }
                self.rewrite_expr(then_br)?;
                self.rewrite_expr(else_br)?;
                self.rewrite_ty(result_ty);
            }
            Expr::Binary {
                lhs,
                rhs,
                result_ty,
                ..
            } => {
                self.rewrite_expr(lhs)?;
                self.rewrite_expr(rhs)?;
                self.rewrite_ty(result_ty);
            }
        }
        Ok(())
    }
}

/// Hoists every non-premise `law` of every `IfaceKind::Effect` implemented by stateless
/// `handler_machine` into standalone [`LawDecl`] obligations named via
/// [`effect_handler_law_name`].
///
/// Substitutes the effect's generic parameters with the handler's concrete type arguments and
/// rewrites every `Eff::op(args)` (and bare `op(args)` lowered as `QualTarget::Hook`) into direct
/// calls to the handler's synthesized `__tool__<M>__<op>(args)` function.
///
/// Returns pairs of `(canonical_effect_name, hoisted_law_decl)`. Does not modify World-1
/// [`z3_program`] semantics.
///
/// # Errors
///
/// Returns [`LangError`] if `handler_machine` is unknown/ambiguous, an implemented effect is
/// missing, generic argument arity mismatches, or type substitution fails.
#[expect(
    clippy::too_many_lines,
    reason = "validates handler eligibility, substitutes effect generics, and rewrites effect calls"
)]
pub fn hoist_effect_handler_laws(
    core: &CoreProgram,
    handler_machine: &str,
) -> Result<Vec<(String, LawDecl)>, LangError> {
    let m = resolve_handler_machine(core, handler_machine)?;
    if !m.generic_params.is_empty() {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: format!(
                "generic handler machine `{}` cannot hoist effect laws without concrete type arguments",
                m.name
            ),
        });
    }
    if !m.is_stateless() {
        return Ok(Vec::new());
    }
    let fn_names: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| f.origin == super::core_ir::FnOrigin::Synthesized)
        .map(|f| f.name.as_str())
        .collect();
    let mut synth_fns: BTreeMap<String, String> = BTreeMap::new();
    for r in &m.rules {
        if r.else_of.is_some() || r.is_autonomous() {
            continue;
        }
        let candidate = super::core_ir::synthesized_tool_fn_name(&m.name, &r.name);
        if fn_names.contains(candidate.as_str()) {
            synth_fns.insert(r.name.clone(), candidate);
        }
    }

    let implemented_effects: BTreeSet<String> = m
        .effect_ifaces(core)
        .filter_map(|iface_ty| match iface_ty {
            TypeExpr::Named(eff, _) => Some(eff.clone()),
            _ => None,
        })
        .collect();

    let mut out = Vec::new();
    for iface_ty in m.effect_ifaces(core) {
        let TypeExpr::Named(eff_name, args) = iface_ty else {
            continue;
        };
        let hook = core
            .hooks
            .iter()
            .find(|h| &h.name == eff_name && h.kind == super::core_ir::IfaceKind::Effect)
            .ok_or_else(|| LangError::Backend {
                backend: "z3-prove",
                detail: format!(
                    "machine `{}` implements unknown effect `{eff_name}`",
                    m.name
                ),
            })?;
        let params: Vec<String> = hook
            .generic_params
            .iter()
            .map(|g| g.name().to_owned())
            .collect();
        if params.len() != args.len() {
            return Err(LangError::Backend {
                backend: "z3-prove",
                detail: format!(
                    "machine `{}` implements effect `{eff_name}` with {} argument(s), expected {}",
                    m.name,
                    args.len(),
                    params.len()
                ),
            });
        }
        let core_ty_map: BTreeMap<String, CoreTy> = params
            .iter()
            .zip(args.iter())
            .map(|(p, a)| (p.clone(), type_expr_to_core_ty(a, core)))
            .collect();
        let rewriter = EffectLawRewriter {
            implemented_effects: &implemented_effects,
            synth_fns: &synth_fns,
            ty_params: &params,
            ty_args: args,
            core_ty_map: &core_ty_map,
        };
        for law in hook.laws.iter().filter(|l| !l.is_premise) {
            let mut hoisted = law.clone();
            hoisted.name = effect_handler_law_name(&hook.name, &m.name, &law.name);
            match &mut hoisted.body {
                LawBody::Expr(body)
                | LawBody::Steps { body, .. }
                | LawBody::Runs { body, .. } => {
                    rewriter.rewrite_expr(body)?;
                }
                LawBody::ForallVal { params: ps, body } => {
                    if !params.is_empty() {
                        for p in ps {
                            super::resolve::substitute(&mut p.ty, &params, args)
                                .map_err(|e| e.at(Span::default()))?;
                        }
                    }
                    rewriter.rewrite_expr(body)?;
                }
            }
            out.push((hook.name.clone(), hoisted));
        }
    }
    Ok(out)
}

/// Discharges every hoisted `effect` law of stateless `handler_machine` in `core` using live Z3.
///
/// Hoists each implemented `IfaceKind::Effect` non-premise law via [`hoist_effect_handler_laws`],
/// reseals a scratch program containing only those hoisted laws (plus existing premises), and
/// invokes [`prove_core_laws_with_z3`].
///
/// # Errors
///
/// Returns [`LangError`] on handler lookup failure, law hoisting error, scratch reseal failure,
/// or Z3 execution error.
pub fn prove_handler_effect_laws_with_z3(
    core: &CoreProgram,
    handler_machine: &str,
) -> Result<ProveReport, LangError> {
    let hoisted = hoist_effect_handler_laws(core, handler_machine)?;
    if hoisted.is_empty() {
        return Ok(ProveReport {
            total: 0,
            proved: 0,
            refuted: 0,
            unknown: 0,
            tool_errors: 0,
            cache_hits: 0,
            laws: Vec::new(),
            overlaps: Vec::new(),
            bounds_safe: 0,
            bounds_warnings: Vec::new(),
            unsupported_bounds: Vec::new(),
            non_vacuous: BTreeMap::new(),
        });
    }
    let hoisted_laws: Vec<LawDecl> = hoisted.into_iter().map(|(_, law)| law).collect();
    let scratch = reseal_scratch(core, |d| {
        d.laws.retain(|l| l.is_premise);
        d.laws.extend(hoisted_laws);
        for h in &mut d.hooks {
            h.laws.retain(|l| l.is_premise);
        }
        for a in &mut d.abis {
            a.laws.retain(|l| l.is_premise);
        }
        for g in &mut d.law_groups {
            g.laws.retain(|l| l.is_premise);
        }
    })?;
    prove_core_laws_with_z3(&scratch)
}

/// Every `premise` Z3 assumes and never discharges: top-level premises and effect premises
/// (named `<effect>::<premise>`). The full-program and sliced paths share this set.
#[must_use]
pub fn assumed_premises(core: &CoreProgram) -> BTreeSet<String> {
    core.laws
        .iter()
        .filter(|l| l.is_premise)
        .map(|l| l.name.clone())
        .chain(core.hooks.iter().flat_map(|h| {
            h.laws
                .iter()
                .filter(|l| l.is_premise)
                .map(|l| format!("{}::{}", h.name, l.name))
        }))
        .collect()
}

/// The `law_group` premises each obligation of `core` may rest on, keyed by SMT law name.
///
/// Admission is per law: law `L` gets the premises of every group it activates with
/// `using G@"v" except { .. }`, minus its own `except` list, whatever other laws activate.
#[must_use]
pub fn law_premise_admission(core: &CoreProgram) -> BTreeMap<String, Vec<String>> {
    let admitted = |law: &LawDecl| -> Vec<String> {
        let mut out = BTreeSet::new();
        for using in &law.using_groups {
            for group in core.law_groups.iter().filter(|g| g.name == using.group) {
                out.extend(
                    group
                        .laws
                        .iter()
                        .filter(|p| p.is_premise && !using.except.contains(&p.name))
                        .map(|p| law_group_member_name(&group.name, &p.name)),
                );
            }
        }
        out.into_iter().collect()
    };
    let top = core
        .laws
        .iter()
        .filter(|l| !l.is_premise)
        .map(|l| (l.name.clone(), admitted(l)));
    let members = core.law_groups.iter().flat_map(|g| {
        g.laws
            .iter()
            .filter(|l| !l.is_premise)
            .map(|l| (law_group_member_name(&g.name, &l.name), admitted(l)))
    });
    let hooks = core.hooks.iter().flat_map(|h| {
        h.laws
            .iter()
            .filter(|l| !l.is_premise)
            .map(|l| (format!("{}::{}", h.name, l.name), admitted(l)))
    });
    top.chain(members).chain(hooks).collect()
}

/// What a [`SliceProfile::Z3`] slice lets into Z3: laws and hooks outside the slice, and
/// `law_group` members dropped by `using .. except { .. }`, never reach the solver.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Z3SliceAdmission {
    /// Slice roots (`"<namespace>:<name>"`).
    pub roots: Vec<String>,
    /// SMT laws discharged by Z3.
    pub admitted_laws: Vec<String>,
    /// `premise`s in the slice: assumed, never discharged.
    pub assumed_premises: Vec<String>,
    /// Hooks in the slice.
    pub admitted_hooks: Vec<String>,
    /// Kept members of every activated `law_group`.
    pub law_group_members: BTreeMap<String, Vec<String>>,
    /// Members dropped by `using .. except { .. }` from activated groups.
    pub excluded_members: BTreeMap<String, Vec<String>>,
    /// Laws of the full program that the slice shakes out.
    pub shaken_laws: Vec<String>,
    /// Hooks of the full program that the slice shakes out.
    pub shaken_hooks: Vec<String>,
    /// `law_group` premises each admitted law may rest on (see [`law_premise_admission`]).
    pub premises_by_law: BTreeMap<String, Vec<String>>,
}

/// Tree-shakes `core` to the Z3 profile of `roots` and reports what is admitted.
///
/// # Errors
///
/// Returns [`LangError`] when `roots` is empty or the slice fails to reseal.
pub fn z3_slice(
    core: &CoreProgram,
    roots: &[DeclKey],
) -> Result<(CoreProgram, Z3SliceAdmission), LangError> {
    if roots.is_empty() {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: "a Z3 slice needs at least one root".into(),
        });
    }
    let sliced = core.try_slice(roots, SliceProfile::Z3)?;
    let names = |p: &CoreProgram| -> BTreeSet<String> {
        lower_smt_plan(p).laws.into_iter().map(|l| l.name).collect()
    };
    let hooks = |p: &CoreProgram| -> BTreeSet<String> {
        p.hooks.iter().map(|h| h.name.clone()).collect()
    };
    let shaken_laws = names(core).difference(&names(&sliced)).cloned().collect();
    let kept_hooks = hooks(&sliced);
    let mut law_group_members = BTreeMap::new();
    let mut excluded_members = BTreeMap::new();
    for g in &sliced.law_groups {
        let kept: Vec<String> = g.laws.iter().map(|l| l.name.clone()).collect();
        let dropped: Vec<String> = core
            .law_groups
            .iter()
            .find(|full| full.name == g.name)
            .into_iter()
            .flat_map(|full| &full.laws)
            .filter(|l| !kept.contains(&l.name))
            .map(|l| l.name.clone())
            .collect();
        if !dropped.is_empty() {
            excluded_members.insert(g.name.clone(), dropped);
        }
        law_group_members.insert(g.name.clone(), kept);
    }
    let sliced = z3_program(&sliced)?.into_owned();
    let kept_laws = names(&sliced);
    let assumed = assumed_premises(&sliced);
    let premises_by_law = law_premise_admission(&sliced)
        .into_iter()
        .filter(|(law, _)| kept_laws.contains(law))
        .collect();
    let admission = Z3SliceAdmission {
        roots: roots.iter().map(|k| format!("{:?}:{}", k.0, k.1)).collect(),
        admitted_laws: kept_laws
            .iter()
            .filter(|l| !assumed.contains(*l))
            .cloned()
            .collect(),
        assumed_premises: assumed.into_iter().collect(),
        admitted_hooks: kept_hooks.iter().cloned().collect(),
        law_group_members,
        excluded_members,
        shaken_laws,
        shaken_hooks: hooks(core).difference(&kept_hooks).cloned().collect(),
        premises_by_law,
    };
    Ok((sliced, admission))
}

/// Discharges only the laws a [`SliceProfile::Z3`] slice of `roots` admits (see [`z3_slice`]);
/// `premise`s in the slice are assumed and never sent to Z3.
///
/// # Errors
///
/// Returns [`LangError`] for an empty root set, a reseal failure, or a `z3` spawn failure.
pub fn prove_slice_with_z3(
    core: &CoreProgram,
    roots: &[DeclKey],
) -> Result<(ProveReport, Z3SliceAdmission), LangError> {
    let (sliced, admission) = z3_slice(core, roots)?;
    let assumed = admission.assumed_premises.iter().cloned().collect();
    let report = prove_core_laws_impl(&sliced, None, None, &assumed)?;
    Ok((report, admission))
}

/// Cached [`prove_slice_with_z3`]; cache keys bind the sliced program's digests.
///
/// # Errors
///
/// Returns [`LangError`] for an empty root set, a reseal failure, or a `z3` spawn failure.
pub fn prove_slice_with_z3_cached(
    core: &CoreProgram,
    roots: &[DeclKey],
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
) -> Result<(ProveReport, Z3SliceAdmission), LangError> {
    let (sliced, admission) = z3_slice(core, roots)?;
    let assumed = admission.assumed_premises.iter().cloned().collect();
    let mut effective_tc = toolchain.clone();
    effective_tc.z3_version =
        kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
    let report = prove_core_laws_impl(&sliced, Some(cache), Some(&effective_tc), &assumed)?;
    Ok((report, admission))
}

/// Cache context shared by every obligation of one `prove_core_laws_impl` batch.
struct ProveCache<'a> {
    cache: &'a dyn ArtifactCache,
    toolchain: &'a ToolchainId,
    table: CoreDigestTable,
    z3_identity: Vec<u8>,
}

fn resolved_z3_identity() -> Vec<u8> {
    kayo_process::tools::resolved_z3()
        .map_or_else(|| b"z3:none".to_vec(), kayo_process::tools::ResolvedZ3::identity_bytes)
}

/// Default bounded Z3 `rlimit` used for ad-hoc `try_law` probes.
pub const TRY_LAW_DEFAULT_RLIMIT: u32 = 500_000;

/// Maximum bounded Z3 `rlimit` accepted by ad-hoc `try_law` probes and `warm_prove_laws`.
pub const TRY_LAW_MAX_RLIMIT: u32 = 5_000_000;

/// Pure CAS-read-only lookup of cached Z3 law verdicts for `core`.
///
/// Never spawns a Z3 solver process; laws absent from `cache`—or whose non-vacuity obligations
/// are missing from `cache`—are omitted from the returned map so overlays never display a vacuous
/// law as [`LawProofStatus::Proved`].
#[must_use]
pub fn lookup_cached_law_verdicts(
    core: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
) -> BTreeMap<String, LawProofEntry> {
    let Ok(program) = z3_program(core) else {
        return BTreeMap::new();
    };
    let mut effective_tc = toolchain.clone();
    effective_tc.z3_version =
        kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
    let ctx = ProveCache {
        cache,
        toolchain: &effective_tc,
        table: program.digest_table(),
        z3_identity: resolved_z3_identity(),
    };
    let assumed = assumed_premises(&program);
    let smt_plan = lower_smt_plan(&program);
    let non_vacuity = lookup_cached_non_vacuity(&ctx, &program, &assumed);
    let mut out = BTreeMap::new();
    for law in smt_plan.laws.iter().filter(|l| !assumed.contains(&l.name)) {
        let key = z3_law_cache_key(&ctx, law);
        let Ok(Some(mut entry)) = lookup_cached_law_verdict(cache, &key) else {
            continue;
        };
        if let Some(cached_nv) = non_vacuity.get(&law.name) {
            let Some(verdict) = cached_nv else {
                // Non-vacuity obligation missing from CAS: fail closed by omitting this law.
                continue;
            };
            fold_non_vacuity_entry(&mut entry, verdict);
        }
        out.insert(entry.name.clone(), entry);
    }
    out
}

#[derive(Clone)]
enum CachedMutant {
    NotLowered,
    Missing,
    Verdict(NonVacuity),
}

fn cached_premise_verdict(ctx: &ProveCache<'_>, law: &Law, i: usize) -> Option<NonVacuity> {
    let Some(cases) = &law.cases else {
        return Some(NonVacuity::Unverified(format!(
            "vacuity mutant #{i} is outside the typed SMT fragment"
        )));
    };
    let mut missing = false;
    for (_, query) in cases {
        let raw = query.script();
        let script = deterministic_script(&raw);
        let key = z3_query_cache_key(ctx, Z3ObligationClass::Overlap, &script);
        match lookup_cached_outcome(ctx.cache, &key) {
            Some(Z3Outcome::Sat(_)) => return Some(NonVacuity::Witnessed),
            Some(Z3Outcome::Unsat) => {}
            Some(Z3Outcome::Unknown(msg) | Z3Outcome::ToolError(msg)) => {
                return Some(NonVacuity::Unverified(format!("vacuity mutant #{i}: {msg}")));
            }
            None => missing = true,
        }
    }
    if missing {
        None
    } else {
        Some(NonVacuity::Vacuous(i))
    }
}

/// Pure CAS-read-only non-vacuity lookup for laws with vacuity obligations.
///
/// Maps each law that needs non-vacuity to `Some(verdict)` when every mutant was settled from
/// CAS (or static analysis), or `None` when a mutant query is missing from CAS.
fn lookup_cached_non_vacuity(
    ctx: &ProveCache<'_>,
    core: &CoreProgram,
    assumed: &BTreeSet<String>,
) -> BTreeMap<String, Option<NonVacuity>> {
    let core_plan = lower_smt_plan(core);
    let WitnessPlan {
        synthetic,
        owners,
        counts,
        settled,
    } = WitnessPlan::new(core, &core_plan.laws, assumed);
    let mut out: BTreeMap<String, Option<NonVacuity>> = settled
        .into_iter()
        .map(|(name, v)| (name, Some(v)))
        .collect();
    if synthetic.is_empty() {
        return out;
    }
    let program = match reseal_scratch(core, |d| d.laws.extend(synthetic)) {
        Ok(program) => program,
        Err(e) => {
            for name in counts.into_keys() {
                out.insert(
                    name,
                    Some(NonVacuity::Unverified(format!(
                        "vacuity mutants do not lower: {e}"
                    ))),
                );
            }
            return out;
        }
    };
    let mut premises: BTreeMap<String, Vec<CachedMutant>> = counts
        .iter()
        .map(|(name, n)| (name.clone(), vec![CachedMutant::NotLowered; *n]))
        .collect();
    let program_plan = lower_smt_plan(&program);
    for law in &program_plan.laws {
        if let Some((owner, i)) = owners.get(&law.name)
            && let Some(slot) = premises.get_mut(owner).and_then(|v| v.get_mut(*i))
        {
            *slot = match cached_premise_verdict(ctx, law, *i) {
                Some(verdict) => CachedMutant::Verdict(verdict),
                None => CachedMutant::Missing,
            };
        }
    }
    for (name, mutants) in premises {
        if let Some(vacuous) = mutants.iter().find_map(|m| match m {
            CachedMutant::Verdict(v @ NonVacuity::Vacuous(_)) => Some(v.clone()),
            _ => None,
        }) {
            out.insert(name, Some(vacuous));
            continue;
        }
        if mutants.iter().any(|m| matches!(m, CachedMutant::Missing)) {
            out.insert(name, None);
            continue;
        }
        let settled_mutants: Vec<Option<NonVacuity>> = mutants
            .into_iter()
            .map(|m| match m {
                CachedMutant::Verdict(v) => Some(v),
                CachedMutant::NotLowered | CachedMutant::Missing => None,
            })
            .collect();
        out.insert(name, Some(law_non_vacuity(settled_mutants)));
    }
    out
}

/// Discharges every `law` in `core` using live `z3` under an optional bounded `rlimit` override,
/// optionally reading and persisting decided verdicts in `cache`.
///
/// When `rlimit` is `None` (or equals [`Z3_DEFAULT_RLIMIT`]), this matches
/// [`prove_core_laws_with_z3_cached`] / [`prove_core_laws_with_z3`] and shares the exact same CAS
/// keys.
///
/// # Errors
///
/// Returns [`LangError`] if `core` is unsealed or `z3` fails to spawn.
pub fn prove_core_laws_with_z3_rlimit(
    core: &CoreProgram,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    rlimit: Option<u32>,
) -> Result<ProveReport, LangError> {
    let custom_rlimit = rlimit
        .map(|limit| u64::from(limit.clamp(1, TRY_LAW_MAX_RLIMIT)))
        .filter(|&limit| limit != Z3_DEFAULT_RLIMIT);
    if custom_rlimit.is_none() {
        return match (cache, toolchain) {
            (Some(c), Some(tc)) => prove_core_laws_with_z3_cached(core, c, tc),
            _ => prove_core_laws_with_z3(core),
        };
    }
    let effective_tc = toolchain.map(|tc| {
        let mut copy = tc.clone();
        copy.z3_version =
            kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
        copy
    });
    let program = z3_program(core)?;
    let assumed = assumed_premises(&program);
    prove_core_laws_impl_rlimit(
        &program,
        cache,
        effective_tc.as_ref(),
        &assumed,
        custom_rlimit,
    )
}

fn prove_core_laws_impl(
    core: &CoreProgram,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    assumed: &BTreeSet<String>,
) -> Result<ProveReport, LangError> {
    prove_core_laws_impl_rlimit(core, cache, toolchain, assumed, None)
}

fn prove_core_laws_impl_rlimit(
    core: &CoreProgram,
    cache: Option<&dyn ArtifactCache>,
    toolchain: Option<&ToolchainId>,
    assumed: &BTreeSet<String>,
    rlimit: Option<u64>,
) -> Result<ProveReport, LangError> {
    if core.semantic_digest != core.compute_world1_digest() {
        return Err(LangError::Backend {
            backend: "z3-prove",
            detail: "unsealed program changed after type checking".into(),
        });
    }
    let ctx = match (cache, toolchain) {
        (Some(cache), Some(toolchain)) => Some(ProveCache {
            cache,
            toolchain,
            table: core.digest_table(),
            z3_identity: resolved_z3_identity(),
        }),
        _ => None,
    };
    let mut session = Z3Session::new();
    prove_with_session(core, ctx.as_ref(), &mut session, assumed, rlimit)
}

/// Discharges every SMT law of `core` except the `assumed` premises, which are never sent to Z3.
fn prove_with_session(
    core: &CoreProgram,
    ctx: Option<&ProveCache<'_>>,
    session: &mut Z3Session,
    assumed: &BTreeSet<String>,
    rlimit: Option<u64>,
) -> Result<ProveReport, LangError> {
    let effective_rlimit = rlimit.unwrap_or(Z3_DEFAULT_RLIMIT);
    let smt = lower_smt_plan(core);
    let mut report = ProveReport {
        total: smt
            .laws
            .iter()
            .filter(|l| !assumed.contains(&l.name))
            .count(),
        proved: 0,
        refuted: 0,
        unknown: 0,
        tool_errors: 0,
        cache_hits: 0,
        laws: vec![],
        overlaps: vec![],
        bounds_safe: 0,
        bounds_warnings: vec![],
        unsupported_bounds: smt.unsupported_bounds.clone(),
        non_vacuous: BTreeMap::new(),
    };

    for law in smt.laws.iter().filter(|l| !assumed.contains(&l.name)) {
        let cache_key = ctx.map(|c| z3_law_cache_key_with_rlimit(c, law, effective_rlimit));

        let (entry, hit) = if let (Some(c), Some(key)) = (ctx, cache_key.as_ref())
            && let Ok(Some(cached)) = lookup_cached_law_verdict(c.cache, key)
        {
            (cached, true)
        } else {
            let (computed, _) = discharge_detailed(session, core, law, rlimit)?;
            if let (Some(c), Some(key)) = (ctx, cache_key.as_ref()) {
                let _ = store_cached_law_verdict(c.cache, key, &computed);
            }
            (computed, false)
        };

        if hit {
            report.cache_hits += 1;
        }
        match entry.status {
            LawProofStatus::Proved => report.proved += 1,
            LawProofStatus::Refuted => report.refuted += 1,
            LawProofStatus::Unknown => report.unknown += 1,
            LawProofStatus::ToolError | LawProofStatus::SoundnessFault => report.tool_errors += 1,
        }
        report.laws.push(entry);
    }
    let verdicts = non_vacuity_with_rlimit(session, ctx, core, assumed, rlimit)?;
    report.fold_non_vacuity(&verdicts);

    for pair in &smt.pairs {
        let (status, detail) = if pair.syntactic_disjoint {
            (
                OverlapZ3Status::Disjoint,
                "syntactic guard contradiction".into(),
            )
        } else if let Some(query) = &pair.query {
            let (outcome, hit) =
                cached_query(session, ctx, Z3ObligationClass::Overlap, &query.script())?;
            report.cache_hits += usize::from(hit);
            match outcome {
                Z3Outcome::Unsat => (
                    OverlapZ3Status::Disjoint,
                    "Z3 proved guards mutually unsatisfiable".into(),
                ),
                Z3Outcome::Sat(_) if pair.abstracted => (
                    OverlapZ3Status::Unknown,
                    "inconclusive pure-function UF model".into(),
                ),
                Z3Outcome::Sat(model) => (
                    OverlapZ3Status::Overlapping,
                    format!("overlap witness: {model}"),
                ),
                Z3Outcome::Unknown(msg) => (OverlapZ3Status::Unknown, msg),
                Z3Outcome::ToolError(msg) => {
                    report.tool_errors += 1;
                    (OverlapZ3Status::Unknown, format!("tool error ({msg})"))
                }
            }
        } else {
            (OverlapZ3Status::Unknown, "rule outside SMT fragment".into())
        };
        report.overlaps.push(OverlapProofEntry {
            machine: pair.machine.clone(),
            rule_a: pair.a.clone(),
            rule_b: pair.b.clone(),
            status,
            detail: Some(detail),
        });
    }

    for (location, query) in &smt.bounds {
        for (op, smt) in query.bounds() {
            let (outcome, hit) = cached_query(session, ctx, Z3ObligationClass::Bound, &smt)?;
            report.cache_hits += usize::from(hit);
            report.record_bound(location, op, outcome);
        }
    }
    Ok(report)
}

/// Decided Z3 outcome persisted for overlap and bounds obligations. `unknown` and tool errors have
/// no representation, so they cannot be persisted.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
enum CachedZ3Outcome {
    Unsat,
    Sat { model: String },
}

impl CachedZ3Outcome {
    fn from_outcome(outcome: &Z3Outcome) -> Option<Self> {
        match outcome {
            Z3Outcome::Unsat => Some(Self::Unsat),
            Z3Outcome::Sat(model) => Some(Self::Sat {
                model: model.clone(),
            }),
            Z3Outcome::Unknown(_) | Z3Outcome::ToolError(_) => None,
        }
    }

    fn into_outcome(self) -> Z3Outcome {
        match self {
            Self::Unsat => Z3Outcome::Unsat,
            Self::Sat { model } => Z3Outcome::Sat(model),
        }
    }

    const fn artifact_kind(&self) -> CacheArtifactKind {
        match self {
            Self::Unsat => CacheArtifactKind::Z3Proof,
            Self::Sat { .. } => CacheArtifactKind::Z3Refutation,
        }
    }
}

/// Framing tag of [`query_frame`]: `(reset)`, the whole deterministic script, `(check-sat)`.
/// An incremental `push`/`pop` submission must use a different tag.
const Z3_RESET_FRAMING: &[u8] = b"kayo-z3-frame:reset-script-check-sat:v1";

/// Splits `script` before its final top-level `(assert`, the goal checked under the prefix.
/// A script without one is all prefix.
/// `prefix ‖ goal == script` always holds.
fn split_goal(script: &str) -> (&str, &str) {
    let mut goal_at = None;
    let mut offset = 0;
    for line in script.split_inclusive('\n') {
        if line.starts_with("(assert") {
            goal_at = Some(offset);
        }
        offset += line.len();
    }
    goal_at.map_or((script, ""), |at| script.split_at(at))
}

/// Length-framed BLAKE3 digest of one SMT script part under a domain tag.
fn smt_part_digest(domain: &[u8], text: &str) -> kayo_kore::ContentDigest {
    let mut h = blake3::Hasher::new();
    h.update(domain);
    h.update(&(text.len() as u64).to_le_bytes());
    h.update(text.as_bytes());
    kayo_kore::ContentDigest::from_bytes(*h.finalize().as_bytes())
}

fn z3_query_cache_key(ctx: &ProveCache<'_>, class: Z3ObligationClass, script: &str) -> CacheKey {
    let (prefix, goal) = split_goal(script);
    Z3QueryOutcomeKey {
        class,
        encoding_version: Z3_ENC_VERSION,
        resource_limit: Z3_DEFAULT_RLIMIT,
        z3_identity: &ctx.z3_identity,
        prefix_digest: smt_part_digest(b"kayo-z3-prefix\0", prefix),
        goal_digest: smt_part_digest(b"kayo-z3-goal\0", goal),
        framing_tag: Z3_RESET_FRAMING,
    }
    .to_cache_key(ctx.toolchain.clone())
}

fn lookup_cached_outcome(cache: &dyn ArtifactCache, key: &CacheKey) -> Option<Z3Outcome> {
    let digest = cache.get_ref(Z3_QUERY_REF_NAMESPACE, key).ok()??;
    let blob = cache.get_blob(&digest).ok()??;
    if blob.schema != Z3_QUERY_SCHEMA {
        return None;
    }
    let cached: CachedZ3Outcome = serde_json::from_slice(&blob.payload).ok()?;
    (cached.artifact_kind() == blob.kind).then(|| cached.into_outcome())
}

fn store_cached_outcome(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
    outcome: &Z3Outcome,
) -> Result<(), super::cache::CacheError> {
    let Some(cached) = CachedZ3Outcome::from_outcome(outcome) else {
        return Ok(());
    };
    let payload = serde_json::to_vec(&cached)
        .map_err(|e| super::cache::CacheError::Serialization(e.to_string()))?;
    let lease = cache.acquire_lease(Z3_QUERY_REF_NAMESPACE)?;
    let digest = cache.put_blob(cached.artifact_kind(), Z3_QUERY_SCHEMA, &[], &payload)?;
    cache.put_ref(Z3_QUERY_REF_NAMESPACE, key, digest)?;
    drop(lease);
    Ok(())
}

/// Runs `smt` in `session`, serving and persisting decided outcomes through `ctx`. Returns the
/// outcome and whether it was a cache hit.
fn cached_query(
    session: &mut Z3Session,
    ctx: Option<&ProveCache<'_>>,
    class: Z3ObligationClass,
    smt: &str,
) -> Result<(Z3Outcome, bool), LangError> {
    let script = deterministic_script(smt);
    let Some(ctx) = ctx else {
        return Ok((session.query(&script)?, false));
    };
    let key = z3_query_cache_key(ctx, class, &script);
    if let Some(outcome) = lookup_cached_outcome(ctx.cache, &key) {
        return Ok((outcome, true));
    }
    let outcome = session.query(&script)?;
    let _ = store_cached_outcome(ctx.cache, &key, &outcome);
    Ok((outcome, false))
}

fn z3_law_cache_key(ctx: &ProveCache<'_>, law: &Law) -> CacheKey {
    z3_law_cache_key_with_rlimit(ctx, law, Z3_DEFAULT_RLIMIT)
}

fn z3_law_cache_key_with_rlimit(ctx: &ProveCache<'_>, law: &Law, rlimit: u64) -> CacheKey {
    let custom = (rlimit != Z3_DEFAULT_RLIMIT).then_some(rlimit);
    let deterministic = |script: String| apply_rlimit(&script, custom).into_owned();
    let cases: Vec<Z3LawCaseScripts> = law
        .cases
        .as_ref()
        .map(|cs| {
            cs.iter()
                .map(|(name, query)| Z3LawCaseScripts {
                    name: name.clone(),
                    intermediate_safety: query.intermediate_safety().map(deterministic),
                    script: deterministic(query.script()),
                    premises_only: query.premises_only_script().map(deterministic),
                })
                .collect()
        })
        .unwrap_or_default();
    Z3LawVerdictKey {
        encoding_version: Z3_ENC_VERSION,
        resource_limit: rlimit,
        z3_identity: &ctx.z3_identity,
        law: &law.name,
        law_digest: ctx
            .table
            .defs
            .get(&(DeclNamespace::Law, law.name.clone()))
            .map(|d| d.transitive),
        cases: &cases,
    }
    .to_cache_key(ctx.toolchain.clone())
}

fn lookup_cached_law_verdict(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
) -> Result<Option<LawProofEntry>, super::cache::CacheError> {
    let Some(digest) = cache.get_ref(Z3_VERDICT_REF_NAMESPACE, key)? else {
        return Ok(None);
    };
    let Some(blob) = cache.get_blob(&digest)? else {
        return Ok(None);
    };
    if blob.schema != Z3_VERDICT_SCHEMA
        || !matches!(
            blob.kind,
            CacheArtifactKind::Z3Proof | CacheArtifactKind::Z3Refutation
        )
    {
        return Ok(None);
    }
    let entry: LawProofEntry = serde_json::from_slice(&blob.payload)
        .map_err(|e| super::cache::CacheError::Serialization(e.to_string()))?;
    if matches!(
        entry.status,
        LawProofStatus::Proved | LawProofStatus::Refuted
    ) {
        Ok(Some(entry))
    } else {
        Ok(None)
    }
}

fn store_cached_law_verdict(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
    entry: &LawProofEntry,
) -> Result<(), super::cache::CacheError> {
    let kind = match entry.status {
        LawProofStatus::Proved => CacheArtifactKind::Z3Proof,
        LawProofStatus::Refuted => CacheArtifactKind::Z3Refutation,
        LawProofStatus::Unknown
        | LawProofStatus::ToolError
        | LawProofStatus::SoundnessFault => return Ok(()),
    };
    let payload = serde_json::to_vec(entry)
        .map_err(|e| super::cache::CacheError::Serialization(e.to_string()))?;
    let lease = cache.acquire_lease(Z3_VERDICT_REF_NAMESPACE)?;
    let digest = cache.put_blob(kind, Z3_VERDICT_SCHEMA, &[], &payload)?;
    cache.put_ref(Z3_VERDICT_REF_NAMESPACE, key, digest)?;
    drop(lease);
    Ok(())
}

#[cfg(test)]
fn discharge(
    session: &mut Z3Session,
    core: &CoreProgram,
    law: &Law,
) -> Result<LawProofEntry, LangError> {
    discharge_detailed(session, core, law, None).map(|(entry, _)| entry)
}

fn check_case_premises_vacuous(
    session: &mut Z3Session,
    name: &str,
    query: &super::smt_ir::Query,
    prem_script: &str,
    rlimit: Option<u64>,
    dead_rule_names: &mut Vec<String>,
) -> Result<Result<bool, (LawProofStatus, String)>, LangError> {
    let prem_bounded = apply_rlimit(prem_script, rlimit);
    match session.query(&prem_bounded)? {
        Z3Outcome::Unsat => {
            if !name.is_empty()
                && let Some(rule_only) = query.rule_guards_only_script()
            {
                if rule_only == prem_script {
                    dead_rule_names.push(name.to_owned());
                } else {
                    let rule_bounded = apply_rlimit(&rule_only, rlimit);
                    match session.query(&rule_bounded)? {
                        Z3Outcome::Unsat => dead_rule_names.push(name.to_owned()),
                        Z3Outcome::Sat(_) | Z3Outcome::Unknown(_) => {}
                        Z3Outcome::ToolError(msg) => {
                            return Ok(Err((LawProofStatus::ToolError, msg)));
                        }
                    }
                }
            }
            Ok(Ok(true))
        }
        Z3Outcome::Sat(_) => Ok(Ok(false)),
        Z3Outcome::Unknown(msg) => Ok(Err((
            LawProofStatus::Unknown,
            format!("vacuity check inconclusive: {msg}"),
        ))),
        Z3Outcome::ToolError(msg) => Ok(Err((LawProofStatus::ToolError, msg))),
    }
}

fn confirm_sat_counterexample(
    core: &CoreProgram,
    law_name: &str,
    case_name: &str,
    query: &super::smt_ir::Query,
    model: &str,
) -> (LawProofStatus, String, Option<String>) {
    let input_names = query.input_names();
    let replay = replay_counterexample_in_core_eval(core, law_name, &input_names, model);
    let (status, label, witness) = match &replay {
        ReplayOutcome::ConfirmedFalse
        | ReplayOutcome::ConfirmedRefused(_)
        | ReplayOutcome::MachineStep => (
            LawProofStatus::Refuted,
            "counterexample",
            Some(format_concrete_counterexample(
                core,
                law_name,
                &input_names,
                model,
            )),
        ),
        ReplayOutcome::SpuriousTrue | ReplayOutcome::Unavailable(_) => {
            (LawProofStatus::Unknown, "unconfirmed model", None)
        }
        ReplayOutcome::SoundnessFault(_) => {
            (LawProofStatus::SoundnessFault, "faulting model", None)
        }
    };
    let instance = open_instance(core, law_name, &input_names, model);
    (
        status,
        format!("{case_name} {label}{instance}: {model} [{replay}]"),
        witness,
    )
}

fn discharge_detailed(
    session: &mut Z3Session,
    core: &CoreProgram,
    law: &Law,
    rlimit: Option<u64>,
) -> Result<(LawProofEntry, Option<String>), LangError> {
    let entry = |status, detail, witness| {
        Ok((
            LawProofEntry {
                name: law.name.clone(),
                status,
                detail,
            },
            witness,
        ))
    };
    let Some(cases) = &law.cases else {
        return entry(
            LawProofStatus::Unknown,
            Some("outside typed SMT fragment".into()),
            None,
        );
    };
    let mut vacuity_checked = 0_usize;
    let mut vacuous_cases = 0_usize;
    let mut dead_rule_names: Vec<String> = Vec::new();
    for (name, query) in cases {
        if let Some(check) = query.intermediate_safety() {
            let script = apply_rlimit(&check, rlimit);
            match session.query(&script)? {
                Z3Outcome::Unsat => {}
                Z3Outcome::ToolError(msg) => {
                    return entry(LawProofStatus::ToolError, Some(msg), None);
                }
                Z3Outcome::Sat(_) | Z3Outcome::Unknown(_) => {
                    return entry(
                        LawProofStatus::Unknown,
                        Some(format!("{name} may refuse before writing its result")),
                        None,
                    );
                }
            }
        }
        let main_script = query.script();
        let main_script = apply_rlimit(&main_script, rlimit);
        match session.query(&main_script)? {
            Z3Outcome::Unsat => {
                if let Some(prem_script) = query.premises_only_script() {
                    vacuity_checked += 1;
                    match check_case_premises_vacuous(
                        session,
                        name,
                        query,
                        &prem_script,
                        rlimit,
                        &mut dead_rule_names,
                    )? {
                        Ok(is_vacuous) => vacuous_cases += usize::from(is_vacuous),
                        Err((status, msg)) => return entry(status, Some(msg), None),
                    }
                }
            }
            Z3Outcome::Sat(model) => {
                let (status, detail, witness) =
                    confirm_sat_counterexample(core, &law.name, name, query, &model);
                return entry(status, Some(detail), witness);
            }
            Z3Outcome::Unknown(msg) => return entry(LawProofStatus::Unknown, Some(msg), None),
            Z3Outcome::ToolError(msg) => return entry(LawProofStatus::ToolError, Some(msg), None),
        }
    }
    if !cases.is_empty() && vacuity_checked == cases.len() && vacuous_cases == cases.len() {
        return entry(
            LawProofStatus::Refuted,
            Some("vacuous law: premises are unsatisfiable across all cases".into()),
            None,
        );
    }
    let dead_rule_note = (!dead_rule_names.is_empty()).then(|| {
        format!("dead rule case(s): {}", dead_rule_names.join(", "))
    });
    entry(LawProofStatus::Proved, dead_rule_note, None)
}

fn format_concrete_counterexample(
    core: &CoreProgram,
    law_name: &str,
    input_names: &[String],
    model: &str,
) -> String {
    let values = parse_z3_model(model);
    if let Some(law_decl) = smt_law_decl(core, law_name)
        && let LawBody::ForallVal { params, .. } = &law_decl.body
    {
        let mut bindings = Vec::new();
        for (idx, param) in params.iter().enumerate() {
            if let Some(var) = input_names.get(idx)
                && let Some(raw) = values.get(var)
            {
                let display = if matches!(param.ty, TypeExpr::Bool) {
                    match raw.as_str() {
                        "1" | "true" => "true",
                        "0" | "false" => "false",
                        other => other,
                    }
                } else {
                    raw.as_str()
                };
                bindings.push(format!("{} = {display}", param.name));
            }
        }
        if !bindings.is_empty() {
            return bindings.join(", ");
        }
    }
    let trimmed = model.trim();
    if trimmed.is_empty() || trimmed == "()" {
        "law evaluated to false".to_owned()
    } else {
        trimmed.to_owned()
    }
}

/// Non-vacuity verdict of one law.
#[derive(Debug, Clone, PartialEq, Eq)]
enum NonVacuity {
    /// Z3 falsified every vacuity mutant (or there is none), see [`Mutants`].
    Witnessed,
    /// The vacuity mutant with this zero-based index is valid.
    Vacuous(usize),
    /// Some mutant is undecided, was not lowered, or the law body is outside [`Mutants`].
    Unverified(String),
}

/// Bound on nested function inlining while collecting vacuity mutants.
const MUTANT_INLINE_DEPTH: usize = 8;

/// First binder id of the fresh `let`s that pass inlined call arguments.
const MUTANT_FRESH_BASE: u32 = 1 << 30;

fn bool_lit(b: bool) -> Expr {
    Expr::Bool(b, CoreTy::Bool)
}

fn is_bool(ty: &CoreTy) -> bool {
    matches!(ty, CoreTy::Bool)
}

/// Visits the direct subexpressions of `e`; `false` when `e` embeds expressions this walker does
/// not traverse (handle arms, hook bindings, temporal clauses).
#[expect(clippy::too_many_lines, reason = "one arm per Core expression form")]
fn core_children(e: &Expr, f: &mut dyn FnMut(&Expr)) -> bool {
    match e {
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::Var(..)
        | Expr::Const(..)
        | Expr::ConstParam { .. }
        | Expr::None(_) => {}
        Expr::Coerce { value, .. } => f(value),
        Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Try(x, _, _)
        | Expr::Unary { expr: x, .. }
        | Expr::Field { base: x, .. }
        | Expr::IsPat { expr: x, .. } => f(x),
        Expr::Tuple(a, b, _) => {
            f(a);
            f(b);
        }
        Expr::ListCons { head, tail, .. } => {
            f(head);
            f(tail);
        }
        Expr::Binary { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        Expr::Quantifier { pred, .. } => f(pred),
        Expr::ListFold {
            list, init, body, ..
        } => {
            f(list);
            f(init);
            f(body);
        }
        Expr::List(xs, _) => xs.iter().for_each(f),
        Expr::Call { args, .. } => args.iter().for_each(f),
        Expr::QualCall { args, .. } => args.iter().flatten().for_each(f),
        Expr::MethodCall { base, args, .. } => {
            f(base);
            args.iter().for_each(f);
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, x) in fields {
                f(x);
            }
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                f(b);
            }
            for (_, x) in fields {
                f(x);
            }
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            return hook_binds.is_empty();
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            return handle_arms.is_empty() && hook_binds.is_empty();
        }
        Expr::Assert { cond, rest, .. } => {
            f(cond);
            if let Some(r) = rest {
                f(r);
            }
        }
        Expr::Let { value, body, .. } => {
            f(value);
            f(body);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            f(scrutinee);
            for (_, x) in arms {
                f(x);
            }
        }
        Expr::TemporalMatch { .. } => return false,
    }
    true
}

/// Whether pattern `p` may bind a variable.
fn pat_binds(p: &Pat) -> bool {
    match p {
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::EqVar(_)
        | Pat::None
        | Pat::ListEmpty => false,
        Pat::Some(x) | Pat::Ok(x) | Pat::Err(x) | Pat::ListSingle(x) => pat_binds(x),
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            pat_binds(a) || pat_binds(b)
        }
        Pat::Ctor { args, .. } => args.iter().any(pat_binds),
        _ => true,
    }
}

/// Polarity of a formula occurrence: under an even or odd number of negations, or both.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Pol {
    Pos,
    Neg,
    Both,
}

impl Pol {
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
            Self::Both => Self::Both,
        }
    }
}

/// One vacuity mutant: the law body with one literal occurrence replaced, once per replacement
/// constant (two for an occurrence of both polarities). The law is vacuous in the occurrence
/// when the conjunction of the alternatives is valid.
type Mutant = Vec<Expr>;

fn rebuild(muts: Vec<Mutant>, f: impl Fn(Expr) -> Expr) -> Vec<Mutant> {
    muts.into_iter()
        .map(|alts| alts.into_iter().map(&f).collect())
        .collect()
}

/// Position of a formula occurrence.
#[derive(Debug, Clone, Copy, Default)]
struct Role {
    /// A guard encloses the occurrence.
    guarded: bool,
    /// The nearest enclosing `==>` has the occurrence in its antecedent.
    premise: bool,
}

/// Formula-position uses of a boolean `let` binder.
#[derive(Debug, Clone, Copy, Default)]
struct Uses {
    /// Joined polarity of the uses.
    pol: Option<Pol>,
    guarded: bool,
    /// Some use is outside the antecedent of its nearest enclosing `==>`.
    conclusion: bool,
}

/// Collector of the vacuity mutants of one law body.
///
/// A mutant replaces one literal occurrence of the body by the constant that makes it weakest
/// for the law (`false` in positive position, `true` under an odd number of negations, both for
/// an occurrence of both polarities). The law is vacuous in that occurrence when the mutant still
/// holds for every assignment, so Z3 must falsify every mutant. This subsumes an unsatisfiable
/// implication antecedent, an unreachable `if` branch or `match` arm, and a disjunct that holds
/// alone, wherever `!`, `==>`, `let`, a call or a quantifier puts them.
///
/// Only occurrences under a guard are mutated (a disjunct, an implication conclusion, an `if`
/// branch, a `match` arm, a negated conjunction, a list quantifier), and never one whose nearest
/// enclosing `==>` has it in its antecedent: a redundant premise conjunct is not vacuity, while
/// the conclusion of an implication nested in a premise is. A logical `if` condition or `match`
/// scrutinee is mutated in both polarities. Boolean `let` values
/// are mutated at their binding in the polarities of their uses, user function calls whose bodies
/// have logical structure are inlined, and every form the walker does not model is refused.
struct Mutants<'c> {
    core: &'c CoreProgram,
    /// Boolean `let` binders whose value has logical structure, with their formula-position
    /// uses.
    inlined: BTreeMap<u32, Uses>,
    /// Binders whose value has logical structure that this walker cannot follow.
    tainted: BTreeSet<u32>,
    /// Functions being inlined.
    stack: Vec<String>,
    next_fresh: u32,
}

impl<'c> Mutants<'c> {
    fn new(core: &'c CoreProgram) -> Self {
        Self {
            core,
            inlined: BTreeMap::new(),
            tainted: BTreeSet::new(),
            stack: Vec::new(),
            next_fresh: MUTANT_FRESH_BASE,
        }
    }

    /// Mutants of law body `body`, or why its non-vacuity cannot be decided.
    fn of(core: &'c CoreProgram, body: &Expr) -> Result<Vec<Expr>, String> {
        let muts = Self::new(core).walk(body, Pol::Pos, Role::default())?;
        Ok(muts
            .into_iter()
            .filter_map(|alts| {
                alts.into_iter().reduce(|a, b| Expr::Binary {
                    op: super::core_ir::BinOp::And,
                    mode: super::core_ir::BinaryMode::Logical,
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                    result_ty: CoreTy::Bool,
                })
            })
            .collect())
    }

    fn user_fn(&self, e: &Expr) -> Option<&'c super::core_ir::FnDecl> {
        let Expr::Call {
            target: super::core_ir::CalleeTarget::Fn(_),
            callee,
            ..
        } = e
        else {
            return None;
        };
        self.core.fns.iter().find(|f| &f.name == callee)
    }

    /// Whether `e` has logical structure a literal occurrence could hide in.
    fn logic(&self, e: &Expr) -> bool {
        use super::core_ir::{BinOp, UnOp};
        let bool_ty = is_bool(e.ty());
        let here = match e {
            Expr::Binary {
                op: BinOp::And | BinOp::Or | BinOp::Implies,
                ..
            }
            | Expr::Unary { op: UnOp::Not, .. }
            | Expr::TemporalMatch { .. } => true,
            Expr::Binary {
                op: BinOp::Eq | BinOp::Ne,
                lhs,
                ..
            } => is_bool(lhs.ty()) && !matches!(**lhs, Expr::Var(..) | Expr::Bool(..)),
            Expr::Binary {
                op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
                ..
            }
            | Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Let { .. }
            | Expr::Quantifier { .. }
            | Expr::Assert { .. }
            | Expr::ListFold { .. } => bool_ty,
            Expr::Var(v, _) => self.tainted.contains(&v.id) || self.inlined.contains_key(&v.id),
            Expr::Call { .. } => {
                bool_ty
                    && self
                        .user_fn(e)
                        .is_some_and(|f| !self.stack.contains(&f.name) && self.logic(&f.body))
            }
            _ => false,
        };
        if here {
            return true;
        }
        let mut found = false;
        let complete = core_children(e, &mut |c| found = found || self.logic(c));
        found || !complete
    }

    /// Mutants of the boolean expression `e` in polarity `pol` and role `role`.
    #[expect(clippy::too_many_lines, reason = "one arm per formula form")]
    fn walk(&mut self, e: &Expr, pol: Pol, role: Role) -> Result<Vec<Mutant>, String> {
        use super::core_ir::{BinOp, UnOp};
        let guarded = role.guarded || pol == Pol::Both;
        let guard = Role {
            guarded: true,
            ..role
        };
        match e {
            Expr::Unary {
                op: UnOp::Not,
                expr,
                result_ty,
            } => {
                let inner = self.walk(expr, pol.flip(), guard)?;
                Ok(rebuild(inner, |m| Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(m),
                    result_ty: result_ty.clone(),
                }))
            }
            Expr::Binary {
                op: op @ (BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Eq | BinOp::Ne),
                mode,
                lhs,
                rhs,
                result_ty,
            } if is_bool(lhs.ty()) => {
                let node = |l: Expr, r: Expr| Expr::Binary {
                    op: *op,
                    mode: *mode,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    result_ty: result_ty.clone(),
                };
                let (lhs_pol, rhs_pol, guarded) = match op {
                    BinOp::And => (pol, pol, guarded || pol == Pol::Neg),
                    BinOp::Or => (pol, pol, guarded || pol == Pol::Pos),
                    BinOp::Implies => (pol.flip(), pol, guarded || pol == Pol::Pos),
                    _ => (Pol::Both, Pol::Both, true),
                };
                let (lhs_role, rhs_role) = if *op == BinOp::Implies {
                    (
                        Role {
                            guarded,
                            premise: true,
                        },
                        Role {
                            guarded,
                            premise: false,
                        },
                    )
                } else {
                    (Role { guarded, ..role }, Role { guarded, ..role })
                };
                let mut out = Vec::new();
                let lhs_muts = self.walk(lhs, lhs_pol, lhs_role)?;
                out.extend(rebuild(lhs_muts, |m| node(m, (**rhs).clone())));
                let rhs_muts = self.walk(rhs, rhs_pol, rhs_role)?;
                out.extend(rebuild(rhs_muts, |m| node((**lhs).clone(), m)));
                Ok(out)
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                result_ty,
                site,
            } => {
                let node = |c: Expr, t: Expr, f: Expr| Expr::If {
                    cond: Box::new(c),
                    then_br: Box::new(t),
                    else_br: Box::new(f),
                    result_ty: result_ty.clone(),
                    site: *site,
                };
                let mut out = Vec::new();
                if self.logic(cond) {
                    let cond_muts = self.walk(cond, Pol::Both, guard)?;
                    out.extend(rebuild(cond_muts, |m| {
                        node(m, (**then_br).clone(), (**else_br).clone())
                    }));
                }
                let then_muts = self.walk(then_br, pol, guard)?;
                out.extend(rebuild(then_muts, |m| {
                    node((**cond).clone(), m, (**else_br).clone())
                }));
                let else_muts = self.walk(else_br, pol, guard)?;
                out.extend(rebuild(else_muts, |m| {
                    node((**cond).clone(), (**then_br).clone(), m)
                }));
                Ok(out)
            }
            Expr::Match {
                scrutinee,
                arms,
                result_ty,
                site,
            } => {
                let node = |s: Expr, arms: Vec<(Pat, Expr)>| Expr::Match {
                    scrutinee: Box::new(s),
                    arms,
                    result_ty: result_ty.clone(),
                    site: *site,
                };
                let mut out = Vec::new();
                if self.logic(scrutinee) {
                    if !is_bool(scrutinee.ty()) || arms.iter().any(|(p, _)| pat_binds(p)) {
                        return Err("a `match` on a logical non-boolean scrutinee".into());
                    }
                    let scrutinee_muts = self.walk(scrutinee, Pol::Both, guard)?;
                    out.extend(rebuild(scrutinee_muts, |m| node(m, arms.clone())));
                }
                for (i, (_, body)) in arms.iter().enumerate() {
                    let arm_muts = self.walk(body, pol, guard)?;
                    out.extend(rebuild(arm_muts, |m| {
                        let mut arms = arms.clone();
                        arms[i].1 = m;
                        node((**scrutinee).clone(), arms)
                    }));
                }
                Ok(out)
            }
            Expr::Quantifier {
                universal,
                var,
                list_id,
                pred,
                result_ty,
            } => {
                let inner = self.walk(pred, pol, guard)?;
                Ok(rebuild(inner, |m| Expr::Quantifier {
                    universal: *universal,
                    var: var.clone(),
                    list_id: list_id.clone(),
                    pred: Box::new(m),
                    result_ty: result_ty.clone(),
                }))
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                result_ty,
            } => {
                let node = |v: Expr, b: Expr| Expr::Let {
                    pat: pat.clone(),
                    ty: ty.clone(),
                    value: Box::new(v),
                    body: Box::new(b),
                    result_ty: result_ty.clone(),
                };
                let id = match pat {
                    _ if !self.logic(value) => None,
                    Pat::Wild => None,
                    Pat::Bind(v) => Some(v.id),
                    _ => return Err("a destructuring `let` of a logical value".into()),
                };
                let Some(id) = id else {
                    let body_muts = self.walk(body, pol, role)?;
                    return Ok(rebuild(body_muts, |m| node((**value).clone(), m)));
                };
                if !is_bool(value.ty()) {
                    self.tainted.insert(id);
                    let body_muts = self.walk(body, pol, role);
                    self.tainted.remove(&id);
                    return Ok(rebuild(body_muts?, |m| node((**value).clone(), m)));
                }
                self.inlined.insert(id, Uses::default());
                let body_muts = self.walk(body, pol, role);
                let uses = self.inlined.remove(&id).unwrap_or_default();
                let mut out = rebuild(body_muts?, |m| node((**value).clone(), m));
                let Some(value_pol) = uses.pol else {
                    return Ok(out);
                };
                let value_role = Role {
                    guarded: uses.guarded,
                    premise: !uses.conclusion,
                };
                let value_muts = self.walk(value, value_pol, value_role)?;
                out.extend(rebuild(value_muts, |m| node(m, (**body).clone())));
                Ok(out)
            }
            Expr::Var(v, _) if self.inlined.contains_key(&v.id) => {
                if let Some(uses) = self.inlined.get_mut(&v.id) {
                    uses.pol = Some(match uses.pol {
                        Some(p) if p != pol => Pol::Both,
                        _ => pol,
                    });
                    uses.guarded |= guarded;
                    uses.conclusion |= !role.premise;
                }
                Ok(Vec::new())
            }
            Expr::Call {
                args, generic_args, ..
            } if self.logic(e) => {
                let f = self.user_fn(e).ok_or("an unresolved call")?;
                if self.stack.len() >= MUTANT_INLINE_DEPTH {
                    return Err(format!("calls nest deeper than {MUTANT_INLINE_DEPTH}"));
                }
                if args.iter().any(|a| self.logic(a)) {
                    return Err(format!("a logical argument of `{}`", f.name));
                }
                let inlined = self.inline_call(f, generic_args, args)?;
                let saved = (
                    std::mem::take(&mut self.inlined),
                    std::mem::take(&mut self.tainted),
                );
                self.stack.push(f.name.clone());
                let muts = self.walk(&inlined, pol, role);
                self.stack.pop();
                (self.inlined, self.tainted) = saved;
                muts
            }
            Expr::Assert { .. } => Err("`assert` in a law formula".into()),
            Expr::TemporalMatch { .. } => Err("a temporal match in a law formula".into()),
            _ if !is_bool(e.ty()) => Err("a non-boolean law formula".into()),
            _ if self.logic(e) => Err("logical structure inside an atomic formula".into()),
            _ if !guarded || role.premise => Ok(Vec::new()),
            Expr::Bool(b, _) => Ok(match pol {
                Pol::Pos if !*b => Vec::new(),
                Pol::Neg if *b => Vec::new(),
                _ => vec![vec![bool_lit(!*b)]],
            }),
            _ => Ok(vec![match pol {
                Pol::Pos => vec![bool_lit(false)],
                Pol::Neg => vec![bool_lit(true)],
                Pol::Both => vec![bool_lit(false), bool_lit(true)],
            }]),
        }
    }

    /// `f(args)` as `let a_i = args_i; let p_i = a_i; body` with fresh `a_i`, so no argument
    /// is captured by a parameter or by a binder of the body.
    ///
    /// The const parameters of `f` are replaced by `generic_args`, whose variables are those of
    /// the caller.
    fn inline_call(
        &mut self,
        f: &super::core_ir::FnDecl,
        generic_args: &[super::core_ir::CoreGenericArg],
        args: &[Expr],
    ) -> Result<Expr, String> {
        if f.params.len() != args.len() {
            return Err(format!("call of `{}` with a wrong arity", f.name));
        }
        let fresh: Vec<VarId> = args
            .iter()
            .map(|_| {
                let id = self.next_fresh;
                self.next_fresh += 1;
                VarId {
                    id,
                    name_hint: format!("__kayo_arg{id}"),
                }
            })
            .collect();
        let mut out = with_const_args(&f.body, &f.generic_params, generic_args)
            .ok_or_else(|| format!("a const argument of `{}` out of range", f.name))?;
        for (p, (a, arg)) in f.params.iter().zip(fresh.iter().zip(args)).rev() {
            out = Expr::Let {
                pat: Pat::Bind(VarId {
                    id: p.id,
                    name_hint: p.name.clone(),
                }),
                ty: None,
                value: Box::new(Expr::Var(a.clone(), arg.ty().clone())),
                body: Box::new(out),
                result_ty: CoreTy::Bool,
            };
        }
        for (a, arg) in fresh.into_iter().zip(args).rev() {
            out = Expr::Let {
                pat: Pat::Bind(a),
                ty: None,
                value: Box::new(arg.clone()),
                body: Box::new(out),
                result_ty: CoreTy::Bool,
            };
        }
        Ok(out)
    }
}

/// Whether Z3 must witness the non-vacuity of law `law` of `core`: its body has a literal
/// occurrence under a guard (see [`Mutants`]), or a form whose non-vacuity cannot be decided.
#[must_use]
pub fn law_needs_non_vacuity(core: &CoreProgram, law: &LawDecl) -> bool {
    let (LawBody::Expr(body)
    | LawBody::ForallVal { body, .. }
    | LawBody::Steps { body, .. }
    | LawBody::Runs { body, .. }) = &law.body;
    Mutants::of(core, body).map_or(true, |m| !m.is_empty())
}

/// Synthetic law `law` with body `mutant`: Z3 refutes it exactly when the mutant is falsifiable.
fn mutant_law(law: &LawDecl, name: String, mutant: Expr) -> LawDecl {
    let mut synthetic = law.clone();
    synthetic.name = name;
    synthetic.is_premise = false;
    synthetic.using_groups = Vec::new();
    match &mut synthetic.body {
        LawBody::Expr(body)
        | LawBody::ForallVal { body, .. }
        | LawBody::Steps { body, .. }
        | LawBody::Runs { body, .. } => *body = mutant,
    }
    synthetic
}

/// Synthetic vacuity-mutant laws of every law Z3 discharges.
#[derive(Default)]
struct WitnessPlan {
    /// Synthetic laws, see [`mutant_law`].
    synthetic: Vec<LawDecl>,
    /// Synthetic law name to its law and mutant index.
    owners: BTreeMap<String, (String, usize)>,
    /// Law name to its number of mutants.
    counts: BTreeMap<String, usize>,
    /// Laws whose non-vacuity is settled without Z3.
    settled: BTreeMap<String, NonVacuity>,
}

impl WitnessPlan {
    /// Mutants of the laws of `core` with the SMT laws `discharged`.
    fn new(core: &CoreProgram, discharged: &[Law], assumed: &BTreeSet<String>) -> Self {
        let decls = core.laws.iter().map(|l| (l.name.clone(), l)).chain(
            core.hooks
                .iter()
                .flat_map(|h| h.laws.iter().map(|l| (format!("{}::{}", h.name, l.name), l))),
        );
        let discharged: BTreeSet<&str> = discharged.iter().map(|l| l.name.as_str()).collect();
        let mut plan = Self::default();
        for (name, law) in decls {
            if assumed.contains(&name) || !discharged.contains(name.as_str()) {
                continue;
            }
            let (LawBody::Expr(body)
            | LawBody::ForallVal { body, .. }
            | LawBody::Steps { body, .. }
            | LawBody::Runs { body, .. }) = &law.body;
            let mutants = match Mutants::of(core, body) {
                Ok(mutants) if mutants.is_empty() => continue,
                Ok(mutants) => mutants,
                Err(why) => {
                    plan.settled.insert(
                        name,
                        NonVacuity::Unverified(format!("the law body has {why}")),
                    );
                    continue;
                }
            };
            if matches!(law.body, LawBody::Runs { .. }) {
                plan.settled.insert(
                    name,
                    NonVacuity::Unverified("run laws are outside the SMT fragment".into()),
                );
                continue;
            }
            plan.counts.insert(name.clone(), mutants.len());
            for (i, m) in mutants.into_iter().enumerate() {
                let synth = format!("__kayo_nonvacuity::{name}::{i}");
                plan.owners.insert(synth.clone(), (name.clone(), i));
                plan.synthetic.push(mutant_law(law, synth, m));
            }
        }
        plan
    }
}

/// Non-vacuity verdict of mutant `i` from its synthetic law `law`.
fn premise_verdict(
    session: &mut Z3Session,
    ctx: Option<&ProveCache<'_>>,
    law: &Law,
    i: usize,
    rlimit: Option<u64>,
) -> Result<NonVacuity, LangError> {
    let Some(cases) = &law.cases else {
        return Ok(NonVacuity::Unverified(format!(
            "vacuity mutant #{i} is outside the typed SMT fragment"
        )));
    };
    let mut verdict = NonVacuity::Vacuous(i);
    for (_, query) in cases {
        let script = query.script();
        let outcome = if let Some(limit) = rlimit {
            let bounded = script_with_rlimit(&script, limit);
            session.query(&bounded)?
        } else {
            cached_query(session, ctx, Z3ObligationClass::Overlap, &script)?.0
        };
        match outcome {
            Z3Outcome::Sat(_) => return Ok(NonVacuity::Witnessed),
            Z3Outcome::Unsat => {}
            Z3Outcome::Unknown(msg) | Z3Outcome::ToolError(msg) => {
                verdict = NonVacuity::Unverified(format!("vacuity mutant #{i}: {msg}"));
            }
        }
    }
    Ok(verdict)
}

/// Non-vacuity of a law from the verdicts of its mutants: vacuous when one mutant is valid,
/// otherwise unverified when one mutant is undecided or was not lowered.
fn law_non_vacuity(premises: Vec<Option<NonVacuity>>) -> NonVacuity {
    let mut law = NonVacuity::Witnessed;
    for (i, v) in premises.into_iter().enumerate() {
        match v {
            Some(v @ NonVacuity::Vacuous(_)) => return v,
            Some(v @ NonVacuity::Unverified(_)) if law == NonVacuity::Witnessed => law = v,
            None if law == NonVacuity::Witnessed => {
                law = NonVacuity::Unverified(format!("vacuity mutant #{i} was not lowered"));
            }
            Some(NonVacuity::Witnessed | NonVacuity::Unverified(_)) | None => {}
        }
    }
    law
}

/// Non-vacuity of every law of `core` Z3 discharges (see [`ProveReport::non_vacuous`]). Laws
/// without a vacuity mutant are absent from the result.
fn non_vacuity_with_rlimit(
    session: &mut Z3Session,
    ctx: Option<&ProveCache<'_>>,
    core: &CoreProgram,
    assumed: &BTreeSet<String>,
    rlimit: Option<u64>,
) -> Result<BTreeMap<String, NonVacuity>, LangError> {
    let core_plan = lower_smt_plan(core);
    let WitnessPlan {
        synthetic,
        owners,
        counts,
        mut settled,
    } = WitnessPlan::new(core, &core_plan.laws, assumed);
    if synthetic.is_empty() {
        return Ok(settled);
    }
    let program = match reseal_scratch(core, |d| d.laws.extend(synthetic)) {
        Ok(program) => program,
        Err(e) => {
            for name in counts.into_keys() {
                settled.insert(
                    name,
                    NonVacuity::Unverified(format!("vacuity mutants do not lower: {e}")),
                );
            }
            return Ok(settled);
        }
    };
    let mut premises: BTreeMap<String, Vec<Option<NonVacuity>>> = counts
        .iter()
        .map(|(name, n)| (name.clone(), vec![None; *n]))
        .collect();
    let program_plan = lower_smt_plan(&program);
    for law in &program_plan.laws {
        if let Some((owner, i)) = owners.get(&law.name) {
            let verdict = premise_verdict(session, ctx, law, *i, rlimit)?;
            if let Some(slot) = premises.get_mut(owner).and_then(|v| v.get_mut(*i)) {
                *slot = Some(verdict);
            }
        }
    }
    settled.extend(
        premises
            .into_iter()
            .map(|(name, verdicts)| (name, law_non_vacuity(verdicts))),
    );
    Ok(settled)
}

/// Result of evaluating a law body in `core_eval` under the inputs of a Z3 model.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ReplayOutcome {
    /// The law body evaluated to `false`.
    ConfirmedFalse,
    /// The law body refused with this reason.
    ConfirmedRefused(String),
    /// The law body evaluated to `true`, so the model is not a counterexample.
    SpuriousTrue,
    /// The law quantifies over machine steps, whose models have no closed `core_eval` term.
    /// Their encoding is exact: it has no uninterpreted functions.
    MachineStep,
    /// The model was not evaluated to a verdict, for this reason.
    Unavailable(String),
    /// Evaluation contradicted what the checker established.
    SoundnessFault(String),
}

impl std::fmt::Display for ReplayOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ConfirmedFalse => f.write_str("core_eval replay: confirmed false"),
            Self::ConfirmedRefused(reason) => {
                write!(f, "core_eval replay: confirmed refused({reason})")
            }
            Self::SpuriousTrue => {
                f.write_str("core_eval replay: spurious model, the law evaluated true")
            }
            Self::MachineStep => f.write_str("core_eval replay: not run for a machine step law"),
            Self::Unavailable(reason) => write!(f, "core_eval replay: unavailable ({reason})"),
            Self::SoundnessFault(reason) => {
                write!(f, "core_eval replay: soundness fault ({reason})")
            }
        }
    }
}

/// Declaration of the SMT law `name`: a top-level law, or an effect law `<effect>::<law>`.
fn smt_law_decl<'a>(core: &'a CoreProgram, name: &str) -> Option<&'a LawDecl> {
    core.laws.iter().find(|l| l.name == name).or_else(|| {
        core.hooks.iter().find_map(|h| {
            let member = name.strip_prefix(h.name.as_str())?.strip_prefix("::")?;
            h.laws.iter().find(|l| l.name == member)
        })
    })
}

/// The const arguments that `model` gives the generic machine of law `law_name`, as
/// ` at N = 0`; empty for any other law.
fn open_instance(
    core: &CoreProgram,
    law_name: &str,
    input_names: &[String],
    model: &str,
) -> String {
    let machine = smt_law_decl(core, law_name).and_then(|law| match &law.body {
        LawBody::Steps { machine, .. } => core.machines.iter().find(|m| m.name == *machine),
        LawBody::Expr(_) | LawBody::ForallVal { .. } | LawBody::Runs { .. } => None,
    });
    let values = parse_z3_model(model);
    let args: Vec<String> = machine
        .into_iter()
        .flat_map(|m| &m.generic_params)
        .filter(|p| p.is_const_nat())
        .zip(input_names)
        .filter_map(|(p, var)| Some(format!("{} = {}", p.name(), values.get(var)?)))
        .collect();
    if args.is_empty() {
        String::new()
    } else {
        format!(" at {}", args.join(", "))
    }
}

/// Evaluates the body of law `law_name` in `core_eval` under the inputs of a Z3 `model`.
fn replay_counterexample_in_core_eval(
    core: &CoreProgram,
    law_name: &str,
    input_names: &[String],
    model: &str,
) -> ReplayOutcome {
    let unavailable = |reason: String| ReplayOutcome::Unavailable(reason);
    let Some(law_decl) = smt_law_decl(core, law_name) else {
        return unavailable("law is not in the program".to_owned());
    };
    let (params, body) = match &law_decl.body {
        LawBody::Expr(body) => (&[][..], body),
        LawBody::ForallVal { params, body } => (params.as_slice(), body),
        LawBody::Steps { .. } => return ReplayOutcome::MachineStep,
        LawBody::Runs { .. } => return unavailable("law quantifies over machine runs".to_owned()),
    };
    let values = parse_z3_model(model);
    let mut wrapped = body.clone();
    for (idx, param) in params.iter().enumerate().rev() {
        let Some(raw) = input_names.get(idx).and_then(|var| values.get(var)) else {
            return unavailable(format!("no model value for `{}`", param.name));
        };
        let Some(value) = model_value_to_core_expr(raw, &param.ty) else {
            return unavailable(format!("model value `{raw}` does not fit `{}`", param.name));
        };
        let result_ty = wrapped.ty().clone();
        wrapped = Expr::Let {
            pat: Pat::Bind(VarId {
                id: param.id,
                name_hint: param.name.clone(),
            }),
            ty: Some(Box::new(param.ty.clone())),
            value: Box::new(value),
            body: Box::new(wrapped),
            result_ty,
        };
    }

    let replay_core = match core.with_tests(vec![TestDecl {
        name: "__z3_counterexample_replay".to_owned(),
        hook_binds: Vec::new(),
        body: wrapped,
    }]) {
        Ok(program) => program,
        Err(e) => return unavailable(format!("replay program is invalid: {e}")),
    };
    match eval_program(&replay_core) {
        EvalOutcome::Finished(Val::Bool(false)) => ReplayOutcome::ConfirmedFalse,
        EvalOutcome::Finished(Val::Bool(true)) => ReplayOutcome::SpuriousTrue,
        EvalOutcome::Finished(_) => unavailable("law body is not a Bool".to_owned()),
        EvalOutcome::Refused(reason) => ReplayOutcome::ConfirmedRefused(reason),
        EvalOutcome::Incomplete { reason } => unavailable(reason),
        EvalOutcome::SoundnessFault { reason } => ReplayOutcome::SoundnessFault(reason),
    }
}

/// Core literal of type `ty` for a value of [`parse_z3_model`].
/// `Bool` law inputs are encoded as the integers 0 and 1.
fn model_value_to_core_expr(raw: &str, ty: &TypeExpr) -> Option<Expr> {
    match ty {
        TypeExpr::Bool => match raw {
            "true" | "1" => Some(bool_lit(true)),
            "false" | "0" => Some(bool_lit(false)),
            _ => None,
        },
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => {
            if !is_numeral(raw.strip_prefix('-').unwrap_or(raw)) {
                return None;
            }
            let ty = CoreTy::Int(IntWidth::from_type(ty));
            Some(match raw.parse::<i128>() {
                Ok(n) => Expr::Int(n, ty),
                Err(_) => Expr::BigInt(raw.to_owned(), ty),
            })
        }
        TypeExpr::F32 | TypeExpr::F64 => {
            let (width, digits) = if matches!(ty, TypeExpr::F32) {
                (FloatWidth::F32, 8)
            } else {
                (FloatWidth::F64, 16)
            };
            let hex = raw.strip_prefix("0x").filter(|hex| hex.len() == digits)?;
            let bits = u64::from_str_radix(hex, 16).ok()?;
            Some(Expr::Float(width, bits, CoreTy::Float(width)))
        }
        _ => None,
    }
}

fn is_numeral(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// Splits SMT-LIB2 text into parentheses and atoms, keeping `|quoted symbols|` whole.
fn smt_tokens(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    while let Some(first) = rest.chars().next() {
        let len = match first {
            '(' | ')' => 1,
            '|' => rest[1..].find('|').map_or(rest.len(), |end| end + 2),
            _ => rest
                .find(|c: char| c.is_whitespace() || matches!(c, '(' | ')'))
                .unwrap_or(rest.len()),
        };
        let (token, tail) = rest.split_at(len);
        out.push(token);
        rest = tail.trim_start();
    }
    out
}

/// Values of the scalar constants `v*` of a Z3 model, by name.
///
/// `Int` and `BitVec` values are decimal, `Bool` values are `true` or `false`, and `Float32` and
/// `Float64` values are `0x` followed by their IEEE 754 bits at full width.
/// Other definitions are omitted.
fn parse_z3_model(model: &str) -> BTreeMap<String, String> {
    let tokens = smt_tokens(model);
    let mut out = BTreeMap::new();
    for (i, token) in tokens.iter().enumerate() {
        if *token != "define-fun" {
            continue;
        }
        let [name, "(", ")", definition @ ..] = &tokens[i + 1..] else {
            continue;
        };
        if !name.starts_with('v') {
            continue;
        }
        let value = match definition {
            ["Int", "(", "-", n, ")", ..] if is_numeral(n) => Some(format!("-{n}")),
            ["Int", n, ..] if is_numeral(n) => Some((*n).to_owned()),
            ["Bool", b @ ("true" | "false"), ..] => Some((*b).to_owned()),
            ["(", "_", "BitVec", width, ")", value @ ..] => bitvector_decimal(width, value),
            ["Float32", value @ ..] => float_bits(8, 23, value).map(|b| format!("0x{b:08x}")),
            ["Float64", value @ ..] => float_bits(11, 52, value).map(|b| format!("0x{b:016x}")),
            _ => None,
        };
        if let Some(value) = value {
            out.insert((*name).to_owned(), value);
        }
    }
    out
}

/// Binary digits of a `#b` or `#x` literal, with leading zeros.
fn literal_bits(literal: &str) -> Option<String> {
    if let Some(bits) = literal.strip_prefix("#b") {
        return (!bits.is_empty() && bits.bytes().all(|b| matches!(b, b'0' | b'1')))
            .then(|| bits.to_owned());
    }
    let hex = literal.strip_prefix("#x").filter(|hex| !hex.is_empty())?;
    hex.chars()
        .map(|c| c.to_digit(16).map(|d| format!("{d:04b}")))
        .collect()
}

/// Unsigned decimal value of a bitvector literal of at most 256 bits.
fn bitvector_decimal(width: &str, value: &[&str]) -> Option<String> {
    let width: usize = width.parse().ok().filter(|w| (1..=256).contains(w))?;
    if let ["(", "_", numeral, _, ")", ..] = value {
        let n = numeral.strip_prefix("bv").filter(|n| is_numeral(n))?;
        return Some(KayoU256::from_str_radix(n, 10)?.to_dec_string());
    }
    let bits = literal_bits(value.first()?).filter(|bits| bits.len() == width)?;
    let n = bits.bytes().fold(KayoU256::ZERO, |n, b| {
        n.shl(1).bitor(KayoU256::from_u64(u64::from(b == b'1')))
    });
    Some(n.to_dec_string())
}

/// IEEE 754 bits of a floating-point literal with these exponent and fraction widths.
fn float_bits(exponent: usize, fraction: usize, value: &[&str]) -> Option<u64> {
    let infinity = ((1_u64 << exponent) - 1) << fraction;
    let sign = 1_u64 << (exponent + fraction);
    match value {
        ["(", "fp", s, e, f, ")", ..] => {
            let (s, e, f) = (literal_bits(s)?, literal_bits(e)?, literal_bits(f)?);
            if (s.len(), e.len(), f.len()) != (1, exponent, fraction) {
                return None;
            }
            u64::from_str_radix(&format!("{s}{e}{f}"), 2).ok()
        }
        ["(", "_", special, _, _, ")", ..] => match *special {
            "+zero" => Some(0),
            "-zero" => Some(sign),
            "+oo" => Some(infinity),
            "-oo" => Some(sign | infinity),
            "NaN" => Some(infinity | (1 << (fraction - 1))),
            _ => None,
        },
        _ => None,
    }
}

fn check_property(
    session: &mut Z3Session,
    label: &str,
    obligation: Option<super::smt_ir::properties::Obligation>,
    expect_sat: bool,
) -> Option<String> {
    let Some(test) = obligation else {
        return Some(format!("{label} unknown (outside typed SMT fragment)"));
    };
    match session.query(&test.query.script()) {
        Ok(Z3Outcome::Sat(_)) if expect_sat => None,
        Ok(Z3Outcome::Unsat) if !expect_sat => None,
        Ok(Z3Outcome::Unsat) => Some(format!("{label} (UNSAT)")),
        Ok(Z3Outcome::Sat(model)) => {
            let values = parse_z3_model(&model);
            let inputs = test
                .inputs
                .iter()
                .map(|(name, var)| format!("{name}={}", values.get(var).unwrap_or(var)))
                .collect::<Vec<_>>()
                .join(", ");
            Some(format!("{label} witness [{inputs}] {model}"))
        }
        Ok(Z3Outcome::Unknown(msg) | Z3Outcome::ToolError(msg)) => {
            Some(format!("{label} unknown ({msg})"))
        }
        Err(e) => Some(format!("{label} failed ({e})")),
    }
}

#[doc(hidden)]
#[must_use]
pub fn progress(
    core: &CoreProgram,
    m: &super::core_ir::CoreMachine,
    deadlock_free: bool,
) -> Vec<String> {
    use super::smt_ir::properties::{covered, live};
    let mut session = Z3Session::new();
    let mut gaps = vec![];
    for r in &m.rules {
        gaps.extend(check_property(
            &mut session,
            &format!("dead rule {}", r.name),
            live(core, m, r),
            true,
        ));
    }
    if deadlock_free {
        for state in m
            .states
            .iter()
            .filter(|s| !s.is_terminal)
            .map(|s| Some(s.name.as_str()))
            .chain(m.states.is_empty().then_some(None))
        {
            gaps.extend(check_property(
                &mut session,
                &format!("stuck state {}", state.unwrap_or("(stateless)")),
                covered(core, m, state),
                false,
            ));
        }
    }
    gaps
}

#[doc(hidden)]
#[must_use]
pub fn noninterference(
    core: &CoreProgram,
    m: &super::core_ir::CoreMachine,
    secrets: &[String],
) -> Vec<String> {
    use super::smt_ir::properties::independent;
    let mut session = Z3Session::new();
    let mut gaps = vec![];
    for r in &m.rules {
        for (outputs, label) in [
            (false, "enablement/timing leak"),
            (true, "public output/event leak"),
        ] {
            gaps.extend(check_property(
                &mut session,
                &format!("{} {label}", r.name),
                independent(core, m, r, secrets, outputs),
                false,
            ));
        }
    }
    gaps
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Z3Outcome {
    Unsat,
    Sat(String),
    Unknown(String),
    ToolError(String),
}

/// Runs one query in a fresh single-use Z3 worker.
fn run_z3(smt: &str) -> Result<Z3Outcome, LangError> {
    Z3Session::new().query(smt)
}

fn is_wall_clock_timeout_option(line: &str) -> bool {
    let line = line.trim_start();
    line.starts_with("(set-option :timeout") || line.starts_with("(set-option :smt.timeout")
}

/// Returns `smt` with every wall-clock timeout option removed and a `:rlimit` option guaranteed,
/// so the verdict depends only on the script, the solver identity, and the resource limit.
fn deterministic_script(smt: &str) -> Cow<'_, str> {
    let has_timeout = smt.lines().any(is_wall_clock_timeout_option);
    let has_rlimit = smt
        .lines()
        .any(|line| line.trim_start().starts_with("(set-option :rlimit"));
    if !has_timeout && has_rlimit {
        return Cow::Borrowed(smt);
    }
    let mut out = String::with_capacity(smt.len() + 40);
    if !has_rlimit {
        let _ = writeln!(out, "(set-option :rlimit {Z3_DEFAULT_RLIMIT})");
    }
    for line in smt.lines().filter(|line| !is_wall_clock_timeout_option(line)) {
        out.push_str(line);
        out.push('\n');
    }
    Cow::Owned(out)
}

/// Returns `smt` with wall-clock timeout options stripped and `(set-option :rlimit <rlimit>)`
/// enforced in place (or prepended when absent).
fn script_with_rlimit(smt: &str, rlimit: u64) -> String {
    let mut out = String::with_capacity(smt.len() + 40);
    let mut replaced = false;
    for line in smt.lines() {
        let trimmed = line.trim_start();
        if is_wall_clock_timeout_option(trimmed) {
            continue;
        }
        if trimmed.starts_with("(set-option :rlimit") {
            if !replaced {
                let _ = writeln!(out, "(set-option :rlimit {rlimit})");
                replaced = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    if !replaced {
        let mut prefixed = String::with_capacity(out.len() + 40);
        let _ = writeln!(prefixed, "(set-option :rlimit {rlimit})");
        prefixed.push_str(&out);
        return prefixed;
    }
    out
}

fn apply_rlimit(smt: &str, rlimit: Option<u64>) -> Cow<'_, str> {
    match rlimit {
        Some(limit) if limit != Z3_DEFAULT_RLIMIT => Cow::Owned(script_with_rlimit(smt, limit)),
        _ => deterministic_script(smt),
    }
}

/// Complete command text submitted for one query: `(reset)`, the deterministic script, and
/// `(check-sat)`. The caller appends the sync `(echo ...)`.
fn query_frame(smt: &str) -> String {
    let script = deterministic_script(smt);
    let mut frame = String::with_capacity(script.len() + 24);
    frame.push_str("(reset)\n");
    frame.push_str(&script);
    if !script.ends_with('\n') {
        frame.push('\n');
    }
    frame.push_str("(check-sat)\n");
    frame
}

thread_local! {
    static Z3_SPAWNS: Cell<u64> = const { Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn z3_spawns_on_this_thread() -> u64 {
    Z3_SPAWNS.with(Cell::get)
}

fn z3_backend_error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "z3-prove",
        detail: detail.into(),
    }
}

fn session_nonce() -> u64 {
    use std::hash::{BuildHasher as _, Hasher as _};
    let mut hasher = std::collections::hash_map::RandomState::new().build_hasher();
    hasher.write_u32(std::process::id());
    hasher.finish()
}

/// Result of one framed request/response exchange with a worker.
enum Exchange {
    /// Every output line before the sync tag.
    Lines(Vec<String>),
    /// The worker closed stdout or an I/O error occurred.
    Lost(String),
    /// The parent-side wall-clock guard killed the worker.
    WallGuard,
}

/// Result of one query attempt on a worker.
enum Attempt {
    /// The worker answered within the framing protocol. `healthy == false` retires the worker.
    Answered { outcome: Z3Outcome, healthy: bool },
    /// The worker died or the pipe broke mid-query.
    Lost(String),
    /// The parent-side wall-clock guard killed the worker.
    WallGuard,
}

/// One live `z3 -in -smt2` process. Field order makes `Drop` close stdin before the process group
/// is killed and reaped.
struct Z3Worker {
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    nonce: u64,
    seq: u64,
    served: u64,
    spawned_at: Instant,
    child: kayo_process::StreamingChild,
}

impl Z3Worker {
    fn spawn() -> Result<Self, LangError> {
        let z3 = kayo_process::tools::resolved_z3()
            .ok_or_else(|| z3_backend_error("z3 not found"))?;
        let mut child = kayo_process::StreamingChild::spawn(
            &kayo_process::ProcessSpec::new(&z3.path)
                .args(["-in", "-smt2"])
                .timeout(Z3_WALL_GUARD)
                .stderr_mode(kayo_process::StderrMode::DrainTail {
                    max_bytes: Z3_STDERR_TAIL_BYTES,
                }),
        )
        .map_err(|e| z3_backend_error(format!("failed to spawn `z3`: {e}")))?;
        Z3_SPAWNS.with(|n| n.set(n.get() + 1));
        let stdin = child
            .take_stdin()
            .ok_or_else(|| z3_backend_error("failed to capture z3 stdin"))?;
        let stdout = child
            .take_stdout()
            .ok_or_else(|| z3_backend_error("failed to capture z3 stdout"))?;
        Ok(Self {
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
            nonce: session_nonce(),
            seq: 0,
            served: 0,
            spawned_at: Instant::now(),
            child,
        })
    }

    fn retired(&self) -> bool {
        self.spawned_at.elapsed() >= Z3_RECYCLE_AGE || !self.child.stderr_tail().is_empty()
    }

    fn lost(&self, reason: &str) -> Exchange {
        if self.child.timed_out() {
            return Exchange::WallGuard;
        }
        let stderr = self.child.stderr_tail();
        let stderr = stderr.trim();
        if stderr.is_empty() {
            Exchange::Lost(reason.to_owned())
        } else {
            Exchange::Lost(format!("{reason}; z3 stderr: {stderr}"))
        }
    }

    /// Sends `commands` followed by a unique `(echo ...)` tag and collects output up to the tag.
    fn exchange(&mut self, commands: &str) -> Exchange {
        const MAX_Z3_LINE_BYTES: usize = 16 * 1024 * 1024;
        const MAX_Z3_RESPONSE_BYTES: usize = 64 * 1024 * 1024;
        self.seq += 1;
        let tag = format!("{Z3_SYNC_TAG_PREFIX}-{:016x}-{}", self.nonce, self.seq);
        let sent = self
            .stdin
            .write_all(commands.as_bytes())
            .and_then(|()| writeln!(self.stdin, "(echo \"{tag}\")"))
            .and_then(|()| self.stdin.flush());
        if let Err(e) = sent {
            return self.lost(&format!("failed to write to z3: {e}"));
        }
        let mut lines = Vec::new();
        let mut total_bytes: usize = 0;
        let mut line = String::new();
        loop {
            match kayo_process::read_bounded_utf8_line(&mut self.stdout, &mut line, MAX_Z3_LINE_BYTES)
            {
                Ok(0) => return self.lost("z3 closed stdout"),
                Ok(_) => {}
                Err(e) => return self.lost(&format!("failed to read from z3: {e}")),
            }
            let text = line.trim_end_matches(['\n', '\r']);
            if text.trim() == tag {
                return Exchange::Lines(lines);
            }
            total_bytes = total_bytes.saturating_add(text.len());
            if total_bytes > MAX_Z3_RESPONSE_BYTES {
                return self.lost(&format!(
                    "z3 response exceeded maximum {MAX_Z3_RESPONSE_BYTES} bytes"
                ));
            }
            lines.push(text.to_owned());
        }
    }

    fn answered(outcome: Z3Outcome, healthy: bool) -> Attempt {
        Attempt::Answered { outcome, healthy }
    }

    fn run(&mut self, smt: &str) -> Attempt {
        self.served += 1;
        let lines = match self.exchange(&query_frame(smt)) {
            Exchange::Lines(lines) => lines,
            Exchange::Lost(reason) => return Attempt::Lost(reason),
            Exchange::WallGuard => return Attempt::WallGuard,
        };
        let mut answer: Option<&str> = None;
        for line in lines
            .iter()
            .map(String::as_str)
            .map(str::trim)
            .filter(|l| !l.is_empty())
        {
            if line.starts_with("(error") {
                return Self::answered(Z3Outcome::ToolError(format!("z3 error: {line}")), false);
            }
            if answer.is_some() || !matches!(line, "sat" | "unsat" | "unknown") {
                return Self::answered(
                    Z3Outcome::ToolError(format!("unexpected z3 output: {line}")),
                    false,
                );
            }
            answer = Some(line);
        }
        let stderr = self.child.stderr_tail();
        if !stderr.trim().is_empty() {
            return Self::answered(
                Z3Outcome::ToolError(format!("z3 stderr: {}", stderr.trim())),
                false,
            );
        }
        match answer {
            Some("unsat") => Self::answered(Z3Outcome::Unsat, true),
            Some("unknown") => Self::answered(Z3Outcome::Unknown("unknown".to_owned()), true),
            Some(_) => match self.exchange("(get-model)\n") {
                Exchange::Lines(model) => {
                    if let Some(err) = model.iter().find(|l| l.trim_start().starts_with("(error")) {
                        return Self::answered(
                            Z3Outcome::ToolError(format!("z3 error: {}", err.trim())),
                            false,
                        );
                    }
                    Self::answered(Z3Outcome::Sat(model.join(" ").trim().to_owned()), true)
                }
                Exchange::Lost(reason) => Attempt::Lost(reason),
                Exchange::WallGuard => Attempt::WallGuard,
            },
            None => Self::answered(
                Z3Outcome::ToolError("unexpected z3 output: no check-sat answer".to_owned()),
                false,
            ),
        }
    }
}

/// Persistent Z3 session reused across every query of one verification batch.
///
/// The worker is spawned lazily on the first query, so a batch served entirely from the artifact
/// cache spawns no process.
/// A worker is retired after any unhealthy answer, transport failure, wall-guard kill, stderr
/// output, or once it is older than `Z3_RECYCLE_AGE`.
/// A transport failure on a reused worker is retried once on a fresh worker.
struct Z3Session {
    worker: Option<Z3Worker>,
}

impl Z3Session {
    const fn new() -> Self {
        Self { worker: None }
    }

    fn worker(&mut self) -> Result<&mut Z3Worker, LangError> {
        if self.worker.as_ref().is_some_and(Z3Worker::retired) {
            self.worker = None;
        }
        if self.worker.is_none() {
            self.worker = Some(Z3Worker::spawn()?);
        }
        self.worker
            .as_mut()
            .ok_or_else(|| z3_backend_error("z3 session has no worker"))
    }

    fn query(&mut self, smt: &str) -> Result<Z3Outcome, LangError> {
        let mut retried = false;
        loop {
            let worker = self.worker()?;
            let reused = worker.served > 0;
            let attempt = worker.run(smt);
            if !matches!(attempt, Attempt::Answered { healthy: true, .. }) {
                self.worker = None;
            }
            match attempt {
                Attempt::Answered { outcome, .. } => return Ok(outcome),
                Attempt::WallGuard => {
                    return Ok(Z3Outcome::Unknown(format!(
                        "z3 exceeded the {}s parent wall-clock guard",
                        Z3_WALL_GUARD.as_secs()
                    )));
                }
                Attempt::Lost(_) if reused && !retried => retried = true,
                Attempt::Lost(reason) => return Ok(Z3Outcome::ToolError(reason)),
            }
        }
    }
}

/// Z3 reachability verdict for a depth-2 consecutive machine rule window `(rule_a -> rule_b)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RuleWindowProofStatus {
    /// Provably unreachable (`unsat` under sound scalar-tape frame projection & priority shadowing).
    Unreachable,
    /// Unabstracted `sat` model suggesting reachability (advisory hint, never treated as proof).
    ReachableHint,
    /// Outside SMT fragment, UF-abstracted `sat`, or solver returned `unknown` / unavailable.
    Unknown,
}

/// Checks whether consecutive rule window `(rule_a -> rule_b)` in `machine` is provably
/// unreachable using sound scalar-tape frame projection, `WhereClause::Emit` ignoring, and
/// higher-priority rule shadowing (Invariant I-8).
#[must_use]
pub fn check_rule_window_reachability(
    core: &CoreProgram,
    machine: &str,
    rule_a: &str,
    rule_b: &str,
) -> (RuleWindowProofStatus, String) {
    let verdict = rule_window_verdict(core, machine, rule_a, rule_b);
    (verdict.status, verdict.detail)
}

/// Rule-window verdict plus whether it is a deterministic function of the cache key inputs.
struct RuleWindowVerdict {
    status: RuleWindowProofStatus,
    detail: String,
    cacheable: bool,
}

impl RuleWindowVerdict {
    fn decided(status: RuleWindowProofStatus, detail: impl Into<String>) -> Self {
        Self {
            status,
            detail: detail.into(),
            cacheable: true,
        }
    }

    const fn inconclusive(detail: String) -> Self {
        Self {
            status: RuleWindowProofStatus::Unknown,
            detail,
            cacheable: false,
        }
    }
}

fn rule_window_verdict(
    core: &CoreProgram,
    machine: &str,
    rule_a: &str,
    rule_b: &str,
) -> RuleWindowVerdict {
    let schema = crate::lang::coverage::CoverageSchema::from_program(core);
    let (Some(&id_a), Some(&id_b)) = (
        schema.rule_index.get(&(machine.to_owned(), rule_a.to_owned())),
        schema.rule_index.get(&(machine.to_owned(), rule_b.to_owned())),
    ) else {
        return RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unknown,
            format!("unknown rule in `{machine}`: `{rule_a}` or `{rule_b}`"),
        );
    };
    if !schema.static_rule_windows.contains(&(id_a, id_b)) {
        return RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unreachable,
            "statically incompatible machine typestates",
        );
    }
    let Some((query, abstracted)) =
        super::smt_ir::lower_rule_window(core, machine, rule_a, rule_b)
    else {
        return RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unknown,
            "rule window outside scalar-projected SMT fragment",
        );
    };
    if query.contradictory() {
        return RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unreachable,
            "contradictory scalar guards",
        );
    }
    let Some(script) = query.premises_only_script() else {
        return RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unknown,
            "no SMT guards generated for rule window",
        );
    };
    if !z3_available() {
        return RuleWindowVerdict::inconclusive("z3 binary not available on PATH".to_owned());
    }
    match run_z3(&script) {
        Ok(Z3Outcome::Unsat) => RuleWindowVerdict::decided(
            RuleWindowProofStatus::Unreachable,
            if abstracted {
                "proved unreachable by Z3 (sound scalar-tape projection)"
            } else {
                "proved unreachable by Z3"
            },
        ),
        Ok(Z3Outcome::Sat(model)) => {
            if abstracted {
                // Invariant I-8: UF-abstracted or scalar-projected SAT models are NEVER verified
                // witnesses — return Unknown so downstream never trusts a spurious UF model!
                RuleWindowVerdict::decided(
                    RuleWindowProofStatus::Unknown,
                    "UF/projected SAT model rejected (not a verified witness)",
                )
            } else {
                RuleWindowVerdict::decided(
                    RuleWindowProofStatus::ReachableHint,
                    format!("reachable hint: {model}"),
                )
            }
        }
        Ok(Z3Outcome::Unknown(msg)) => RuleWindowVerdict::inconclusive(format!("z3 unknown: {msg}")),
        Ok(Z3Outcome::ToolError(msg)) => {
            RuleWindowVerdict::inconclusive(format!("z3 tool error: {msg}"))
        }
        Err(err) => RuleWindowVerdict::inconclusive(format!("z3 failed: {err}")),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedRuleWindowVerdict {
    status: RuleWindowProofStatus,
    detail: String,
}

/// Cached version of [`check_rule_window_reachability`] keyed by the machine's transitive World-1
/// digest, `(machine, rule_a, rule_b)`, the resolved `z3` path and version, `Z3_ENC_VERSION`,
/// and `Z3_DEFAULT_RLIMIT`.
///
/// Reuses `cache` when provided; falls back to direct Z3 execution when `cache` is `None`.
/// Solver `unknown`, tool errors, and an unavailable `z3` are never cached.
#[must_use]
pub fn check_rule_window_reachability_cached(
    core: &CoreProgram,
    table: &CoreDigestTable,
    machine: &str,
    rule_a: &str,
    rule_b: &str,
    cache: Option<&dyn ArtifactCache>,
    toolchain: &ToolchainId,
) -> (RuleWindowProofStatus, String) {
    let Some(cache) = cache else {
        return check_rule_window_reachability(core, machine, rule_a, rule_b);
    };
    let z3_identity = resolved_z3_identity();
    let mut normalized_tc = toolchain.clone();
    normalized_tc.z3_version =
        kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
    let key = Z3RuleWindowKey {
        machine_digest: table
            .defs
            .get(&(DeclNamespace::Machine, machine.to_owned()))
            .map_or(table.world1_digest, |d| d.transitive),
        machine,
        rule_a,
        rule_b,
        z3_identity: &z3_identity,
        encoding_version: Z3_ENC_VERSION,
        resource_limit: Z3_DEFAULT_RLIMIT,
    }
    .to_cache_key(normalized_tc);
    if let Ok(Some(digest)) = cache.get_ref(Z3_RULE_WINDOW_REF_NAMESPACE, &key)
        && let Ok(Some(blob)) = cache.get_blob(&digest)
        && blob.kind == CacheArtifactKind::Z3Proof
        && blob.schema == Z3_RULE_WINDOW_SCHEMA
        && let Ok(cached) = serde_json::from_slice::<CachedRuleWindowVerdict>(&blob.payload)
    {
        return (cached.status, cached.detail);
    }

    let RuleWindowVerdict {
        status,
        detail,
        cacheable,
    } = rule_window_verdict(core, machine, rule_a, rule_b);
    if !cacheable {
        return (status, detail);
    }
    let payload = CachedRuleWindowVerdict {
        status,
        detail: detail.clone(),
    };
    if let Ok(bytes) = serde_json::to_vec(&payload)
        && let Ok(lease) = cache.acquire_lease(Z3_RULE_WINDOW_REF_NAMESPACE)
    {
        if let Ok(digest) =
            cache.put_blob(CacheArtifactKind::Z3Proof, Z3_RULE_WINDOW_SCHEMA, &[], &bytes)
        {
            let _ = cache.put_ref(Z3_RULE_WINDOW_REF_NAMESPACE, &key, digest);
        }
        drop(lease);
    }
    (status, detail)
}

/// Returns `true` if `expr` references the given World-1 symbol name (function, machine,
/// qualified namespace, or type constructor), preventing vacuous unrelated laws like
/// `law trivial: true;` from claiming `standing = "proved"` on an unrelated waiver.
fn expr_references_symbol(expr: &Expr, symbol: &str) -> bool {
    let direct = match expr {
        Expr::Call { callee, .. } => callee == symbol,
        Expr::QualCall { ns, op, .. } => ns == symbol || op == symbol,
        Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } => machine == symbol,
        Expr::MethodCall { method, .. } => method == symbol,
        Expr::CtorStruct {
            enum_name, variant, ..
        } => enum_name == symbol || variant == symbol,
        Expr::StructLit { name, .. } => name == symbol,
        _ => false,
    };
    if direct {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_references_symbol(child, symbol) {
            found = true;
        }
    });
    found
}

/// Returns `true` if `expr` references a grammar `G` (via `G` itself, any synthesized `G_*`
/// operation, or an optional AST/nonterminal/token `symbol`).
fn expr_references_grammar(expr: &Expr, grammar: &str, symbol: Option<&str>) -> bool {
    let direct = match expr {
        Expr::Call { callee, .. } => {
            callee == grammar
                || callee
                    .strip_prefix(grammar)
                    .is_some_and(|r| r.starts_with('_'))
                || symbol.is_some_and(|s| callee == s)
        }
        Expr::QualCall { ns, op, .. } => {
            ns == grammar || op == grammar || symbol.is_some_and(|s| ns == s || op == s)
        }
        Expr::CtorStruct {
            enum_name, variant, ..
        } => {
            enum_name == grammar
                || variant == grammar
                || symbol.is_some_and(|s| enum_name == s || variant == s)
        }
        Expr::StructLit { name, .. } => name == grammar || symbol.is_some_and(|s| name == s),
        _ => false,
    };
    if direct {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_references_grammar(child, grammar, symbol) {
            found = true;
        }
    });
    found
}

/// Exact identifier prefix match for emitted/external Lean theorems (`<sym>_...` or exact `<sym>`),
/// preventing substring collisions such as `M` matching `Memory_step_sound` or `step` matching
/// `OtherMachine_step_sound`.
fn lean_theorem_targets_symbol(theorem_name: &str, symbol: &str) -> bool {
    theorem_name == symbol
        || theorem_name
            .strip_prefix(symbol)
            .is_some_and(|rest| rest.starts_with('_'))
}

/// Typed target of a `[[waiver]]` obligation for proof-standing target-relevance checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaiverTarget<'a> {
    /// Machine-scoped obligation (`rule::`, `rule_win::`, `effect_edge::`, `pool::`, `mcdc::rule::`, `non_vacuous::rule::`).
    Machine(&'a str),
    /// Function or effect-scoped obligation (`fn::`, `fn_arm::`, `fn_if::`, `bits::`, `call_edge::`, `effect::`, `mcdc::fn::`, `non_vacuous::fn::`).
    Fn(&'a str),
    /// Grammar-scoped obligation (`grammar_parse::`, `grammar_unparse::`, `syntax_path::`, `syntax_slot::`, `lr_error::`, `lr_non_assoc::`, `lex_prefix::`, `tok_boundary::`).
    Grammar {
        /// Owning grammar name.
        grammar: &'a str,
        /// Optional AST type / nonterminal / token symbol.
        symbol: Option<&'a str>,
    },
    /// Implication-law non-vacuity obligation (`law_antecedent::<L>`).
    /// Only a Z3 `proved` verdict for `L` itself proves non-vacuity of `L`'s antecedent.
    LawAntecedent(&'a str),
    /// Host formatter / lint obligation (`fmt_2d::`, `fmt-lr:`, `fmt-trivia:`, `fmt-hazard:`, `fmt-construct:`, `fmt-slot:`, `fmt-pair:`).
    /// Pure World-1 Z3/Lean laws do not prove host formatter obligations.
    Fmt,
    /// Unscoped check (legacy helper only).
    Unscoped,
}

/// Exhaustive proof-standing classification for a `[[waiver]]` entry (single source of truth
/// shared across `Item` and `Hub` waivers and all obligation families).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaiverProofStanding {
    /// No law cited, or cited law does not exist as a Core-IR law (and was not proved in Lean).
    Text,
    /// Cited law exists in Core-IR (non-`Runs`) but has not been proved for the waived target.
    Connected,
    /// Cited law is a `LawBody::Runs` property (checked dynamically on corpus runs, never `Proved`).
    CheckedOnRuns,
    /// Cited law/theorem is verified by Z3 (with I-8 `_init`/`_base` for `Steps`) or zero-`sorry`
    /// Lean and covers the waived target.
    Proved,
}

/// Single-source-of-truth decision table mapping `(law_name, target, z3_laws, lean_theorems)` to
/// [`WaiverProofStanding`].
#[must_use]
pub fn classify_waiver_proof_standing(
    core: &CoreProgram,
    law_name: Option<&str>,
    target: WaiverTarget<'_>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> WaiverProofStanding {
    let Some(law_name) = law_name else {
        return WaiverProofStanding::Text;
    };
    if is_law_proved_for_waiver_kind(core, law_name, target, z3_laws, lean_theorems) {
        return WaiverProofStanding::Proved;
    }
    match core.laws.iter().find(|l| l.name == law_name) {
        Some(law) if matches!(law.body, LawBody::Runs { .. }) => WaiverProofStanding::CheckedOnRuns,
        Some(_) => WaiverProofStanding::Connected,
        None => WaiverProofStanding::Text,
    }
}

/// Checks whether `law_name` qualifies for `standing = "proved"` on a `[[waiver]]` with typed
/// [`WaiverTarget`] (Invariant I-8).
///
/// Strictly requires:
/// 1. Target relevance (no unrelated `law trivial: true;`, no cross-machine inheritance across
///    `refines`/`override`, no World-1 Z3 law claiming `Proved` on host formatter waivers, and
///    exact prefix boundary matching for external Lean theorems), AND
/// 2. EITHER a kernel-verified zero-`sorry` Lean theorem (`status == "proved" && zero_sorry`), OR
///    a non-vacuous Z3 `status == "proved"` verdict (with an accompanying `_init` / `_base` proof
///    for inductive `LawBody::Steps` laws).
///
/// NEVER accepts `QuickCheck` PBT (`obligations::Check::Passed`) or `LawBody::Runs`.
/// Generic auto-emitted Lean structural theorems (`_step_sound`, `_deterministic`, `_fuel_mono`,
/// `_roundtrip`, etc.) do not prove user-authored `law` declarations or reachability/waiver
/// obligations on specific machines, functions, or grammars.
fn is_generic_emitted_lean_kind(kind: &str) -> bool {
    matches!(
        kind,
        "step-soundness"
            | "step-completeness"
            | "determinism"
            | "fuel-monotonicity"
            | "readonly-input"
            | "readonly-step"
            | "readonly-star"
            | "codec-canonical"
            | "codec-roundtrip"
    )
}

/// Returns `true` iff `law_name` is backed by a verified Lean or Z3 proof that actually covers
/// the waived `target` (never crediting unrelated laws or generic emitted Lean theorems).
#[must_use]
pub fn is_law_proved_for_waiver_kind(
    core: &CoreProgram,
    law_name: &str,
    target: WaiverTarget<'_>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> bool {
    if target == WaiverTarget::Fmt {
        return false;
    }
    if let WaiverTarget::LawAntecedent(waived_law) = target {
        // `law_antecedent::<L>` checks non-vacuity of `L`'s antecedent, which ONLY Z3 verifies
        // (Lean proves vacuous implications, and another law on the same machine proves nothing
        // about `L`'s antecedent). Grant `Proved` strictly when `law_name == L` AND Z3 proved `L`.
        return law_name == waived_law
            && z3_laws
                .iter()
                .any(|l| l.law_name == waived_law && l.status == "proved");
    }
    let core_law = core.laws.iter().find(|l| l.name == law_name);

    let target_relevant = |law: &super::core_ir::LawDecl| -> bool {
        match target {
            WaiverTarget::Machine(tm) => match &law.body {
                LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => machine == tm,
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                    expr_references_symbol(e, tm)
                }
            },
            WaiverTarget::Fn(tf) => match &law.body {
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                    expr_references_symbol(e, tf)
                }
                LawBody::Steps { body, .. } => expr_references_symbol(body, tf),
                LawBody::Runs { .. } => false,
            },
            WaiverTarget::Grammar { grammar, symbol } => match &law.body {
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                    expr_references_grammar(e, grammar, symbol)
                }
                LawBody::Steps { body, .. } => expr_references_grammar(body, grammar, symbol),
                LawBody::Runs { .. } => false,
            },
            WaiverTarget::LawAntecedent(_) | WaiverTarget::Fmt => false,
            WaiverTarget::Unscoped => true,
        }
    };

    // 1. Kernel-verified Lean theorem (`zero_sorry == true`, `status == "proved"`).
    if lean_theorems.iter().any(|t| {
        t.theorem_name == law_name
            && t.status == "proved"
            && t.zero_sorry
            && !(is_generic_emitted_lean_kind(&t.kind)
                && (core_law.is_some() || target != WaiverTarget::Unscoped))
    }) {
        if let Some(law) = core_law {
            if matches!(law.body, LawBody::Runs { .. })
                || z3_laws
                    .iter()
                    .any(|l| l.law_name == law_name && l.status == "refuted")
            {
                return false;
            }
            return target_relevant(law);
        }
        return match target {
            WaiverTarget::Machine(tm) => lean_theorem_targets_symbol(law_name, tm),
            WaiverTarget::Fn(tf) => lean_theorem_targets_symbol(law_name, tf),
            WaiverTarget::Grammar { grammar, symbol } => {
                lean_theorem_targets_symbol(law_name, grammar)
                    || symbol.is_some_and(|s| lean_theorem_targets_symbol(law_name, s))
            }
            WaiverTarget::LawAntecedent(_) | WaiverTarget::Fmt => false,
            WaiverTarget::Unscoped => true,
        };
    }

    // 2. Non-vacuous Z3 `status == "proved"` row (must NOT be an ungrounded `Steps` invariant).
    let z3_proved = z3_laws
        .iter()
        .any(|l| l.law_name == law_name && l.status == "proved");
    if !z3_proved {
        return false;
    }
    let Some(law) = core_law else {
        return false;
    };
    if !target_relevant(law) {
        return false;
    }
    match &law.body {
        LawBody::Expr(_) | LawBody::ForallVal { .. } => true,
        LawBody::Steps { .. } => {
            // Invariant I-8: A 1-step `M::steps` law proves transition preservation only;
            // to grant `standing = "proved"` for unreachability, it must also be backed by a
            // separate base-case law (`<law_name>_init` or `<law_name>_base`) proved by Z3 that
            // is itself an `Expr`/`ForallVal` law referencing the same target!
            let init_names = [format!("{law_name}_init"), format!("{law_name}_base")];
            init_names.iter().any(|iname| {
                z3_laws
                    .iter()
                    .any(|l| l.law_name == *iname && l.status == "proved")
                    && core.laws.iter().any(|l| {
                        l.name == *iname
                            && matches!(l.body, LawBody::Expr(_) | LawBody::ForallVal { .. })
                            && target_relevant(l)
                    })
            })
        }
        LawBody::Runs { .. } => false,
    }
}

/// Checks whether `law_name` qualifies for `standing = "proved"` on a `[[waiver]]` targeting
/// `target_machine` / `target_fn` (Invariant I-8).
#[must_use]
pub fn is_law_proved_for_waiver_target(
    core: &CoreProgram,
    law_name: &str,
    target_machine: Option<&str>,
    target_fn: Option<&str>,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> bool {
    let target = match (target_machine, target_fn) {
        (Some(tm), _) => WaiverTarget::Machine(tm),
        (None, Some(tf)) => WaiverTarget::Fn(tf),
        (None, None) => WaiverTarget::Unscoped,
    };
    is_law_proved_for_waiver_kind(core, law_name, target, z3_laws, lean_theorems)
}

/// Checks an ad-hoc `law` expression or declaration against `core` using bounded live Z3.
///
/// Parses `req.law_expr` (wrapping bare law expressions in `law __kayo_try_law: <law_expr>;`,
/// or parsing as-is when starting with `law `), lowers the transient `LawDecl` against `core`'s
/// declarations, and discharges it under a bounded `rlimit`
/// (`req.rlimit.unwrap_or(500_000).clamp(1, 5_000_000)`).
///
/// # Errors
///
/// Returns [`IdeProviderError::SpecError`] on malformed syntax or static type/elaboration refusal.
pub fn try_law_on_core(
    core: &CoreProgram,
    req: &TryLawRequest,
) -> Result<TryLawVerdict, IdeProviderError> {
    try_law_on_core_with_source(core, None, req, &CancelToken::new())
}

/// Checks an ad-hoc `law` expression or declaration against `core` (with optional single-file
/// `spec_source` and cooperative [`CancelToken`]) using bounded live Z3.
///
/// # Errors
///
/// Returns [`IdeProviderError::Cancelled`] if cancelled or [`IdeProviderError::SpecError`] on
/// malformed syntax or static type/elaboration refusal.
pub fn try_law_on_core_with_source(
    core: &CoreProgram,
    spec_source: Option<&str>,
    req: &TryLawRequest,
    cancel: &CancelToken,
) -> Result<TryLawVerdict, IdeProviderError> {
    try_law_on_core_with_context(core, spec_source, None, None, req, cancel)
}

/// Checks an ad-hoc `law` expression or declaration against `core` (with optional `spec_source`,
/// multi-file `entry_path`, optional `confined_root`, and cooperative [`CancelToken`]) using
/// bounded live Z3.
///
/// When `entry_path` is provided, the transient law is appended to the entry module via
/// [`crate::lang::load_and_elaborate_with_overrides_confined`], preserving multi-file imports,
/// premises, and machines while honoring `confined_root`.
///
/// # Errors
///
/// Returns [`IdeProviderError::Cancelled`] if cancelled or [`IdeProviderError::SpecError`] on
/// malformed syntax or static type/elaboration refusal.
pub fn try_law_on_core_with_context(
    core: &CoreProgram,
    spec_source: Option<&str>,
    entry_path: Option<&std::path::Path>,
    confined_root: Option<&std::path::Path>,
    req: &TryLawRequest,
    cancel: &CancelToken,
) -> Result<TryLawVerdict, IdeProviderError> {
    if cancel.is_cancelled() {
        return Err(IdeProviderError::Cancelled);
    }
    let mut law_decl = parse_transient_law(&req.law_expr)?;
    let original_name = law_decl.name.clone();
    let transient_name = fresh_try_law_name(core);
    law_decl.name.clone_from(&transient_name);

    let (combined, effective_name) = elaborate_transient_law(
        core,
        spec_source,
        entry_path,
        confined_root,
        &req.law_expr,
        &original_name,
        law_decl,
    )?;
    if cancel.is_cancelled() {
        return Err(IdeProviderError::Cancelled);
    }

    let program = z3_program(&combined).map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    let smt_plan = lower_smt_plan(&program);
    let Some(smt_law) = smt_plan.laws.iter().find(|l| l.name == effective_name) else {
        return Ok(TryLawVerdict {
            status: "unknown".to_owned(),
            detail: Some("law was not lowered to SMT".to_owned()),
            counterexample: None,
        });
    };

    if !z3_available() {
        return Ok(TryLawVerdict {
            status: "tool_error".to_owned(),
            detail: Some("z3 binary not found on PATH".to_owned()),
            counterexample: None,
        });
    }

    let rlimit = u64::from(
        req.rlimit
            .unwrap_or(TRY_LAW_DEFAULT_RLIMIT)
            .clamp(1, TRY_LAW_MAX_RLIMIT),
    );
    let mut session = Z3Session::new();
    let (mut entry, mut witness) =
        match discharge_detailed(&mut session, &program, smt_law, Some(rlimit)) {
            Ok(res) => res,
            Err(err) => {
                return Ok(TryLawVerdict {
                    status: "tool_error".to_owned(),
                    detail: Some(err.to_string()),
                    counterexample: None,
                });
            }
        };

    if matches!(entry.status, LawProofStatus::Proved | LawProofStatus::Refuted)
        && let Some(early) = apply_try_law_non_vacuity(
            &mut session,
            &program,
            &effective_name,
            rlimit,
            cancel,
            &mut entry,
            &mut witness,
        )?
    {
        return Ok(early);
    }

    let status = match entry.status {
        LawProofStatus::Proved => "proved",
        LawProofStatus::Refuted => "refuted",
        LawProofStatus::Unknown => "unknown",
        LawProofStatus::ToolError => "tool_error",
        LawProofStatus::SoundnessFault => "soundness_fault",
    };
    let counterexample = if entry.status == LawProofStatus::Refuted {
        witness.or_else(|| entry.detail.clone())
    } else {
        None
    };
    Ok(TryLawVerdict {
        status: status.to_owned(),
        detail: entry.detail,
        counterexample,
    })
}

fn apply_try_law_non_vacuity(
    session: &mut Z3Session,
    program: &CoreProgram,
    effective_name: &str,
    rlimit: u64,
    cancel: &CancelToken,
    entry: &mut LawProofEntry,
    witness: &mut Option<String>,
) -> Result<Option<TryLawVerdict>, IdeProviderError> {
    if cancel.is_cancelled() {
        return Err(IdeProviderError::Cancelled);
    }
    let smt_plan = lower_smt_plan(program);
    let assumed_others: BTreeSet<String> = smt_plan
        .laws
        .iter()
        .filter(|l| l.name != effective_name)
        .map(|l| l.name.clone())
        .collect();
    let verdicts = match non_vacuity_with_rlimit(
        session,
        None,
        program,
        &assumed_others,
        Some(rlimit),
    ) {
        Ok(verdicts) => verdicts,
        Err(err) => {
            return Ok(Some(TryLawVerdict {
                status: "tool_error".to_owned(),
                detail: Some(err.to_string()),
                counterexample: None,
            }));
        }
    };
    let needs_non_vacuity = smt_law_decl(program, effective_name)
        .is_some_and(|decl| law_needs_non_vacuity(program, decl));
    match verdicts.get(effective_name) {
        Some(verdict) => {
            if matches!(verdict, NonVacuity::Vacuous(_)) {
                *witness = None;
            }
            fold_non_vacuity_entry(entry, verdict);
            Ok(None)
        }
        None if needs_non_vacuity => Ok(Some(TryLawVerdict {
            status: "unknown".to_owned(),
            detail: Some(format!(
                "{NON_VACUITY_UNVERIFIED}: transient law absent from non-vacuity verdicts"
            )),
            counterexample: None,
        })),
        None => Ok(None),
    }
}

fn parse_transient_law(law_expr: &str) -> Result<ast::LawDecl, IdeProviderError> {
    let trimmed = law_expr.trim();
    if trimmed.is_empty() {
        return Err(IdeProviderError::SpecError(
            "empty law expression".to_owned(),
        ));
    }
    let starts_with_law_kw = trimmed
        .strip_prefix("law")
        .is_some_and(|rest| rest.starts_with(char::is_whitespace));
    let source = if starts_with_law_kw {
        Cow::Borrowed(trimmed)
    } else {
        let body = trimmed.strip_suffix(';').unwrap_or(trimmed).trim();
        if body.is_empty() {
            return Err(IdeProviderError::SpecError(
                "empty law expression".to_owned(),
            ));
        }
        Cow::Owned(format!("law __kayo_try_law: {body};"))
    };
    let parsed =
        parse_program(&source).map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    if !parsed.tests.is_empty() || parsed.items.len() != 1 {
        return Err(IdeProviderError::SpecError(
            "try_law expects a single `law` declaration or expression".to_owned(),
        ));
    }
    match parsed.items.into_iter().next() {
        Some(ast::TopItem::Law(law)) if !law.is_premise => Ok(law),
        Some(ast::TopItem::Law(_)) => Err(IdeProviderError::SpecError(
            "try_law requires a `law` obligation, not a `premise`".to_owned(),
        )),
        _ => Err(IdeProviderError::SpecError(
            "try_law expects a `law` declaration or expression".to_owned(),
        )),
    }
}

fn fresh_try_law_name(core: &CoreProgram) -> String {
    let base = "__kayo_try_law";
    let smt_plan = lower_smt_plan(core);
    let taken = |name: &str| {
        core.laws.iter().any(|l| l.name == name) || smt_plan.laws.iter().any(|l| l.name == name)
    };
    if !taken(base) {
        return base.to_owned();
    }
    let mut idx = 0_u32;
    loop {
        let candidate = format!("{base}_{idx}");
        if !taken(&candidate) {
            return candidate;
        }
        idx = idx.saturating_add(1);
    }
}

fn format_renamed_transient_law(
    raw_law_expr: &str,
    original_name: &str,
    transient_name: &str,
) -> String {
    let trimmed = raw_law_expr.trim();
    if let Some(after_kw) = trimmed
        .strip_prefix("law")
        .filter(|rest| rest.starts_with(char::is_whitespace))
    {
        let after_ws = after_kw.trim_start();
        if let Some(rest) = after_ws.strip_prefix(original_name) {
            return format!("law {transient_name}{rest}");
        }
    }
    let body = trimmed.strip_suffix(';').unwrap_or(trimmed).trim();
    format!("law {transient_name}: {body};")
}

fn elaborate_transient_law_from_entry(
    path: &std::path::Path,
    confined_root: Option<&std::path::Path>,
    spec_source: Option<&str>,
    raw_law_expr: &str,
    original_name: &str,
    transient_name: &str,
) -> Result<(Box<CoreProgram>, String), IdeProviderError> {
    let base_source = match spec_source {
        Some(src) => src.to_owned(),
        None => std::fs::read_to_string(path).map_err(|e| {
            IdeProviderError::SpecError(format!(
                "failed to read entry spec `{}`: {e}",
                path.display()
            ))
        })?,
    };
    let renamed = format_renamed_transient_law(raw_law_expr, original_name, transient_name);
    let combined_source = format!("{base_source}\n{renamed}\n");
    let mut overrides = BTreeMap::new();
    overrides.insert(path.to_path_buf(), combined_source.clone());
    if let Ok(canon) = std::fs::canonicalize(path) {
        overrides.insert(canon, combined_source);
    }
    let (_, combined) =
        crate::lang::load_and_elaborate_with_overrides_confined(path, &overrides, confined_root)
            .map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    let effective_name = combined
        .laws
        .iter()
        .rev()
        .find(|l| {
            l.name == transient_name
                || combined.decl_modules.source_name(&l.name) == transient_name
        })
        .map(|l| l.name.clone())
        .ok_or_else(|| {
            IdeProviderError::SpecError(
                "transient law missing after multi-file elaboration".to_owned(),
            )
        })?;
    Ok((Box::new(combined), effective_name))
}

fn elaborate_transient_law_from_source(
    source: &str,
    law_decl: ast::LawDecl,
) -> Result<Option<Box<CoreProgram>>, IdeProviderError> {
    let Ok(mut prog) = parse_program(source) else {
        return Ok(None);
    };
    if prog
        .items
        .iter()
        .any(|i| matches!(i, ast::TopItem::Import { .. } | ast::TopItem::UseLawGroup(_)))
    {
        return Ok(None);
    }
    prog.items.push(ast::TopItem::Law(law_decl));
    let combined = check_and_elaborate(&prog)
        .map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    Ok(Some(Box::new(combined)))
}

fn elaborate_transient_law_from_stub(
    core: &CoreProgram,
    transient_name: &str,
    law_decl: ast::LawDecl,
) -> Result<Box<CoreProgram>, IdeProviderError> {
    let stub = stub_program_from_core(core, law_decl);
    let stub_core =
        check_and_elaborate(&stub).map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    let lowered = stub_core
        .laws
        .iter()
        .find(|l| l.name == transient_name)
        .cloned()
        .ok_or_else(|| {
            IdeProviderError::SpecError("transient law missing after elaboration".to_owned())
        })?;
    let combined = reseal_scratch(core, |d| d.laws.push(lowered))
        .map_err(|e| IdeProviderError::SpecError(e.to_string()))?;
    Ok(Box::new(combined))
}

fn elaborate_transient_law(
    core: &CoreProgram,
    spec_source: Option<&str>,
    entry_path: Option<&std::path::Path>,
    confined_root: Option<&std::path::Path>,
    raw_law_expr: &str,
    original_name: &str,
    law_decl: ast::LawDecl,
) -> Result<(Box<CoreProgram>, String), IdeProviderError> {
    let transient_name = law_decl.name.clone();
    if let Some(path) = entry_path {
        return elaborate_transient_law_from_entry(
            path,
            confined_root,
            spec_source,
            raw_law_expr,
            original_name,
            &transient_name,
        );
    }
    if let Some(source) = spec_source
        && let Some(combined) = elaborate_transient_law_from_source(source, law_decl.clone())?
    {
        return Ok((combined, transient_name));
    }
    let combined = elaborate_transient_law_from_stub(core, &transient_name, law_decl)?;
    Ok((combined, transient_name))
}

fn stub_undef_expr() -> ast::Expr {
    let sp = Span::default();
    ast::Expr::Call {
        explicit_type_args: Vec::new(),
        callee: "undef".to_owned(),
        args: vec![ast::Expr::Str("stub".to_owned(), sp)],
        span: sp,
    }
}

fn stub_generic_param(p: &super::core_ir::CoreGenericParam) -> ast::GenericParam {
    let sp = Span::default();
    match p {
        super::core_ir::CoreGenericParam::Type { name, abi_bound } => ast::GenericParam::Type {
            name: name.clone(),
            abi_bound: abi_bound.clone(),
            span: sp,
        },
        super::core_ir::CoreGenericParam::ConstNat { name, min } => ast::GenericParam::ConstNat {
            name: name.clone(),
            min: *min,
            span: sp,
        },
        super::core_ir::CoreGenericParam::RefBound {
            name,
            impl_ty,
            spec_ty,
        } => ast::GenericParam::RefBound {
            name: name.clone(),
            impl_ty: impl_ty.clone(),
            spec_ty: spec_ty.clone(),
            span: sp,
        },
    }
}

fn stub_named_const_expr(name: &str, core: &CoreProgram, depth: usize) -> Option<ast::Expr> {
    let sp = Span::default();
    if let Some(s) = core.structs.iter().find(|s| s.name == name) {
        let fields = s
            .fields
            .iter()
            .map(|f| {
                stub_const_expr(&f.ty, core, depth + 1).map(|val| (f.name.clone(), val))
            })
            .collect::<Option<Vec<_>>>()?;
        return Some(ast::Expr::StructLit {
            explicit_type_args: Vec::new(),
            name: s.name.clone(),
            base: None,
            fields,
            span: sp,
        });
    }
    let e = core.enums.iter().find(|e| e.name == name)?;
    for v in &e.variants {
        match &v.kind {
            super::core_ir::VariantKind::Unit => {
                return Some(ast::Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: e.name.clone(),
                    op: v.name.clone(),
                    args: None,
                    span: sp,
                });
            }
            super::core_ir::VariantKind::Tuple(tys) => {
                if let Some(vals) = tys
                    .iter()
                    .map(|t| stub_const_expr(t, core, depth + 1))
                    .collect::<Option<Vec<_>>>()
                {
                    return Some(ast::Expr::QualCall {
                        explicit_type_args: Vec::new(),
                        ns: e.name.clone(),
                        op: v.name.clone(),
                        args: Some(vals),
                        span: sp,
                    });
                }
            }
            super::core_ir::VariantKind::Struct(fs) => {
                if let Some(vals) = fs
                    .iter()
                    .map(|f| {
                        stub_const_expr(&f.ty, core, depth + 1).map(|val| (f.name.clone(), val))
                    })
                    .collect::<Option<Vec<_>>>()
                {
                    return Some(ast::Expr::CtorStruct {
                        explicit_type_args: Vec::new(),
                        enum_name: e.name.clone(),
                        variant: v.name.clone(),
                        fields: vals,
                        span: sp,
                    });
                }
            }
        }
    }
    None
}

fn stub_const_expr(ty: &TypeExpr, core: &CoreProgram, depth: usize) -> Option<ast::Expr> {
    let sp = Span::default();
    if depth > 8 {
        return None;
    }
    match ty {
        TypeExpr::Unit => Some(ast::Expr::Unit(sp)),
        TypeExpr::Bool => Some(ast::Expr::Bool(false, sp)),
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => Some(ast::Expr::Int(0, sp)),
        TypeExpr::F32 => Some(ast::Expr::Float("0.0f32".to_owned(), sp)),
        TypeExpr::F64 => Some(ast::Expr::Float("0.0f64".to_owned(), sp)),
        TypeExpr::Str => Some(ast::Expr::Str(String::new(), sp)),
        TypeExpr::Bytes => Some(ast::Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Bytes".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        }),
        TypeExpr::Option(_) => Some(ast::Expr::None(sp)),
        TypeExpr::List(_) => Some(ast::Expr::List(Vec::new(), sp)),
        TypeExpr::Map(_, _) => Some(ast::Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Map".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        }),
        TypeExpr::Set(_) => Some(ast::Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Set".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        }),
        TypeExpr::Result(ok_ty, err_ty) => stub_const_expr(ok_ty, core, depth + 1)
            .map(|v| ast::Expr::Ok(Box::new(v), sp))
            .or_else(|| {
                stub_const_expr(err_ty, core, depth + 1).map(|v| ast::Expr::Err(Box::new(v), sp))
            }),
        TypeExpr::Tuple(a, b, is_tail) => Some(ast::Expr::Tuple(
            Box::new(stub_const_expr(a, core, depth + 1)?),
            Box::new(stub_const_expr(b, core, depth + 1)?),
            *is_tail,
            sp,
        )),
        TypeExpr::Named(name, args) if args.is_empty() => stub_named_const_expr(name, core, depth),
        TypeExpr::MachineStates(machine, _) => stub_const_expr(machine, core, depth),
        TypeExpr::Trace(_)
        | TypeExpr::Pool(_)
        | TypeExpr::Named(..)
        | TypeExpr::ConstNat(_) => None,
    }
}

fn stub_variant(v: &super::core_ir::VariantDecl) -> ast::VariantDecl {
    let sp = Span::default();
    let kind = match &v.kind {
        super::core_ir::VariantKind::Unit => ast::VariantKind::Unit,
        super::core_ir::VariantKind::Tuple(ts) => {
            ast::VariantKind::Tuple(ts.iter().map(TypeExpr::erased_states).collect())
        },
        super::core_ir::VariantKind::Struct(fs) => ast::VariantKind::Struct(
            fs.iter()
                .map(|f| ast::FieldDecl {
                    name: f.name.clone(),
                    ty: f.ty.erased_states(),
                    span: sp,
                })
                .collect(),
        ),
    };
    ast::VariantDecl {
        name: v.name.clone(),
        is_terminal: v.is_terminal,
        kind,
        span: sp,
    }
}

fn stub_params(params: &[super::core_ir::Param]) -> Vec<ast::Param> {
    let sp = Span::default();
    params
        .iter()
        .map(|p| ast::Param {
            name: p.name.clone(),
            ty: p.ty.erased_states(),
            span: sp,
        })
        .collect()
}

fn stub_iface_decl(iface: &super::core_ir::CoreIface, kind: ast::IfaceKind) -> ast::HookDecl {
    let sp = Span::default();
    ast::HookDecl {
        name: iface.name.clone(),
        kind,
        generic_params: iface
            .generic_params
            .iter()
            .map(stub_generic_param)
            .collect(),
        fns: iface
            .fns
            .iter()
            .map(|f| ast::HookFnSig {
                name: f.name.clone(),
                params: stub_params(&f.params),
                ret_ty: f.ret_ty.erased_states(),
                span: sp,
            })
            .collect(),
        rules: iface
            .rules
            .iter()
            .map(|r| ast::AbiRuleSig {
                name: r.name.clone(),
                params: stub_params(&r.params),
                ret_ty: r.ret_ty.as_ref().map(TypeExpr::erased_states),
                span: sp,
            })
            .collect(),
        laws: Vec::new(),
        span: sp,
    }
}

fn stub_machine_decl(m: &super::core_ir::CoreMachine) -> ast::MachineDecl {
    let sp = Span::default();
    let mut m_items = Vec::new();
    if !m.tapes.is_empty() {
        m_items.push(ast::MachineItem::Tapes(
            m.tapes
                .iter()
                .map(|t| ast::TapeDecl::Field {
                    name: t.name.clone(),
                    readonly: t.readonly,
                    ty: t.ty.erased_states(),
                    span: sp,
                })
                .collect(),
            sp,
        ));
    }
    if !m.states.is_empty() {
        m_items.push(ast::MachineItem::States(
            m.states.iter().map(stub_variant).collect(),
            sp,
        ));
    }
    ast::MachineDecl {
        name: m.name.clone(),
        generic_params: m.generic_params.iter().map(stub_generic_param).collect(),
        ifaces: Vec::new(),
        hooks: m.hooks.clone(),
        emits: m.emits.as_ref().map(TypeExpr::erased_states),
        items: m_items,
        stuck: Vec::new(),
        span: sp,
    }
}

fn stub_program_from_core(core: &CoreProgram, law_decl: ast::LawDecl) -> ast::Program {
    let sp = Span::default();
    let mut items = Vec::new();

    for s in &core.structs {
        items.push(ast::TopItem::Struct(ast::StructDecl {
            name: s.name.clone(),
            linearity: ast::Linearity::Copyable,
            generic_params: s.generic_params.iter().map(stub_generic_param).collect(),
            fields: s
                .fields
                .iter()
                .map(|f| ast::FieldDecl {
                    name: f.name.clone(),
                    ty: f.ty.erased_states(),
                    span: sp,
                })
                .collect(),
            span: sp,
        }));
    }
    for e in &core.enums {
        items.push(ast::TopItem::Enum(ast::EnumDecl {
            name: e.name.clone(),
            generic_params: e.generic_params.iter().map(stub_generic_param).collect(),
            variants: e.variants.iter().map(stub_variant).collect(),
            span: sp,
        }));
    }
    for c in &core.consts {
        if let Some(value) = stub_const_expr(&c.ty, core, 0) {
            items.push(ast::TopItem::Const {
                name: c.name.clone(),
                ty: c.ty.erased_states(),
                value,
                span: sp,
            });
        }
    }
    for h in &core.hooks {
        items.push(ast::TopItem::Effect(stub_iface_decl(
            h,
            ast::IfaceKind::Effect,
        )));
    }
    for a in &core.abis {
        items.push(ast::TopItem::Abi(stub_iface_decl(a, ast::IfaceKind::Abi)));
    }
    for r in &core.relations {
        items.push(ast::TopItem::Relation(ast::RelationDecl {
            name: r.name.clone(),
            params: stub_params(&r.params),
            proof_only: r.proof_only,
            span: sp,
        }));
    }
    for f in &core.fns {
        if f.origin == FnOrigin::Synthesized {
            continue;
        }
        items.push(ast::TopItem::Fn(Box::new(ast::FnDecl {
            name: f.name.clone(),
            generic_params: f.generic_params.iter().map(stub_generic_param).collect(),
            is_transparent: f.is_transparent,
            is_partial: f.is_partial,
            decreases: None,
            requires: None,
            params: stub_params(&f.params),
            ret_ty: f.ret_ty.erased_states(),
            body: stub_undef_expr(),
            span: sp,
        })));
    }
    for m in &core.machines {
        items.push(ast::TopItem::Machine(stub_machine_decl(m)));
    }
    items.push(ast::TopItem::Law(law_decl));

    ast::Program {
        items,
        tests: Vec::new(),
        modules: Vec::new(),
        decl_modules: ast::DeclModules::default(),
        pub_decls: BTreeSet::new(),
    }
}

/// Checks whether `law_name` qualifies for `standing = "proved"` on an unscoped `[[waiver]]`
/// (Invariant I-8). Prefer [`is_law_proved_for_waiver_target`] whenever a machine/function scope
/// is known so unrelated laws cannot grant `standing = "proved"`.
#[must_use]
pub fn is_law_proved_for_waiver(
    core: &CoreProgram,
    law_name: &str,
    z3_laws: &[ProofLawRow],
    lean_theorems: &[ProofLeanRow],
) -> bool {
    is_law_proved_for_waiver_target(core, law_name, None, None, z3_laws, lean_theorems)
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use super::{
        LawProofEntry, LawProofStatus, ProveCache, ReplayOutcome, Z3_DEFAULT_RLIMIT, Z3_ENC_VERSION,
        Z3_RESET_FRAMING, Z3Outcome, Z3QueryOutcomeKey, Z3Session, cached_query,
        deterministic_script, discharge, lookup_cached_law_verdict, lookup_cached_outcome,
        lower_smt_plan, parse_z3_model, replay_counterexample_in_core_eval,
        prove_core_laws_with_z3, prove_core_laws_with_z3_cached, query_frame, run_z3,
        smt_part_digest, split_goal, store_cached_law_verdict, store_cached_outcome,
        z3_available, z3_law_cache_key, z3_query_cache_key, z3_spawns_on_this_thread,
        z3_version,
    };
    use super::{
        DeclNamespace, ProveReport, assumed_premises, law_premise_admission, prove_slice_with_z3,
        z3_program, z3_slice, abi_law_name, entry_non_vacuous,
    };
    use std::collections::BTreeSet;
    use crate::lang::cache::{MemoryCache, ToolchainId, Z3ObligationClass};
    use crate::lang::core_ir::CoreProgram;
    use crate::lang::elaborate_spec;

    const MIXED_SPEC: &str = r"
        fn bad_div(a: U8, b: U8) -> U8 { a / b }
        fn req_div(a: U64, b: U64) -> U64 requires b > 0 { a / b }
        machine M {
            tapes { x: Int, y: Int }
            rule a { x: v => 0 } where { requires v > 3; }
            rule b { y: v => 0 } where { requires v <= 3; }
        }
        machine N {
            tapes { x: Int }
            rule lo { x: v => 0 } where { requires v > 3; }
            rule hi { x: v => 1 } where { requires v < 2; }
        }
        law good_add: forall x: Int . x + 0 == x;
        law bad_gt: forall x: Int . x > 10;
        law implied: forall x: Int . (x > 5) ==> (x > 3);
        law impossible: forall x: Int . (x > 5 && x < 3) ==> (1 == 2);
    ";

    const FERMAT_CUBES_RLIMIT_1: &str = "(set-logic ALL)\n(set-option :rlimit 1)\n\
        (declare-const x Int)\n(declare-const y Int)\n(declare-const z Int)\n\
        (assert (and (> x 0) (> y 0) (> z 0)))\n\
        (assert (= (+ (* x x x) (* y y y)) (* z z z)))\n";

    const MALFORMED: &str = "(set-logic ALL)\n(assert kayo_undeclared_symbol)\n";

    /// Every SMT script a full `prove_core_laws_with_z3` batch may submit for `core`.
    fn obligation_scripts(core: &CoreProgram) -> Vec<String> {
        let smt = lower_smt_plan(core);
        let mut out = Vec::new();
        for law in &smt.laws {
            for (_, query) in law.cases.iter().flatten() {
                out.extend(query.intermediate_safety());
                out.push(query.script());
                out.extend(query.premises_only_script());
            }
        }
        for pair in &smt.pairs {
            if let Some(query) = &pair.query {
                out.push(query.script());
            }
        }
        for (_, query) in &smt.bounds {
            out.extend(query.bounds().into_iter().map(|(_, smt)| smt));
        }
        out
    }

    fn test_ctx<'a>(cache: &'a MemoryCache, tc: &'a ToolchainId) -> ProveCache<'a> {
        ProveCache {
            cache,
            toolchain: tc,
            table: elaborate_spec("law t: true;").expect("fixture").digest_table(),
            z3_identity: b"z3:test".to_vec(),
        }
    }

    #[test]
    fn query_key_binds_prefix_goal_and_reset_framing() {
        let prefix = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n";
        let goal = "(assert (not (< x 5)))\n";
        let script = format!("{prefix}{goal}");
        assert_eq!(split_goal(&script), (prefix, goal));
        assert_eq!(split_goal("(set-logic ALL)\n"), ("(set-logic ALL)\n", ""));
        // A nested `(assert` text is not a top-level goal command.
        assert_eq!(split_goal("  (assert true)\n"), ("  (assert true)\n", ""));

        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let ctx = test_ctx(&cache, &tc);
        let key = |s: &str| z3_query_cache_key(&ctx, Z3ObligationClass::Bound, s).digest();
        // Sibling bounds goals share the prefix yet never share a key.
        let sibling = format!("{prefix}(assert (not (> x (- 5))))\n");
        assert_ne!(key(&script), key(&sibling));
        // The same goal under a different solver context is a different obligation.
        let other_ctx = format!("(set-logic ALL)\n(declare-const x Int)\n{goal}");
        assert_ne!(key(&script), key(&other_ctx));
        // Moving a command across the prefix/goal boundary changes the key.
        let merged = format!("{prefix}(assert (and (not (< x 5)) true))\n");
        assert_ne!(key(&script), key(&merged));
        assert_eq!(key(&script), key(&format!("{prefix}{goal}")));

        let (p, g) = split_goal(&script);
        let base = Z3QueryOutcomeKey {
            class: Z3ObligationClass::Bound,
            encoding_version: Z3_ENC_VERSION,
            resource_limit: Z3_DEFAULT_RLIMIT,
            z3_identity: &ctx.z3_identity,
            prefix_digest: smt_part_digest(b"kayo-z3-prefix\0", p),
            goal_digest: smt_part_digest(b"kayo-z3-goal\0", g),
            framing_tag: Z3_RESET_FRAMING,
        };
        assert_eq!(base.to_cache_key(tc.clone()).digest(), key(&script));
        let incremental = Z3QueryOutcomeKey {
            framing_tag: b"kayo-z3-frame:push-pop:v1",
            ..base
        };
        assert_ne!(
            incremental.to_cache_key(tc.clone()).digest(),
            key(&script),
            "a verdict must not cross framings"
        );
    }

    #[test]
    fn submitted_smt_has_no_wall_clock_timeout_and_one_rlimit() {
        let core = elaborate_spec(MIXED_SPEC).expect("mixed fixture");
        let scripts = obligation_scripts(&core);
        assert!(scripts.len() >= 8, "{} scripts", scripts.len());
        let smt = lower_smt_plan(&core);
        assert!(!smt.pairs.is_empty() && !smt.bounds.is_empty());
        let rlimit = format!("(set-option :rlimit {Z3_DEFAULT_RLIMIT})");
        for script in &scripts {
            let frame = query_frame(script);
            assert!(!frame.contains(":timeout"), "{frame}");
            assert_eq!(frame.matches(rlimit.as_str()).count(), 1, "{frame}");
            assert!(frame.starts_with("(reset)\n") && frame.ends_with("(check-sat)\n"));
        }
        assert_eq!(
            deterministic_script("(set-logic ALL)\n(set-option :timeout 5000)\n(assert true)\n"),
            format!("{rlimit}\n(set-logic ALL)\n(assert true)\n")
        );
        let clean = "(set-option :rlimit 7)\n(assert true)\n";
        assert!(matches!(deterministic_script(clean), Cow::Borrowed(s) if s == clean));
        assert!(
            !deterministic_script("(set-option :smt.timeout 10)\n(set-option :rlimit 7)\n")
                .contains("timeout")
        );
    }

    #[test]
    fn unknown_and_tool_errors_are_never_cached() {
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let ctx = test_ctx(&cache, &tc);
        for (i, outcome) in [
            Z3Outcome::Unknown("unknown".into()),
            Z3Outcome::Unknown("z3 exceeded the 900s parent wall-clock guard".into()),
            Z3Outcome::ToolError("z3 error".into()),
        ]
        .iter()
        .enumerate()
        {
            for class in [Z3ObligationClass::Overlap, Z3ObligationClass::Bound] {
                let key = z3_query_cache_key(&ctx, class, &format!("(assert (= {i} {i}))"));
                store_cached_outcome(&cache, &key, outcome).expect("store");
                assert_eq!(lookup_cached_outcome(&cache, &key), None);
            }
        }
        let law_core = elaborate_spec("law l: forall x: Int . x == x;").expect("law fixture");
        let law_key = z3_law_cache_key(&ctx, &lower_smt_plan(&law_core).laws[0]);
        for status in [LawProofStatus::Unknown, LawProofStatus::ToolError] {
            let entry = LawProofEntry {
                name: "l".into(),
                status,
                detail: Some("not decided".into()),
            };
            store_cached_law_verdict(&cache, &law_key, &entry).expect("store law");
            assert_eq!(lookup_cached_law_verdict(&cache, &law_key).expect("lookup"), None);
        }
        assert_eq!(cache.blob_count(), 0);

        let key = z3_query_cache_key(&ctx, Z3ObligationClass::Overlap, "(assert true)");
        let sat = Z3Outcome::Sat("(model)".into());
        store_cached_outcome(&cache, &key, &sat).expect("store sat");
        assert_eq!(lookup_cached_outcome(&cache, &key), Some(sat));
        let bound_key = z3_query_cache_key(&ctx, Z3ObligationClass::Bound, "(assert true)");
        assert_eq!(lookup_cached_outcome(&cache, &bound_key), None);
        let other_z3 = ProveCache {
            z3_identity: b"z3:other".to_vec(),
            ..test_ctx(&cache, &tc)
        };
        let other_key =
            z3_query_cache_key(&other_z3, Z3ObligationClass::Overlap, "(assert true)");
        assert_eq!(lookup_cached_outcome(&cache, &other_key), None);
    }

    #[test]
    fn solver_unknown_and_errors_skip_cache_and_retire_worker() {
        if !z3_available() {
            return;
        }
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let ctx = test_ctx(&cache, &tc);
        let mut session = Z3Session::new();
        let before = z3_spawns_on_this_thread();
        for _ in 0..2 {
            let (outcome, hit) = cached_query(
                &mut session,
                Some(&ctx),
                Z3ObligationClass::Bound,
                FERMAT_CUBES_RLIMIT_1,
            )
            .expect("rlimit query");
            assert!(matches!(outcome, Z3Outcome::Unknown(_)), "{outcome:?}");
            assert!(!hit);
        }
        assert_eq!(z3_spawns_on_this_thread() - before, 1, "unknown keeps the worker");
        let (outcome, hit) =
            cached_query(&mut session, Some(&ctx), Z3ObligationClass::Overlap, MALFORMED)
                .expect("malformed query");
        assert!(matches!(outcome, Z3Outcome::ToolError(_)), "{outcome:?}");
        assert!(!hit);
        assert_eq!(cache.blob_count(), 0);

        let sat = "(set-logic ALL)\n(declare-const v0 Int)\n(assert (= v0 7))\n";
        let (outcome, _) =
            cached_query(&mut session, Some(&ctx), Z3ObligationClass::Overlap, sat)
                .expect("recovered query");
        assert!(matches!(&outcome, Z3Outcome::Sat(model) if model.contains("v0")), "{outcome:?}");
        assert_eq!(z3_spawns_on_this_thread() - before, 2, "the error retired the worker");
        assert_eq!(cache.blob_count(), 1);
        let (cached, hit) =
            cached_query(&mut session, Some(&ctx), Z3ObligationClass::Overlap, sat)
                .expect("cached query");
        assert!(hit);
        assert_eq!(cached, outcome);
    }

    #[test]
    fn all_three_obligation_classes_hit_cache_with_zero_warm_spawns() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(MIXED_SPEC).expect("mixed fixture");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();

        let before = z3_spawns_on_this_thread();
        let cold = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("cold");
        assert_eq!(z3_spawns_on_this_thread() - before, 1, "one worker per batch");
        assert_eq!(cold.cache_hits, 0);
        assert_eq!(cold.tool_errors, 0, "{}", cold.render_text());

        let decided_laws = cold
            .laws
            .iter()
            .filter(|l| matches!(l.status, LawProofStatus::Proved | LawProofStatus::Refuted))
            .count();
        let smt = lower_smt_plan(&core);
        let solver_overlaps = smt
            .pairs
            .iter()
            .filter(|p| !p.syntactic_disjoint && p.query.is_some())
            .count();
        let bound_queries: usize = smt.bounds.iter().map(|(_, q)| q.bounds().len()).sum();
        assert_eq!(decided_laws, smt.laws.len());
        assert!(solver_overlaps > 0, "fixture must exercise solver overlaps");
        assert!(bound_queries > 0, "fixture must exercise bounds");

        let before = z3_spawns_on_this_thread();
        let warm = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("warm");
        assert_eq!(z3_spawns_on_this_thread() - before, 0, "warm run spawns no z3");
        assert_eq!(warm.cache_hits, decided_laws + solver_overlaps + bound_queries);
        assert_eq!(warm.laws, cold.laws);
        assert_eq!(warm.overlaps, cold.overlaps);
        assert_eq!(warm.bounds_safe, cold.bounds_safe);
        assert_eq!(warm.bounds_warnings, cold.bounds_warnings);

        let uncached = prove_core_laws_with_z3(&core).expect("uncached");
        assert_eq!(uncached.laws, cold.laws);
        assert_eq!(uncached.overlaps, cold.overlaps);
        assert_eq!(uncached.bounds_warnings, cold.bounds_warnings);
    }

    #[test]
    fn persistent_session_agrees_with_fresh_single_queries() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(MIXED_SPEC).expect("mixed fixture");
        let mut scripts = obligation_scripts(&core);
        scripts.push(FERMAT_CUBES_RLIMIT_1.to_owned());
        let fresh: Vec<Z3Outcome> = scripts
            .iter()
            .map(|s| run_z3(s).expect("fresh z3"))
            .collect();
        assert!(fresh.iter().all(|o| !matches!(o, Z3Outcome::ToolError(_))), "{fresh:?}");
        assert!(fresh.iter().any(|o| matches!(o, Z3Outcome::Sat(_))));
        assert!(fresh.iter().any(|o| matches!(o, Z3Outcome::Unsat)));

        let before = z3_spawns_on_this_thread();
        let mut session = Z3Session::new();
        let pooled: Vec<Z3Outcome> = scripts
            .iter()
            .map(|s| session.query(s).expect("pooled z3"))
            .collect();
        assert_eq!(pooled, fresh);
        let mut reversed: Vec<Z3Outcome> = scripts
            .iter()
            .rev()
            .map(|s| session.query(s).expect("pooled z3 reversed"))
            .collect();
        reversed.reverse();
        assert_eq!(reversed, fresh);
        assert_eq!(z3_spawns_on_this_thread() - before, 1, "one worker served every query");
    }

    #[test]
    fn inconclusive_bounds_produce_warnings() {
        let core = elaborate_spec("test t { true }").expect("fixture");
        let mut report = prove_core_laws_with_z3(&core).expect("empty plan");
        for (result, reason) in [
            (Z3Outcome::Unknown("resource limit".into()), "unknown"),
            (Z3Outcome::ToolError("solver failed".into()), "tool error"),
        ] {
            report.record_bound("fn f", "U8::Add".into(), result);
            let warning = report.bounds_warnings.last().expect("warning");
            assert!(warning.counterexample.starts_with(reason));
        }
        assert_eq!(report.bounds_warnings.len(), 2);
        assert_eq!(report.bounds_safe, 0);
    }

    #[test]
    fn unlowered_bounds_are_reported_only_when_present() {
        let core = elaborate_spec("test t { true }").expect("fixture");
        let mut report = prove_core_laws_with_z3(&core).expect("empty plan");
        assert!(report.unsupported_bounds.is_empty());
        let text = report.render_text();
        assert!(
            text.contains("bounds (0 safe, 0 possible-overflow)\n"),
            "{text}"
        );
        assert!(!text.contains("unlowered"), "{text}");

        report.unsupported_bounds = vec!["fn wrap".into(), "const LIMIT".into()];
        let text = report.render_text();
        assert!(
            text.contains("bounds (0 safe, 0 possible-overflow, 2 unlowered)\n"),
            "{text}"
        );
        assert!(text.contains("  [bounds unlowered] fn wrap\n"), "{text}");
        assert!(text.contains("  [bounds unlowered] const LIMIT\n"), "{text}");
        assert!(report.is_clean());
    }

    #[test]
    fn unlowered_function_reaches_the_prove_report() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "fn total(xs: List<Int>, d: U64) -> U64 { List::len(xs) / d }\ntest t { total([1], 1) }",
        )
        .expect("fixture");
        let report = prove_core_laws_with_z3(&core).expect("prove");
        assert_eq!(report.unsupported_bounds, lower_smt_plan(&core).unsupported_bounds);
        assert_eq!(report.unsupported_bounds, ["fn total"]);
    }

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
        assert!(z3_version().is_some());
        assert_eq!(
            law_status("law rem_nonneg: forall n: Int . n % 256 >= 0;"),
            LawProofStatus::Proved,
            "Euclidean remainder is always non-negative for non-zero divisor"
        );
        assert_eq!(
            law_status(
                "law rem_trunc_sign: forall n: Int . (n < 0) ==> (Int::trunc_rem(n, 2) <= 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_euclid_neg: forall n: Int . (n < 0 && n >= 0 - 4) ==> (n / 4 == 0 - 1);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_trunc: forall n: Int . (n < 0 && n > 0 - 4) ==> (Int::trunc_div(n, 4) == 0);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law div_rem: forall a: Int, b: Int . (b != 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved,
            "Euclidean reconstruction holds for every nonzero divisor"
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
        assert_eq!(
            law_status(
                "law euclidean_product_unbounded: forall a: Int, b: Int . (b > 0) ==> ((b * (a / b)) + (a % b) == a);"
            ),
            LawProofStatus::Proved
        );
        assert_eq!(
            law_status(
                "law trunc_reconstruct: forall a: Int, b: Int . (b > 0) ==> ((b * Int::trunc_div(a,b)) + Int::trunc_rem(a,b) == a);"
            ),
            LawProofStatus::Proved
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

    #[test]
    fn z3_model_parser_reads_every_scalar_sort() {
        let model = "( (define-fun v1 () Int 42) (define-fun v2 () Int   (- 5)) \
            (define-fun v3 () Bool true) (define-fun v4 () Bool false) \
            (define-fun v5 () (_ BitVec 8) #xaB) (define-fun v6 () (_ BitVec 7) #b0000101) \
            (define-fun v7 () (_ BitVec 64) (_ bv18446744073709551615 64)) \
            (define-fun v8 () Float32 (fp #b1 #x7f #b10000000000000000000000)) \
            (define-fun v9 () Float64 (_ -zero 11 53)) (define-fun v10 () Float32 (_ NaN 8 24)) \
            (define-fun v11 () Float64 (_ +oo 11 53)) \
            (define-fun uf0 ((x!0 Int)) Int 7) (define-fun v12 ((x!0 Int)) Int 7) \
            (define-fun |a ) (define-fun v13 () Int 1| () Int 3) \
            (define-fun v14 () (_ BitVec 8) #xabc) (define-fun v15 () Opt none) )";
        let values = parse_z3_model(model);
        let expected = [
            ("v1", "42"),
            ("v10", "0x7fc00000"),
            ("v11", "0x7ff0000000000000"),
            ("v2", "-5"),
            ("v3", "true"),
            ("v4", "false"),
            ("v5", "171"),
            ("v6", "5"),
            ("v7", "18446744073709551615"),
            ("v8", "0xbfc00000"),
            ("v9", "0x8000000000000000"),
        ];
        assert_eq!(
            values.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect::<Vec<_>>(),
            expected
        );
        let max = format!("(define-fun v1 () (_ BitVec 256) #x{})", "f".repeat(64));
        assert_eq!(
            parse_z3_model(&max)["v1"],
            "115792089237316195423570985008687907853269984665640564039457584007913129639935"
        );
    }

    #[test]
    fn model_that_evaluates_true_is_unknown_not_refuted() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec("law claim: forall x: Int. x == x;").expect("true law");
        let weaker = elaborate_spec("law claim: forall x: Int. x > 10;").expect("false law");
        let entry = discharge(&mut Z3Session::new(), &core, &lower_smt_plan(&weaker).laws[0]).expect("z3");
        assert_eq!(entry.status, LawProofStatus::Unknown, "{entry:?}");
        assert!(
            entry.detail.as_deref().is_some_and(|d| d.contains("spurious model")),
            "{entry:?}"
        );
    }

    #[test]
    fn model_that_cannot_be_replayed_is_unknown_not_refuted() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec("law claim: forall x: Option<Int>. x == x;").expect("option law");
        let scalar = elaborate_spec("law claim: forall x: Int. x > 10;").expect("scalar law");
        let entry = discharge(&mut Z3Session::new(), &core, &lower_smt_plan(&scalar).laws[0]).expect("z3");
        assert_eq!(entry.status, LawProofStatus::Unknown, "{entry:?}");
        assert!(
            entry.detail.as_deref().is_some_and(|d| d.contains("replay: unavailable")),
            "{entry:?}"
        );
    }

    #[test]
    fn replay_reads_bool_and_bitvector_model_values() {
        let core = elaborate_spec("law bad: forall a: U8, p: Bool. p || a != 171;").expect("law");
        let inputs = ["v1".to_owned(), "v2".to_owned()];
        let replay = |model: &str| replay_counterexample_in_core_eval(&core, "bad", &inputs, model);
        assert_eq!(
            replay("((define-fun v2 () Bool false) (define-fun v1 () (_ BitVec 8) #xab))"),
            ReplayOutcome::ConfirmedFalse
        );
        assert_eq!(
            replay("((define-fun v2 () Bool true) (define-fun v1 () (_ BitVec 8) #xab))"),
            ReplayOutcome::SpuriousTrue
        );
        assert_eq!(
            replay("((define-fun v2 () Bool false))"),
            ReplayOutcome::Unavailable("no model value for `a`".to_owned())
        );
    }

    #[test]
    fn a_model_that_faults_neither_refutes_nor_is_unconfirmed() {
        use crate::lang::compare::soundness_fault_tests::{FAULTY, with_fault};
        let core = elaborate_spec(&format!("{FAULTY}law small: forall a: U64. touch(a) < 5;"))
            .expect("law");
        let inputs = ["v1".to_owned()];
        let model = "((define-fun v1 () Int 9))";
        let replay = |core| replay_counterexample_in_core_eval(core, "small", &inputs, model);
        assert_eq!(replay(&core), ReplayOutcome::ConfirmedFalse);
        let fault = replay(&with_fault(&core));
        assert!(matches!(fault, ReplayOutcome::SoundnessFault(_)), "{fault:?}");
    }

    #[test]
    fn false_scalar_and_closed_laws_are_refuted_with_confirmed_replay() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "law bools: forall p: Bool, q: Bool. p || q;
             law bits: forall a: U8, b: U8. U8::lt_s(a, b) || U8::gt_s(a, b);
             law floats: forall a: F32. F32::ieee_eq(a, a);
             law closed: 1 == 2;
             effect E { fn read() -> U8; law owned: forall p: Bool. p; }",
        )
        .expect("false laws");
        let report = prove_core_laws_with_z3(&core).expect("z3");
        assert_eq!(report.laws.len(), 5);
        for law in &report.laws {
            assert_eq!(law.status, LawProofStatus::Refuted, "{law:?}");
            assert!(
                law.detail.as_deref().is_some_and(|d| d.contains("confirmed false")),
                "{law:?}"
            );
        }
    }

    #[test]
    fn false_machine_step_law_is_refuted_without_claiming_a_replay() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "machine M { tapes { x: Int } rule inc { x: v => v + 1 } }
             law fixed: forall [s, t] in M::steps. t.tapes.x == s.tapes.x;",
        )
        .expect("step law");
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let law = &report.laws[0];
        assert_eq!(law.status, LawProofStatus::Refuted, "{law:?}");
        assert!(
            law.detail.as_deref().is_some_and(|d| d.contains("not run for a machine step law")),
            "{law:?}"
        );
    }

    #[test]
    fn vacuous_law_refused_counterexample_replayed_and_z3_cas_caches_only_proved_and_refuted() {
        if !z3_available() {
            return;
        }
        // 1. Vacuous implication law must NOT be reported Proved.
        let vacuous = elaborate_spec(
            "law impossible: forall x: Int . (x > 5 && x < 3) ==> (1 == 2);",
        )
        .expect("vacuous");
        let vac_rep = prove_core_laws_with_z3(&vacuous).expect("z3 vacuous");
        assert_eq!(vac_rep.laws[0].status, LawProofStatus::Refuted);
        assert!(
            vac_rep.laws[0]
                .detail
                .as_deref()
                .is_some_and(|d| d.contains("vacuous"))
        );

        // 2. Counterexample replays in core_eval + Z3 CAS.
        let core = elaborate_spec(
            r"
            law good_add: forall x: Int . x + 0 == x;
            law bad_gt: forall x: Int . x > 10;
            ",
        )
        .expect("laws");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();

        let first = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("first z3");
        assert_eq!(first.proved, 1);
        assert_eq!(first.refuted, 1);
        assert_eq!(first.cache_hits, 0);
        let bad = first.laws.iter().find(|l| l.name == "bad_gt").expect("bad_gt");
        assert!(
            bad.detail
                .as_deref()
                .is_some_and(|d| d.contains("core_eval replay: confirmed false")),
            "expected CoreEval counterexample replay confirmation, got {:?}",
            bad.detail
        );

        // Second call hits CAS for both Proved and Refuted verdicts.
        let second = prove_core_laws_with_z3_cached(&core, &cache, &tc).expect("second z3");
        assert_eq!(second.cache_hits, 2);
        assert_eq!(second.laws, first.laws);

        // A caller-supplied Z3 version never overrides the identity of the spawned binary.
        let stale_z3 = ToolchainId::ephemeral().with_z3_version("Z3 version 9.99.9");
        let overridden =
            prove_core_laws_with_z3_cached(&core, &cache, &stale_z3).expect("stale z3 label");
        assert_eq!(overridden.cache_hits, 2);

        // Tools the solver path never runs keep the verdicts.
        let other_tools = ToolchainId::ephemeral()
            .with_rustc_version("rustc 9.99.9")
            .with_lean_version("leanprover/lean4:v9.9.9");
        let unrelated =
            prove_core_laws_with_z3_cached(&core, &cache, &other_tools).expect("unrelated tools");
        assert_eq!(unrelated.cache_hits, 2);

        // Evaluator change misses CAS cleanly.
        let tc2 = ToolchainId {
            eval_version: tc.eval_version + 1,
            ..ToolchainId::ephemeral()
        };
        let third = prove_core_laws_with_z3_cached(&core, &cache, &tc2).expect("third z3");
        assert_eq!(third.cache_hits, 0);
    }

    #[test]
    fn every_implication_premise_in_a_branch_or_conjunction_needs_a_witness() {
        let valid = elaborate_spec(
            r"
            law valid_ite: forall x: Int . if x >= 0 { (x > 3) ==> (x > 2) } else { x < 0 };
            law valid_and: forall x: Int . (x > 0) ==> ((x >= 0) && ((x > 7) ==> (x > 6)));
            law dead_branch_premise: forall x: Int . if x >= 0 { (x < 0) ==> (x == 1) } else { x < 0 };
            law dead_conjunct_premise: forall x: Int . (x > 0) ==> ((x >= 0) && ((x < 0) ==> (x == 999)));
            law vacuous_ite: forall x: Int . if x >= 0 { (x < 0) ==> (x == 1) } else { (x >= 0) ==> (x == 2) };
            ",
        )
        .expect("elaborate");
        let rep = prove_core_laws_with_z3(&valid).expect("z3");
        let status = |name: &str| {
            rep.laws
                .iter()
                .find(|l| l.name == name)
                .map(|l| l.status.clone())
        };
        assert_eq!(status("valid_ite"), Some(LawProofStatus::Proved));
        assert_eq!(status("valid_and"), Some(LawProofStatus::Proved));
        for vacuous in ["dead_branch_premise", "dead_conjunct_premise", "vacuous_ite"] {
            assert_eq!(status(vacuous), Some(LawProofStatus::Refuted), "{vacuous}");
            assert_eq!(rep.non_vacuous.get(vacuous), Some(&false), "{vacuous}");
        }
    }

    #[test]
    fn guardless_rule_with_unsatisfiable_checked_update_is_refuted_as_vacuous() {
        let bad = elaborate_spec(
            r"
            machine Bad {
                tapes { x: U8, }
                rule boom {
                    x: _ => 200 + 100,
                }
            }
            law absurd: forall [s1, s2] in Bad::steps. false;
            ",
        )
        .expect("elaborate");
        let rep = prove_core_laws_with_z3(&bad).expect("z3");
        let absurd = rep.laws.iter().find(|l| l.name == "absurd").expect("absurd");
        assert_eq!(
            absurd.status,
            LawProofStatus::Refuted,
            "guardless rule with overflowing update must never prove `false`: {absurd:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive decision-table test over every WaiverTarget and WaiverProofStanding"
    )]
    fn classify_waiver_proof_standing_covers_every_target_and_standing() {
        use super::{
            ProofLawRow, ProofLeanRow, WaiverProofStanding, WaiverTarget,
            classify_waiver_proof_standing,
        };
        let core = elaborate_spec(
            r#"
            fn f(x: Int) -> Int { x + 1 }
            enum Ast { Num(Int) }
            tokens Lex { N: Int = "[0-9]+", }
            grammar G: Lex <-> Ast {
                N(n) <-> Ast::Num(n);
            }
            machine M {
                tapes { x: Int }
                rule inc { x: n => n + 1, }
            }
            law fn_law: forall x: Int. (x >= 0) ==> (f(x) > x);
            law g_law: forall n: Int. G_parse([""]) is Option::None;
            law m_step: forall [s1, s2] in M::steps. s2.tapes.x >= s1.tapes.x;
            law m_step_init: forall n: Int. (n >= 0) ==> (M::run({ x: n }).last.tapes.x >= 0);
            law m_runs: forall [s1, .., s2] in M::runs. s2.tapes.x >= s1.tapes.x;
            law other_law: forall x: Int. x == x;
            "#,
        )
        .expect("elaborate standing fixture");

        let z3_row = |name: &str, status: &str| ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: name.to_owned(),
            discharge: None,
            status: status.to_owned(),
            detail: String::new(),
        };
        let lean_row = |name: &str, status: &str, zero_sorry: bool| ProofLeanRow {
            case_id: "spec".to_owned(),
            theorem_name: name.to_owned(),
            domain: Vec::new(),
            kind: "user-law".to_owned(),
            status: status.to_owned(),
            zero_sorry,
        };

        let z3_proved = vec![
            z3_row("fn_law", "proved"),
            z3_row("g_law", "proved"),
            z3_row("m_step", "proved"),
            z3_row("m_step_init", "proved"),
            z3_row("other_law", "proved"),
        ];
        let z3_unknown = vec![z3_row("fn_law", "unknown")];
        let lean_proved = vec![lean_row("fn_law", "proved", true)];

        // LawAntecedent target: Proved iff cited law == waived law AND Z3 proved it;
        // Lean-only or different Z3 law -> Connected; Runs law -> CheckedOnRuns; None/unknown -> Text.
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::LawAntecedent("fn_law"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::LawAntecedent("fn_law"),
                &z3_unknown,
                &lean_proved,
            ),
            WaiverProofStanding::Connected
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("other_law"),
                WaiverTarget::LawAntecedent("fn_law"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Connected
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("m_runs"),
                WaiverTarget::LawAntecedent("m_runs"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::CheckedOnRuns
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                None,
                WaiverTarget::LawAntecedent("fn_law"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Text
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("nonexistent"),
                WaiverTarget::LawAntecedent("fn_law"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Text
        );

        // Fn, Grammar, Machine, and Fmt targets:
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::Fn("f"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::Fn("f"),
                &z3_unknown,
                &lean_proved,
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("g_law"),
                WaiverTarget::Grammar {
                    grammar: "G",
                    symbol: None,
                },
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("m_step"),
                WaiverTarget::Machine("M"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("m_runs"),
                WaiverTarget::Machine("M"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::CheckedOnRuns
        );
        // Host formatter waivers never reach Proved from World-1 Z3/Lean laws:
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::Fmt,
                &z3_proved,
                &lean_proved,
            ),
            WaiverProofStanding::Connected
        );
        // Unscoped, Grammar with symbol, and Text/Connected on non-LawAntecedent targets:
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("other_law"),
                WaiverTarget::Unscoped,
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("g_law"),
                WaiverTarget::Grammar {
                    grammar: "G",
                    symbol: Some("Ast"),
                },
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Proved
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                Some("fn_law"),
                WaiverTarget::Fn("f"),
                &z3_unknown,
                &[],
            ),
            WaiverProofStanding::Connected
        );
        assert_eq!(
            classify_waiver_proof_standing(
                &core,
                None,
                WaiverTarget::Machine("M"),
                &z3_proved,
                &[],
            ),
            WaiverProofStanding::Text
        );
    }

    const PER_LAW_GROUPS: &str = r#"
fn add(a: U64, b: U64) -> U64 { a + b }
law_group arith@"1.0.0" {
    law add_comm: forall a: U64. a < 100 ==> add(a, 1) == add(1, a);
    law bad: forall a: U64. a < 100 ==> add(a, 1) == a;
    premise p: forall a: U64. add(a, 0) == a;
    premise q: forall a: U64. add(0, a) == a;
}
law a_law: forall x: U64. add(x, 0) == x using arith@"1.0.0" except { p };
law b_law: forall x: U64. add(0, x) == x using arith@"1.0.0";
"#;

    fn law_names(report: &ProveReport) -> Vec<&str> {
        report.laws.iter().map(|l| l.name.as_str()).collect()
    }

    fn status(report: &ProveReport, name: &str) -> LawProofStatus {
        let entry = report
            .laws
            .iter()
            .find(|l| l.name == name)
            .unwrap_or_else(|| panic!("{name} missing from {:?}", law_names(report)));
        entry.status.clone()
    }

    #[test]
    fn law_group_premises_are_admitted_per_law_honouring_each_except() {
        let core = elaborate_spec(PER_LAW_GROUPS).expect("law groups");
        let admission = law_premise_admission(&core);
        assert_eq!(admission["a_law"], ["arith::q"]);
        assert_eq!(admission["b_law"], ["arith::p", "arith::q"]);
        assert!(admission["arith::add_comm"].is_empty());
        assert!(!admission.contains_key("arith::p"));

        let both = [
            (DeclNamespace::Law, "a_law".to_owned()),
            (DeclNamespace::Law, "b_law".to_owned()),
        ];
        let (_, slice) = z3_slice(&core, &both).expect("slice");
        assert_eq!(
            slice.premises_by_law["a_law"],
            ["arith::q"],
            "b_law activating `p` must not admit it for a_law"
        );
        assert_eq!(slice.premises_by_law["b_law"], ["arith::p", "arith::q"]);
        let (_, alone) = z3_slice(&core, &both[..1]).expect("slice");
        assert_eq!(alone.premises_by_law["a_law"], ["arith::q"]);
    }

    #[test]
    fn law_group_members_are_z3_obligations_on_both_paths() {
        let core = elaborate_spec(PER_LAW_GROUPS).expect("law groups");
        let program = z3_program(&core).expect("z3 program");
        let smt = lower_smt_plan(&program);
        let names: Vec<&str> = smt.laws.iter().map(|l| l.name.as_str()).collect();
        assert!(names.contains(&"arith::add_comm") && names.contains(&"arith::bad"));
        assert!(!names.iter().any(|n| *n == "arith::p" || *n == "arith::q"));
        let roots = [(DeclNamespace::Law, "a_law".to_owned())];
        let (_, admission) = z3_slice(&core, &roots).expect("slice");
        assert_eq!(
            admission.admitted_laws,
            ["a_law", "arith::add_comm", "arith::bad"]
        );
        if !z3_available() {
            return;
        }
        let full = prove_core_laws_with_z3(&core).expect("z3");
        assert_eq!(status(&full, "arith::add_comm"), LawProofStatus::Proved);
        assert_eq!(status(&full, "arith::bad"), LawProofStatus::Refuted);
        let (sliced, _) = prove_slice_with_z3(&core, &roots).expect("z3 slice");
        assert_eq!(status(&sliced, "arith::add_comm"), LawProofStatus::Proved);
        assert_eq!(status(&sliced, "arith::bad"), LawProofStatus::Refuted);
        assert_eq!(status(&sliced, "a_law"), LawProofStatus::Proved);
    }

    #[test]
    fn effect_and_top_level_premises_are_assumed_on_both_paths() {
        let core = elaborate_spec(
            "effect Bus {
                fn read(a: U8) -> U8;
                premise det: forall a: U8. Bus::read(a) == Bus::read(a) + 1;
                law refl: forall a: U8. a == a;
            }
            premise top: forall a: U8. a + 1 == a;
            law uses: forall a: U8. a + 0 == a;",
        )
        .expect("effect premises");
        let assumed = assumed_premises(&core);
        assert_eq!(
            assumed.iter().map(String::as_str).collect::<Vec<_>>(),
            ["Bus::det", "top"]
        );
        let roots = [
            (DeclNamespace::Law, "uses".to_owned()),
            (DeclNamespace::Law, "top".to_owned()),
        ];
        let (_, admission) = z3_slice(&core, &roots).expect("slice");
        assert!(admission.assumed_premises.contains(&"top".to_owned()));
        assert!(!admission.admitted_laws.iter().any(|l| assumed.contains(l)));
        if !z3_available() {
            return;
        }
        let full = prove_core_laws_with_z3(&core).expect("z3");
        let names = law_names(&full);
        assert!(!names.contains(&"Bus::det") && !names.contains(&"top"), "{names:?}");
        assert!(names.contains(&"Bus::refl") && names.contains(&"uses"));
        assert_eq!(full.refuted, 0, "a false premise is assumed, never discharged");
        let (sliced, _) = prove_slice_with_z3(&core, &roots).expect("z3 slice");
        let names = law_names(&sliced);
        assert!(!names.contains(&"Bus::det") && !names.contains(&"top"), "{names:?}");
        assert_eq!(sliced.refuted, 0);
    }

    #[test]
    fn unreferenced_effect_premise_does_not_prove_bogus_law_on_both_paths() {
        let core = elaborate_spec(
            "effect Unref {
                fn read(a: U8) -> U8;
                premise bad: forall a: U8. false;
            }
            law bogus: 1 == 2;",
        )
        .expect("elaborate");
        assert!(assumed_premises(&core).contains("Unref::bad"));
        let roots = [(DeclNamespace::Law, "bogus".to_owned())];
        let (_, admission) = z3_slice(&core, &roots).expect("slice");
        assert_eq!(admission.admitted_laws, ["bogus"]);
        assert!(
            !admission.assumed_premises.contains(&"Unref::bad".to_owned()),
            "{admission:?}"
        );
        if !z3_available() {
            return;
        }
        let full = prove_core_laws_with_z3(&core).expect("z3 full");
        assert!(!law_names(&full).contains(&"Unref::bad"));
        assert_eq!(
            status(&full, "bogus"),
            LawProofStatus::Refuted,
            "{:?}",
            full.laws
        );
        let (sliced, _) = prove_slice_with_z3(&core, &roots).expect("z3 slice");
        assert!(!law_names(&sliced).contains(&"Unref::bad"));
        assert_eq!(
            status(&sliced, "bogus"),
            LawProofStatus::Refuted,
            "{:?}",
            sliced.laws
        );
    }

    #[test]
    fn machine_implementing_effect_passes_z3_program_without_injecting_effect_premises() {
        let core = elaborate_spec(
            "effect Eff {
                fn op(a: U8) -> U8;
                premise bad: forall a: U8. false;
                law refl: forall a: U8. a == a;
            }
            pub abi Ping {
                fn ping(a: U8) -> U8;
                law abi_ok: forall a: U8. a == a;
            }
            machine M : Eff {
                rule op(a: U8) -> U8 = a;
            }
            machine Both : Ping, Eff {
                rule ping(a: U8) -> U8 = a;
                rule op(a: U8) -> U8 = a;
            }
            law bogus: 1 == 2;",
        )
        .expect("elaborate");
        let program = z3_program(&core).expect("z3_program accepts machine : Eff");
        let assumed = assumed_premises(&program);
        assert!(assumed.contains("Eff::bad"), "{assumed:?}");
        let smt = lower_smt_plan(&program);
        let smt_names: BTreeSet<&str> = smt.laws.iter().map(|l| l.name.as_str()).collect();
        let hoisted_ping = abi_law_name("Ping", "Both", "abi_ok");
        assert!(smt_names.contains(hoisted_ping.as_str()), "{smt_names:?}");
        assert!(!smt_names.contains(abi_law_name("Eff", "M", "bad").as_str()));
        assert!(!smt_names.contains(abi_law_name("Eff", "M", "refl").as_str()));

        let roots = [
            (DeclNamespace::Machine, "M".to_owned()),
            (DeclNamespace::Law, "bogus".to_owned()),
        ];
        let (_, admission) = z3_slice(&core, &roots).expect("slice");
        assert!(admission.admitted_laws.contains(&"bogus".to_owned()));
        assert!(!admission.admitted_laws.contains(&"Eff::bad".to_owned()));

        if !z3_available() {
            return;
        }
        let full = prove_core_laws_with_z3(&core).expect("z3 full");
        assert!(!law_names(&full).contains(&"Eff::bad"));
        assert_eq!(
            status(&full, "bogus"),
            LawProofStatus::Refuted,
            "{:?}",
            full.laws
        );
        assert_eq!(status(&full, "Eff::refl"), LawProofStatus::Proved);
        assert_eq!(status(&full, &hoisted_ping), LawProofStatus::Proved);

        let (sliced, _) = prove_slice_with_z3(&core, &roots).expect("z3 slice");
        assert!(!law_names(&sliced).contains(&"Eff::bad"));
        assert_eq!(
            status(&sliced, "bogus"),
            LawProofStatus::Refuted,
            "{:?}",
            sliced.laws
        );
    }

    #[test]
    fn z3_lowers_instantiated_const_nat_machines_and_refuses_open_templates() {
        let lanes = "machine Lanes<const N: Nat> { tapes { n: U8 } rule step() { n: x => x } }
law keeps: forall [a, b] in Lanes::steps. a.tapes.n == b.tapes.n;
";
        let core = elaborate_spec(&format!("{lanes}relation wider(a: Lanes<2>, b: Lanes<4>);\n"))
            .expect("instances");
        let program = z3_program(&core).expect("instantiated");
        assert!(program.machines.iter().all(|m| m.generic_params.is_empty()));
        let smt = lower_smt_plan(&program);
        let names: Vec<&str> = smt.laws.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(names, ["keeps__2", "keeps__4"]);
        assert!(smt.laws.iter().all(|l| l.cases.is_some()), "{names:?}");
        let open = elaborate_spec(lanes).expect("template only");
        let err = z3_program(&open).expect_err("no closed instance").to_string();
        assert!(err.contains("no closed instance"), "{err}");
        assert!(prove_core_laws_with_z3(&open).is_err());
        if z3_available() {
            let report = prove_core_laws_with_z3(&core).expect("z3");
            assert_eq!(report.proved, 2, "{:?}", report.laws);
        }
    }

    /// Verdict and detail of every law of `src`.
    fn verdicts(src: &str) -> Vec<(String, LawProofStatus, String)> {
        let core = elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let report = prove_core_laws_with_z3(&core).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let mut names = law_names(&report);
        names.dedup();
        assert_eq!(names.len(), report.laws.len());
        let rows = report.laws.iter();
        rows.map(|l| {
            (
                l.name.clone(),
                l.status.clone(),
                l.detail.clone().unwrap_or_default(),
            )
        })
        .collect()
    }

    #[test]
    fn a_law_that_depends_on_a_const_parameter_is_decided_for_every_value() {
        if !z3_available() {
            return;
        }
        let source = |bound: &str, law: &str, tests: &str| {
            format!(
                "machine C<const N: Nat{bound}> {{ tapes {{ x: Int, }} rule add {{ x: v => v + N, }} where {{ requires v < 10; }} }}
                 law grows: forall [a, b] in C::steps. {law};\n{tests}"
            )
        };
        let grows = "b.tapes.x > a.tapes.x";
        let named = "test t { grows(C::<4>::run({ x: 0 })) }";
        let both =
            "test t { grows(C::<4>::run({ x: 0 })) } test u { grows(C::<5>::run({ x: 0 })) }";
        let taken = "struct C__4 { x: Int } test t { grows(C::<4>::run({ x: 0 })) }";
        for tests in [named, both, taken, ""] {
            let rows = verdicts(&source("", grows, tests));
            assert_eq!(rows.len(), 1, "{rows:?}");
            assert_eq!(
                (rows[0].0.as_str(), &rows[0].1),
                ("grows", &LawProofStatus::Refuted),
                "{rows:?}"
            );
            assert!(rows[0].2.contains("at N = 0"), "{rows:?}");
            let rows = verdicts(&source(" >= 1", grows, tests));
            assert_eq!(rows[0].1, LawProofStatus::Proved, "{rows:?}");
        }
        for (law, want) in [
            ("b.tapes.x == a.tapes.x + N", LawProofStatus::Proved),
            ("b.tapes.x == a.tapes.x + 4", LawProofStatus::Refuted),
            ("a.tapes.x >= 0 ==> b.tapes.x >= N", LawProofStatus::Proved),
            ("a.tapes.x > 10 ==> b.tapes.x == N", LawProofStatus::Refuted),
        ] {
            let rows = verdicts(&source("", law, named));
            assert_eq!(rows[0].1, want, "{rows:?}");
        }
        let phantom = |law: &str| {
            format!(
                "machine C<const N: Nat> {{ tapes {{ x: Int }} rule add {{ x: v => v + 1 }} where {{ requires v < 10; }} }}
                 fn width<const K: Nat>() -> Int {{ K }}
                 fn both<const K: Nat>(x: Int) -> Bool {{ x >= 0 && K >= 0 }}
                 law l: forall [a, b] in C::steps. {law};
                 test t {{ C::<4>::run({{ x: 0 }}).last.tapes.x }}"
            )
        };
        for (law, want) in [
            ("N == 4", LawProofStatus::Refuted),
            ("width::<N + 1>() > 1", LawProofStatus::Refuted),
            ("width::<N + 1>() > 0", LawProofStatus::Proved),
            (
                "a.tapes.x >= 0 ==> both::<N + 1>(b.tapes.x)",
                LawProofStatus::Proved,
            ),
            ("both::<N + 1>(b.tapes.x)", LawProofStatus::Refuted),
            ("a.tapes.x < b.tapes.x", LawProofStatus::Proved),
        ] {
            let rows = verdicts(&phantom(law));
            assert_eq!(rows[0].1, want, "{law}: {rows:?}");
        }
    }

    #[test]
    fn a_law_over_an_unlowered_generic_machine_is_never_proved_from_its_instances() {
        if !z3_available() {
            return;
        }
        for src in [
            "machine G<T> { tapes { v: T } rule keep { v: x => x } }
             law same: forall [a, b] in G::steps. a.tapes.v == b.tapes.v;
             test t { G::<U8>::init({ v: 1 }).last.tapes.v }",
            "machine G<T, const N: Nat> { tapes { v: T, n: Int } rule add { v: x => x, n: m => m + N } }
             law same: forall [a, b] in G::steps. b.tapes.n > a.tapes.n;
             test t { G::<U8, 4>::init({ v: 1, n: 0 }).last.tapes.n }",
        ] {
            let rows = verdicts(src);
            assert_eq!(rows.len(), 1, "{rows:?}");
            assert_eq!(rows[0].1, LawProofStatus::Unknown, "{rows:?}");
        }
    }

    #[test]
    fn open_const_functions_are_proved_from_the_minimum_of_their_parameter() {
        let core = |bound: u8| {
            elaborate_spec(&format!(
                "fn f<const N: Nat >= 2>() -> Int {{ N }}
fn g<const N: Nat >= 2>() -> Int {{ 6 / (if (f::<N>() >= {bound}) {{ 1 }} else {{ 0 }}) }}
"
            ))
            .expect("open functions")
        };
        for bound in [2, 3] {
            let program = core(bound);
            assert!(lower_smt_plan(&program).unsupported_bounds.is_empty());
            let lowered = z3_program(&program).expect("open functions stay open");
            assert!(lower_smt_plan(&lowered).bounds.iter().any(|(location, _)| location == "fn g"));
            if z3_available() {
                let report = prove_core_laws_with_z3(&program).expect("z3");
                assert_eq!(report.bounds_warnings.is_empty(), bound == 2, "{report:?}");
            }
        }
    }

    #[test]
    fn laws_over_const_functions_use_the_values_of_their_arguments() {
        let core = elaborate_spec(
            "fn f<const N: Nat >= 2>() -> Int { N }
fn at_least<const N: Nat >= 2>(x: Int) -> Bool { x >= N }
law lower: forall x: U8. f::<2>() >= 2;
law upper: forall x: U8. f::<2>() >= 3;
law distinct: forall x: U8. f::<2>() == f::<3>();
law implied: forall x: Int. at_least::<3>(x) ==> at_least::<2>(x);
",
        )
        .expect("laws");
        if !z3_available() {
            return;
        }
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let status: std::collections::BTreeMap<_, _> = report
            .laws
            .iter()
            .map(|l| (l.name.as_str(), l.status.clone()))
            .collect();
        assert_eq!(status["lower"], LawProofStatus::Proved, "{report:?}");
        assert_eq!(status["upper"], LawProofStatus::Refuted, "{report:?}");
        assert_eq!(status["distinct"], LawProofStatus::Refuted, "{report:?}");
        assert_eq!(status["implied"], LawProofStatus::Proved, "{report:?}");
    }

    const ABI_LAWS: &str = "pub abi A<T> {
    fn total() -> T;
    law bogus: forall n: U8. n == 3;
    law sound: forall n: U8. n == n;
}
machine M : A<U64> {
    tapes { x: U64 }
    rule total() -> U64 { x: a } where { a }
}
machine N : A<Bool> {
    tapes { b: Bool }
    rule total() -> Bool { b: v } where { v }
}
";

    #[test]
    fn abi_laws_are_hoisted_once_per_implementing_machine_and_reach_z3() {
        let core = elaborate_spec(ABI_LAWS).expect("abi fixture");
        let program = z3_program(&core).expect("hoisted");
        let smt = lower_smt_plan(&program);
        let names: BTreeSet<&str> = smt.laws.iter().map(|l| l.name.as_str()).collect();
        for m in ["M", "N"] {
            for law in ["bogus", "sound"] {
                assert!(names.contains(abi_law_name("A", m, law).as_str()), "{names:?}");
            }
        }
        assert_eq!(
            program.laws.iter().filter(|l| l.name.ends_with("::bogus")).count(),
            2
        );
        if !z3_available() {
            return;
        }
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let status = |name: &str| {
            report
                .laws
                .iter()
                .find(|l| l.name == name)
                .map(|l| l.status.clone())
        };
        for m in ["M", "N"] {
            assert_eq!(status(&abi_law_name("A", m, "bogus")), Some(LawProofStatus::Refuted));
            assert_eq!(status(&abi_law_name("A", m, "sound")), Some(LawProofStatus::Proved));
        }
        assert_eq!(report.total, report.laws.len());
    }

    #[test]
    fn a_vacuous_implication_inside_a_conjunction_is_never_proved() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "law vac: forall x: U64 . ((x > 5 && x < 3) ==> x == 99) && x >= 0;
law nested: forall x: U64 . x >= 0 && (x > 5 ==> (x < 3 ==> x == 99));
law fine: forall x: U64 . (x > 5 ==> x > 4) && (x < 3 ==> x < 4) && x >= 0;",
        )
        .expect("fixture");
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let entry = |name: &str| report.laws.iter().find(|l| l.name == name).expect(name);
        for name in ["vac", "nested"] {
            let e = entry(name);
            assert_eq!(e.status, LawProofStatus::Refuted, "{e:?}");
            assert!(e.detail.as_deref().is_some_and(|d| d.starts_with("vacuous")), "{e:?}");
            assert!(!entry_non_vacuous(e));
            assert_eq!(report.non_vacuous.get(name), Some(&false));
        }
        let fine = entry("fine");
        assert_eq!(fine.status, LawProofStatus::Proved, "{fine:?}");
        assert!(entry_non_vacuous(fine));
        assert_eq!(report.non_vacuous.get("fine"), Some(&true));
        assert_eq!(report.proved, 1);
        assert_eq!(report.refuted, 2);
    }

    fn loaded(name: &str, src: &str) -> CoreProgram {
        let dir = std::env::temp_dir().join(format!("kayo-prove-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("scratch dir");
        let path = dir.join(format!("{name}.kayo"));
        std::fs::write(&path, src).expect("write fixture");
        let core = crate::lang::elaborate_project_or_path(&path).expect("loaded package");
        let _ = std::fs::remove_dir_all(&dir);
        core
    }

    #[test]
    fn hoisted_abi_laws_reseal_on_a_loaded_multi_module_package() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/corpus/15-abi-refinement-v2.kayo");
        let core = crate::lang::elaborate_project_or_path(&path).expect("corpus 15 loads");
        assert_ne!(core.decl_modules, crate::lang::ast::DeclModules::default());
        let program = z3_program(&core).expect("hoisted abi laws reseal");
        let smt = lower_smt_plan(&program);
        assert!(
            smt.laws.iter().any(|l| l.name.ends_with("::inc_grows")),
            "{:?}",
            smt.laws.iter().map(|l| &l.name).collect::<Vec<_>>()
        );
        if !z3_available() {
            return;
        }
        let report = prove_core_laws_with_z3(&core).expect("z3 prove of corpus 15");
        assert_eq!(report.tool_errors, 0, "{:?}", report.laws);
        assert!(
            report
                .laws
                .iter()
                .all(|l| !l.detail.as_deref().unwrap_or_default().contains("owned by no")),
            "{:?}",
            report.laws
        );
    }

    #[test]
    fn an_honest_implication_is_witnessed_on_a_loaded_package() {
        let core = loaded("honest", "law honest: forall x: U64. (x > 5) ==> (x > 4);\n");
        assert_ne!(core.decl_modules, crate::lang::ast::DeclModules::default());
        if !z3_available() {
            return;
        }
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let e = report.laws.iter().find(|l| l.name == "honest").expect("honest");
        assert_eq!(e.status, LawProofStatus::Proved, "{e:?}");
        assert!(entry_non_vacuous(e));
        assert_eq!(report.non_vacuous.get("honest"), Some(&true));
    }

    #[test]
    fn a_law_called_by_a_test_does_not_block_vacuity_witnesses() {
        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "law guarded: forall x: Int. x >= 1 ==> x >= 0;
             law called: forall x: Int. x == x;
             test t { called(1) }",
        )
        .expect("spec");
        let report = prove_core_laws_with_z3(&core).expect("z3");
        assert_eq!(report.non_vacuous.get("guarded"), Some(&true), "{report:?}");
    }

    #[test]
    fn q1_catches_vacuity_hidden_by_or_not_let_if_match_guards_and_calls() {
        if !z3_available() {
            return;
        }
        let src = "fn hidden(x: U64) -> Bool { (x > 5 && x < 3) ==> x == 99 }
law r3_or: forall x: U64. ((x > 5 && x < 3) ==> x == 99) || x == 12345;
law r3_not: forall x: U64. !((x > 5 && x < 3) && !(x == 99));
law r3_let: forall x: U64. { let v = ((x > 5 && x < 3) ==> x == 99); v };
law via_if: forall x: U64. if (x > 5 && x < 3) { x == 99 } else { true };
law via_match: forall x: U64. match (x > 5 && x < 3) { true => x == 99, false => true };
law via_guard: forall x: U64. (((x > 5 && x < 3) ==> x == 99) ==> false) ==> false;
law via_cond: forall x: U64. if ((x > 5 && x < 3) ==> x == 99) { true } else { false };
law via_call: forall x: U64. hidden(x);
law via_disjunct: forall x: U64. x <= 5 || (x == 99 || x >= 3);
law honest_or: forall x: U64. !(x > 5) || x > 4;
law honest_if: forall x: U64. if (x > 5) { x > 4 } else { x < 6 };
law honest_conj: forall x: U64. (x > 5 ==> x > 4) && x >= 0;
";
        for core in [elaborate_spec(src).expect("single source"), loaded("r3q1", src)] {
            let report = prove_core_laws_with_z3(&core).expect("z3");
            let entry = |name: &str| report.laws.iter().find(|l| l.name == name).expect(name);
            let e = entry("via_match");
            assert_ne!(e.status, LawProofStatus::Proved, "{e:?}");
            assert_eq!(report.non_vacuous.get("via_match"), Some(&false));
            for name in [
                "r3_or",
                "r3_not",
                "r3_let",
                "via_if",
                "via_guard",
                "via_cond",
                "via_call",
                "via_disjunct",
            ] {
                let e = entry(name);
                assert_eq!(e.status, LawProofStatus::Refuted, "{name}: {e:?}");
                assert!(
                    e.detail.as_deref().is_some_and(|d| d.starts_with("vacuous")),
                    "{name}: {e:?}"
                );
                assert!(!entry_non_vacuous(e), "{name}");
                assert_eq!(report.non_vacuous.get(name), Some(&false), "{name}");
            }
            for name in ["honest_or", "honest_if", "honest_conj"] {
                let e = entry(name);
                assert_eq!(e.status, LawProofStatus::Proved, "{name}: {e:?}");
                assert!(entry_non_vacuous(e), "{name}: {e:?}");
            }
        }
    }

    #[test]
    fn q1_never_defaults_an_unmodelled_law_form_to_witnessed() {
        let core = elaborate_spec(
            "law destructured: forall x: U64. { let (a, b) = (((x > 5 && x < 3) ==> x == 99), true); a && b };
law plain: forall x: U64. x + 0 == x;",
        )
        .expect("fixture");
        let law = |name: &str| core.laws.iter().find(|l| l.name == name).expect(name);
        assert!(super::law_needs_non_vacuity(&core, law("destructured")));
        assert!(!super::law_needs_non_vacuity(&core, law("plain")));
        if !z3_available() {
            return;
        }
        let report = prove_core_laws_with_z3(&core).expect("z3");
        let e = report.laws.iter().find(|l| l.name == "destructured").expect("law");
        assert_ne!(e.status, LawProofStatus::Proved, "{e:?}");
        assert_eq!(report.non_vacuous.get("destructured"), Some(&false));
        let plain = report.laws.iter().find(|l| l.name == "plain").expect("plain");
        assert_eq!(plain.status, LawProofStatus::Proved);
    }

    #[test]
    fn try_law_proves_tautology_refutes_false_and_rejects_malformed() {
        use super::{IdeProviderError, TryLawRequest, try_law_on_core};

        let core = elaborate_spec(
            "const OFFSET: Int = 2;\nfn double(x: Int) -> Int { x + x }\nfn inc_offset(x: Int) -> Int { x + OFFSET }\n",
        )
        .expect("fixture");

        let bad_syntax = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "forall x: Int . ===".to_owned(),
                rlimit: Some(100_000),
            },
        );
        assert!(
            matches!(bad_syntax, Err(IdeProviderError::SpecError(_))),
            "expected SpecError for malformed syntax, got {bad_syntax:?}"
        );

        let empty = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "   ".to_owned(),
                rlimit: None,
            },
        );
        assert!(matches!(empty, Err(IdeProviderError::SpecError(_))));

        if !z3_available() {
            return;
        }

        let proved = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "forall x: Int . double(x) == x * 2".to_owned(),
                rlimit: Some(500_000),
            },
        )
        .expect("try_law proved");
        assert_eq!(proved.status, "proved", "{proved:?}");
        assert!(proved.counterexample.is_none(), "{proved:?}");

        let proved_full_decl = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "law my_check: forall x: Int . inc_offset(x) == x + 2;".to_owned(),
                rlimit: None,
            },
        )
        .expect("try_law full decl");
        assert_eq!(proved_full_decl.status, "proved", "{proved_full_decl:?}");

        let refuted = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "forall x: Int . double(x) > 10".to_owned(),
                rlimit: Some(500_000),
            },
        )
        .expect("try_law refuted");
        assert_eq!(refuted.status, "refuted", "{refuted:?}");
        assert!(
            refuted
                .counterexample
                .as_deref()
                .is_some_and(|cex| !cex.is_empty() && cex.contains("x =")),
            "expected concrete counterexample, got {refuted:?}"
        );
    }

    #[test]
    fn try_law_handles_machine_steps_and_vacuous_laws() {
        use super::{TryLawRequest, try_law_on_core};

        if !z3_available() {
            return;
        }
        let core = elaborate_spec(
            "machine Counter {\n    tapes { n: Int }\n    rule inc { n: v => v + 1 }\n}\n",
        )
        .expect("fixture");

        let step_ok = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "forall [s1, s2] in Counter::steps . s2.tapes.n == s1.tapes.n + 1"
                    .to_owned(),
                rlimit: Some(500_000),
            },
        )
        .expect("step law");
        assert_eq!(step_ok.status, "proved", "{step_ok:?}");

        let vacuous = try_law_on_core(
            &core,
            &TryLawRequest {
                law_expr: "forall x: Int . (x > 5 && x < 3) ==> (1 == 2)".to_owned(),
                rlimit: Some(500_000),
            },
        )
        .expect("vacuous law");
        assert_eq!(vacuous.status, "refuted", "{vacuous:?}");
    }

    #[test]
    fn lookup_cached_law_verdicts_folds_non_vacuity_and_omits_when_missing_from_cas() {
        use super::{
            ProveCache, Z3_VERDICT_REF_NAMESPACE, assumed_premises, lookup_cached_law_verdicts,
            prove_core_laws_with_z3_cached, resolved_z3_identity, store_cached_law_verdict,
            z3_law_cache_key, z3_program,
        };
        use crate::lang::cache::{MemoryCache, ToolchainId};

        let src = "law non_vacuous: forall x: Int . (x > 0) ==> (x + 1 > 1);\n\
                   law vacuous_disj: forall x: Int . (x > 0) || (x == x);\n";
        let core = elaborate_spec(src).expect("elaborate");
        let tc = ToolchainId::ephemeral();

        // 1. Seed ONLY the raw law verdict as Proved (no non-vacuity query entries in CAS).
        let partial_cache = MemoryCache::new();
        let program = z3_program(&core).expect("z3_program");
        let mut effective_tc = tc.clone();
        effective_tc.z3_version =
            kayo_process::tools::resolved_z3().map(kayo_process::tools::ResolvedZ3::cache_label);
        let ctx = ProveCache {
            cache: &partial_cache,
            toolchain: &effective_tc,
            table: program.digest_table(),
            z3_identity: resolved_z3_identity(),
        };
        let assumed = assumed_premises(&program);
        let smt = lower_smt_plan(&program);
        for law in smt.laws.iter().filter(|l| !assumed.contains(&l.name)) {
            let key = z3_law_cache_key(&ctx, law);
            store_cached_law_verdict(
                &partial_cache,
                &key,
                &LawProofEntry {
                    name: law.name.clone(),
                    status: LawProofStatus::Proved,
                    detail: None,
                },
            )
            .expect("seed verdict");
        }
        let _ = Z3_VERDICT_REF_NAMESPACE;
        let partial_map = lookup_cached_law_verdicts(&core, &partial_cache, &tc);
        assert!(
            partial_map.is_empty(),
            "laws with missing non-vacuity CAS entries MUST be omitted, got: {partial_map:?}"
        );

        if !z3_available() {
            return;
        }

        // 2. Full cached prove populates both law verdicts and non-vacuity mutant queries.
        let full_cache = MemoryCache::new();
        let report = prove_core_laws_with_z3_cached(&core, &full_cache, &tc).expect("prove");
        let full_map = lookup_cached_law_verdicts(&core, &full_cache, &tc);
        assert_eq!(
            full_map.get("non_vacuous").map(|e| &e.status),
            Some(&LawProofStatus::Proved),
            "{full_map:?}"
        );
        assert_eq!(
            full_map.get("vacuous_disj").map(|e| &e.status),
            Some(&LawProofStatus::Refuted),
            "vacuous law MUST NOT be returned as Proved from CAS: {full_map:?} (report={:?})",
            report.laws
        );
    }

    #[test]
    fn hoist_and_prove_handler_effect_laws_with_z3_discharges_deterministic_and_refutes_broken() {
        use super::{
            effect_handler_law_name, hoist_effect_handler_laws,
            prove_handler_effect_laws_with_z3,
        };

        let src = r"
pub effect SecurityAudit {
    fn score(x: U64) -> U64;
    law deterministic: forall x: U64. score(x) == score(x);
    law bounded_bonus: forall x: U64. (x < 100) ==> (score(x) >= x);
}

fn good_score(x: U64) -> U64 {
    if x < 100 { x + 1 } else { x }
}

fn broken_score(x: U64) -> U64 {
    if x < 100 { 0 } else { x }
}

pub machine GoodAudit : SecurityAudit {
    rule score = good_score;
}

pub machine BrokenAudit : SecurityAudit {
    rule score = broken_score;
}
";
        let core = elaborate_spec(src).expect("elaborate");

        // World-1 z3_program still skips Effect handler hoisting (TV2-03 isolation invariant).
        let w1 = z3_program(&core).expect("z3_program");
        assert!(
            !lower_smt_plan(&w1).laws.iter().any(|l| l.name == effect_handler_law_name("SecurityAudit", "GoodAudit", "bounded_bonus")),
            "World-1 z3_program must not hoist effect handler laws"
        );

        let hoisted = hoist_effect_handler_laws(&core, "GoodAudit").expect("hoist GoodAudit");
        assert_eq!(hoisted.len(), 2);
        assert_eq!(hoisted[0].0, "SecurityAudit");
        assert_eq!(
            hoisted[0].1.name,
            effect_handler_law_name("SecurityAudit", "GoodAudit", "deterministic")
        );
        assert_eq!(
            hoisted[1].1.name,
            effect_handler_law_name("SecurityAudit", "GoodAudit", "bounded_bonus")
        );

        if !z3_available() {
            return;
        }

        let good_report =
            prove_handler_effect_laws_with_z3(&core, "GoodAudit").expect("prove GoodAudit");
        assert_eq!(good_report.total, 2, "{good_report:?}");
        assert_eq!(good_report.proved, 2, "{good_report:?}");
        assert_eq!(good_report.refuted, 0, "{good_report:?}");

        let broken_report =
            prove_handler_effect_laws_with_z3(&core, "BrokenAudit").expect("prove BrokenAudit");
        assert_eq!(broken_report.total, 2, "{broken_report:?}");
        assert_eq!(
            status(
                &broken_report,
                &effect_handler_law_name("SecurityAudit", "BrokenAudit", "deterministic")
            ),
            LawProofStatus::Proved,
            "{broken_report:?}"
        );
        assert_eq!(
            status(
                &broken_report,
                &effect_handler_law_name("SecurityAudit", "BrokenAudit", "bounded_bonus")
            ),
            LawProofStatus::Refuted,
            "{broken_report:?}"
        );
    }

    #[test]
    fn hoist_effect_handler_laws_substitutes_generic_effect_params() {
        use super::{
            LawBody, TypeExpr, effect_handler_law_name, hoist_effect_handler_laws,
            prove_handler_effect_laws_with_z3,
        };

        let src = r"
pub struct Tag { id: U64 }

pub effect TaggedMapper<T> {
    fn tag(x: U64) -> T;
    fn clamp(v: U64) -> U64;
    law idem: forall v: U64. clamp(clamp(v)) == clamp(v);
}

fn mk_tag(x: U64) -> Tag { new Tag { id: x } }

fn clamp_u64(v: U64) -> U64 {
    if v > 10 { 10 } else { v }
}

pub machine ClampMapper : TaggedMapper<Tag> {
    rule tag = mk_tag;
    rule clamp = clamp_u64;
}
";
        let core = elaborate_spec(src).expect("elaborate");
        let hoisted = hoist_effect_handler_laws(&core, "ClampMapper").expect("hoist ClampMapper");
        assert_eq!(hoisted.len(), 1);
        assert_eq!(hoisted[0].0, "TaggedMapper");
        assert_eq!(
            hoisted[0].1.name,
            effect_handler_law_name("TaggedMapper", "ClampMapper", "idem")
        );
        if let LawBody::ForallVal { params, .. } = &hoisted[0].1.body {
            assert_eq!(params[0].ty, TypeExpr::U64);
        } else {
            panic!("expected ForallVal");
        }

        if !z3_available() {
            return;
        }
        let report =
            prove_handler_effect_laws_with_z3(&core, "ClampMapper").expect("prove ClampMapper");
        assert_eq!(report.total, 1, "{report:?}");
        assert_eq!(report.proved, 1, "{report:?}");
    }

    #[test]
    fn hoist_effect_handler_laws_disambiguates_double_underscore_names_and_refuses_generic_handler() {
        use super::{
            effect_handler_law_name, hoist_effect_handler_laws,
            prove_handler_effect_laws_with_z3,
        };

        let collision_src = r"
pub effect E1 {
    fn b__c(x: U64) -> U64;
    law ident1: forall x: U64. b__c(x) == x;
}
pub effect E2 {
    fn c(x: U64) -> U64;
    law ident2: forall x: U64. c(x) == x;
}
pub machine A : E1 {
    rule b__c(x: U64) -> U64 = x;
}
pub machine A__b : E2 {
    rule c(x: U64) -> U64 = 999;
}
";
        let core = elaborate_spec(collision_src).expect("elaborate");
        let hoisted_ab = hoist_effect_handler_laws(&core, "A__b").expect("hoist A__b");
        assert_eq!(hoisted_ab.len(), 1);
        if z3_available() {
            let report_a = prove_handler_effect_laws_with_z3(&core, "A").expect("prove A");
            assert_eq!(report_a.proved, 1, "{report_a:?}");
            let report_ab = prove_handler_effect_laws_with_z3(&core, "A__b").expect("prove A__b");
            assert_eq!(
                status(&report_ab, &effect_handler_law_name("E2", "A__b", "ident2")),
                LawProofStatus::Refuted,
                "A__b::c returns 999 and must NOT collide with A::b__c: {report_ab:?}"
            );
        }

        let generic_src = r"
pub effect E {
    fn a(x: U64) -> U64;
    law ident: forall x: U64. a(x) == x;
}
pub machine Gen<X> : E {
    rule a(x: U64) -> U64 = 7;
}
";
        let generic_core = elaborate_spec(generic_src).expect("elaborate generic handler");
        let err = hoist_effect_handler_laws(&generic_core, "Gen")
            .expect_err("generic handler must return Err instead of silently passing 0/0 laws");
        assert!(
            err.to_string().contains("generic handler"),
            "unexpected error: {err}"
        );
    }
}

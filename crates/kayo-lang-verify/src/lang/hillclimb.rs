#![forbid(unsafe_code)]
//! Anti-shortcut metamorphic properties, Core-IR semantic mutation killing, and differential
//! program mutation checks for hill-climbing `kayo-lang` backends without overfitting.

use crate::lang::ast::{
    BinOp, DeclKey, DeclModules, DeclNamespace, Expr, MachineDecl, MachineItem, Program, RuleDecl, StateExpr, TopItem,
    WhereClause,
};
use crate::lang::backend::Backend as _;
use crate::lang::backend::lean::LeanBackend;
use crate::lang::backend::native::NativeBackend;
use crate::lang::backend::symbolic::SymbolicBackend;
use crate::lang::check::{check_and_elaborate, check_and_elaborate_with_options};
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, CompareReport, LegVerdict, RefusalPhase, canonicalize_val,
    evaluate_leg, judge_leg,
};
use crate::lang::core_eval::{EvalOutcome, eval_program_with_grammar_coverage};
use crate::lang::core_hash::QualKey;
use crate::lang::core_ir::{CoreProgram, CoreProgramData, TestDecl};
use crate::lang::elaborate_spec;
use crate::lang::parser::parse_program;
use crate::lang::transform::{Evaluation, EvaluationCache, check_source_transforms};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
#[cfg(test)]
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(test)]
static NEG_SEQ: AtomicU64 = AtomicU64::new(0);

/// Result of a single metamorphic property check across the corpus.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyOutcome {
    /// Stable property identifier.
    pub name: String,
    /// Number of cases checked by this property.
    pub checked: usize,
    /// Number of cases passing this property.
    pub passed: usize,
    /// Detailed failure witnesses (empty when `passed == checked`).
    pub failures: Vec<String>,
}

/// Ammann–Delamaro–Offutt (ICST '14) / Kurtz (FSE '14) mutant subsumption & dominator summary.
///
/// Reports orthogonal, strictly monotonic mutation metrics (raw kills, sound dynamic dominators
/// under partial/complete kill matrices, minimal killing suite size, and surviving dominators).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantDominatorSummary {
    /// Size of the minimal dynamic dominator set `D_killed` over killed mutants.
    /// Sound under partial kill matrices: only mutants whose full in-cone kill matrix was
    /// evaluated can claim dominance or collapse into kill-equivalence classes.
    pub dynamic_dominators: usize,
    /// Killed mutants provably subsumed by a complete harder mutant or complete equivalent cluster.
    pub dynamic_subsumed: usize,
    /// Size of a deterministic greedy set cover over the minimal killed dominator classes.
    #[serde(default)]
    pub minimal_killing_suite_size: usize,
    /// Number of surviving root mutants (strictly decreases whenever a survivor is killed).
    pub surviving_dominators: usize,
    /// Total killed mutants included in the dominator matrix (`dynamic_dominators + dynamic_subsumed`).
    #[serde(default)]
    pub total_killed: usize,
    /// Count of killed mutants whose full in-cone kill matrix was evaluated (`complete = true`).
    #[serde(default)]
    pub complete_matrix_mutants: usize,
}

/// Summary of Core-IR semantic mutation testing across valid specs.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationKillReport {
    /// Total generated Core-IR mutants across the corpus.
    pub total: usize,
    /// Mutants killed (changed `core_eval` outcome).
    pub killed: usize,
    /// Labels (`<case_id>::<mutant>`) of killed mutants for per-case reporting.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub killed_tags: Vec<String>,
    /// Optional corpus case ID that killed each entry in `killed_tags` (1:1 aligned when known).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub killed_by: Vec<Option<String>>,
    /// Full in-cone kill matrix (`mutant_tag -> sorted killing case IDs`) when collected via
    /// `MutantSchemata` (eliminates killer-first bias in corpus minimization & dynamic dominators).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub killed_by_all: std::collections::BTreeMap<String, Vec<String>>,
    /// Killed mutant tags whose entire in-cone candidate set was evaluated (exact kill set `K(m)`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub complete_kill_matrix_tags: std::collections::BTreeSet<String>,
    /// Mutants that survived (potential corpus coverage blind spots).
    pub survived: Vec<String>,
    /// Mutants without a confirmed kill whose replay did not complete.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub inconclusive: std::collections::BTreeMap<String, String>,
    /// Soundness faults, by mutant. A fault of the unmutated program is reported on every mutant.
    /// None is a kill, and any fails the campaign whatever its scores are.
    ///
    /// Only mutants that were checked again are listed. A mutant of an already checked program can
    /// break a state set by itself, so there a fault is a changed outcome, which kills it.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub soundness_faults: std::collections::BTreeMap<String, String>,
    /// Subset of surviving mutants provably unreached by any `Holds` corpus case (`CaseDepSet`-pruned).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unreached: Vec<String>,
    /// Subset of surviving mutants whose mutated site WAS covered dynamically ("Coverage Lies").
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub coverage_lies: Vec<String>,
    /// Ammann/Kurtz dynamic & static dominator/subsumption summary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dominator_summary: Option<MutantDominatorSummary>,
}

/// Summary of differential anti-hardcoding mutants run against every agreeing backend leg.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DifferentialMutantReport {
    /// Total `(case, mutant, leg)` differential probes executed.
    pub checked: usize,
    /// Probes where backend agreed with `core-eval` on the mutated program too.
    pub agreed: usize,
    /// Probes where backend disagreed on the mutated program (anti-shortcut failure!).
    pub disagreements: Vec<String>,
    /// Probes where a leg stopped before a result, so agreement was not decided.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inconclusive: Vec<String>,
}

/// Combined anti-shortcut hill-climb report (`compare` + `properties` + `mutations`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HillclimbReport {
    /// Core multi-leg differential comparison scoreboard.
    pub compare: CompareReport,
    /// Metamorphic anti-shortcut property results.
    pub properties: Vec<PropertyOutcome>,
    /// Core-IR mutation-kill summary across valid specs.
    pub core_mutations: MutationKillReport,
    /// Differential anti-hardcoding mutant probes on agreeing backend legs.
    pub diff_mutants: DifferentialMutantReport,
}

impl HillclimbReport {
    /// Returns `true` when zero hard disagreements, zero errors, zero undecided differential
    /// probes, zero soundness faults, and all properties pass.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.compare.is_consistent()
            && self.properties.iter().all(|p| p.failures.is_empty())
            && self.core_mutations.soundness_faults.is_empty()
            && self.diff_mutants.disagreements.is_empty()
            && self.diff_mutants.inconclusive.is_empty()
    }

    /// Render a concise human-readable hill-climb scoreboard.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mut out = self.compare.render_text();
        if !self.properties.is_empty() {
            out.push_str("\nmetamorphic properties:\n");
            for prop in &self.properties {
                let status = if prop.failures.is_empty() {
                    "ok"
                } else {
                    "FAIL"
                };
                let _ = writeln!(
                    out,
                    "  {:<32} {}/{} [{status}]",
                    prop.name, prop.passed, prop.checked
                );
                for f in &prop.failures {
                    let _ = writeln!(out, "    failure: {f}");
                }
            }
        }
        if let Some(pct) = (self.core_mutations.killed * 100).checked_div(self.core_mutations.total)
        {
            let _ = writeln!(
                out,
                "\nCore-IR mutation kill score: {}/{} ({pct}%) [{} survived]",
                self.core_mutations.killed,
                self.core_mutations.total,
                self.core_mutations.survived.len()
            );
            for s in self.core_mutations.survived.iter().take(10) {
                let _ = writeln!(out, "  survived: {s}");
            }
        }
        for (tag, reason) in &self.core_mutations.soundness_faults {
            let _ = writeln!(out, "  SOUNDNESS FAULT: {tag}: {reason}");
        }
        if self.diff_mutants.checked > 0 || !self.diff_mutants.disagreements.is_empty() {
            let _ = writeln!(
                out,
                "\ndifferential anti-hardcoding mutants: {}/{} agreed ({} disagreements)",
                self.diff_mutants.agreed,
                self.diff_mutants.checked,
                self.diff_mutants.disagreements.len()
            );
            for d in &self.diff_mutants.disagreements {
                let _ = writeln!(out, "  DISAGREE: {d}");
            }
            for d in &self.diff_mutants.inconclusive {
                let _ = writeln!(out, "  INCONCLUSIVE: {d}");
            }
        }
        out
    }
}

/// Run the full metamorphic property suite across `cases`.
#[must_use]
pub fn run_metamorphic_properties(cases: &[(String, PathBuf, String)]) -> Vec<PropertyOutcome> {
    vec![
        prop_source_transforms(cases),
        prop_world2_backend_isolation(cases),
        prop_typestate_native_compile_fail(cases),
    ]
}

/// Rule and function hits of one test.
type TestCoverage = (BTreeMap<String, usize>, BTreeMap<String, usize>);

/// Runs `test` alone and returns its outcome with the rule and function hits.
fn evaluate_test(core: &CoreProgram, test: &TestDecl) -> Evaluation<CanonicalOutcome, TestCoverage> {
    match core.with_tests(vec![test.clone()]) {
        Ok(only) => {
            let (outcome, rules, fns, _) = eval_program_with_grammar_coverage(&only, &BTreeMap::new());
            Evaluation {
                outcome: eval_outcome_to_canonical(outcome),
                coverage: (rules, fns),
            }
        }
        Err(err) => Evaluation {
            outcome: CanonicalOutcome::Error {
                message: err.to_string(),
            },
            coverage: TestCoverage::default(),
        },
    }
}

fn prop_source_transforms(cases: &[(String, PathBuf, String)]) -> PropertyOutcome {
    let mut cache = EvaluationCache::default();
    let mut checked = 0usize;
    let mut passed = 0usize;
    let mut failures = Vec::new();
    for (id, _, src) in cases {
        if elaborate_spec(src).is_err() {
            continue;
        }
        checked += 1;
        match check_source_transforms(src, &mut cache, elaborate_spec, evaluate_test) {
            Ok(broken) if broken.is_empty() => passed += 1,
            Ok(broken) => failures.extend(broken.iter().map(|f| format!("{id}: {f}"))),
            Err(err) => failures.push(format!("{id}: {err}")),
        }
    }
    PropertyOutcome {
        name: "source-transforms".to_owned(),
        checked,
        passed,
        failures,
    }
}

fn prop_world2_backend_isolation(cases: &[(String, PathBuf, String)]) -> PropertyOutcome {
    let mut checked = 0usize;
    let mut passed = 0usize;
    let mut failures = Vec::new();
    for (id, _, src) in cases {
        let Ok(base) = elaborate_spec(src) else {
            continue;
        };
        checked += 1;
        let probed_src = format!("{src}\ntest __kayo_world2_probe {{ 1 + 1 }}\n");
        let probed = match elaborate_spec(&probed_src) {
            Ok(core) => core,
            Err(err) => {
                failures.push(format!("{id}: World-2 probe was rejected: {err}"));
                continue;
            }
        };
        if SymbolicBackend.emit(&base).ok() != SymbolicBackend.emit(&probed).ok() {
            failures.push(format!("{id}: World-2 edit changed SymbolicLayer output"));
        } else if LeanBackend.emit(&base).ok() != LeanBackend.emit(&probed).ok() {
            failures.push(format!("{id}: World-2 edit changed LeanLayer output"));
        } else {
            passed += 1;
        }
    }
    PropertyOutcome {
        name: "world2-backend-isolation".to_owned(),
        checked,
        passed,
        failures,
    }
}

fn prop_typestate_native_compile_fail(cases: &[(String, PathBuf, String)]) -> PropertyOutcome {
    let mut checked = 0usize;
    let mut passed = 0usize;
    let mut failures = Vec::new();
    for (id, _, src) in cases {
        let Ok(prog) = parse_program(src) else {
            continue;
        };
        let Ok(core) = check_and_elaborate(&prog) else {
            continue;
        };
        if NativeBackend.emit(&core).is_err() {
            continue;
        }
        for m in &core.machines {
            let Some(first_state) = m.states.first() else {
                continue;
            };
            let Some(wrong_rule) = m.rules.iter().find(|r| {
                r.input.is_some()
                    && !matches!(r.name.as_str(), "resume" | "tapes" | "into_tapes" | "state")
                    && r.state_trans.as_ref().is_some_and(|st| {
                        let from = super::core_ir::state_pat_name(&st.from);
                        from != first_state.name && emits_typestate_method(m, r, from)
                    })
            }) else {
                continue;
            };
            let valid_rule = m.rules.iter().find(|r| {
                r.name != wrong_rule.name && emits_typestate_method(m, r, &first_state.name)
            });
            checked += 1;
            match verify_negative_typestate_compile(
                &core,
                &m.name,
                &first_state.name,
                &wrong_rule.name,
                valid_rule.map(|r| r.name.as_str()),
            ) {
                Ok(true) => passed += 1,
                Ok(false) => failures.push(format!(
                    "{id}: rustc ACCEPTED invalid call `{}{}.{}(...)`",
                    m.name, first_state.name, wrong_rule.name
                )),
                Err(msg) => failures.push(format!("{id}: {msg}")),
            }
        }
    }
    PropertyOutcome {
        name: "typestate-native-compile-fail".to_owned(),
        checked,
        passed,
        failures,
    }
}

/// Mirrors the `NativeLayer` condition under which rule `r` becomes a typestate method on the
/// handle of state `from`.
fn emits_typestate_method(
    m: &super::core_ir::CoreMachine,
    r: &super::core_ir::RuleDecl,
    from: &str,
) -> bool {
    let (Some(_), Some(st)) = (&r.input, &r.state_trans) else {
        return false;
    };
    if !r.extra_inputs.is_empty()
        || matches!(
            st.to,
            super::core_ir::Expr::If { .. } | super::core_ir::Expr::Match { .. }
        )
        || super::core_ir::state_pat_name(&st.from) != from
    {
        return false;
    }
    let to = super::core_ir::state_expr_name(&st.to);
    m.states
        .iter()
        .find(|s| s.name == to)
        .is_some_and(|s| matches!(s.kind, super::core_ir::VariantKind::Unit))
}

fn typestate_handle_name(machine: &str, state: &str) -> String {
    if matches!(state, "Step" | "Tapes" | "State" | "Trace" | "Yield") {
        format!("{machine}StateHandle_{state}")
    } else {
        format!("{machine}{state}")
    }
}

/// Zero-argument associated-function probe: it names the rule as a path on the typestate
/// handle, so arity and argument types cannot make it fail.
fn typestate_probe_src(machine: &str, state: &str, rule: Option<&str>) -> String {
    let handle = typestate_handle_name(machine, state);
    match rule {
        Some(rule) => format!(
            "pub fn probe() {{ let _ = spec::{handle}::{}; }}\n",
            super::backend::native::types::bare_ident(rule)
        ),
        None => format!("pub fn probe() {{ let _ = core::mem::size_of::<spec::{handle}>(); }}\n"),
    }
}

/// Accepts a failed negative probe only when every error diagnostic is `E0599` naming `rule`.
fn negative_probe_is_e0599(stderr: &str, rule: &str) -> bool {
    let mut saw_e0599 = false;
    for line in stderr.lines() {
        let Ok(diag) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if diag.get("level").and_then(serde_json::Value::as_str) != Some("error") {
            continue;
        }
        let message = diag
            .get("message")
            .and_then(serde_json::Value::as_str)
            .unwrap_or_default();
        let code = diag
            .get("code")
            .and_then(|c| c.get("code"))
            .and_then(serde_json::Value::as_str);
        match code {
            Some("E0599") if message.contains(rule) => saw_e0599 = true,
            None if message.starts_with("aborting due to") => {}
            _ => return false,
        }
    }
    saw_e0599
}

fn verify_negative_typestate_compile(
    core: &CoreProgram,
    machine: &str,
    first_state: &str,
    wrong_rule: &str,
    valid_rule: Option<&str>,
) -> Result<bool, String> {
    let output = NativeBackend
        .emit(core)
        .map_err(|e| format!("NativeBackend emit: {e}"))?;
    let lib_rs = output
        .files
        .iter()
        .find(|f| f.path == "src/lib.rs")
        .ok_or_else(|| "missing src/lib.rs".to_owned())?;
    let dir = tempfile::Builder::new()
        .prefix("kayo-neg-ts-")
        .tempdir()
        .map_err(|e| e.to_string())?;
    run_negative_rustc(
        dir.path(),
        &lib_rs.contents,
        machine,
        first_state,
        wrong_rule,
        valid_rule,
    )
}

fn compile_typestate_probe(
    dir: &Path,
    rlib_path: &Path,
    name: &str,
    src: &str,
) -> Result<kayo_process::ProcessOutput, String> {
    let probe_path = dir.join(format!("{name}.rs"));
    fs::write(&probe_path, src).map_err(|e| e.to_string())?;
    super::compare::native_rustc(dir)?
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--error-format=json",
            "--emit=metadata",
            "--crate-name",
        ])
        .arg(name)
        .arg("-o")
        .arg(dir.join(format!("lib{name}.rmeta")))
        .arg("--extern")
        .arg(format!("spec={}", rlib_path.display()))
        .arg(&probe_path)
        .run()
        .map_err(|e| format!("rustc {name} invoke: {e}"))
}

fn run_negative_rustc(
    dir: &Path,
    lib_src: &str,
    machine: &str,
    first_state: &str,
    wrong_rule: &str,
    valid_rule: Option<&str>,
) -> Result<bool, String> {
    let lib_path = dir.join("spec.rs");
    let rlib_path = dir.join("libspec.rlib");
    fs::write(&lib_path, lib_src).map_err(|e| e.to_string())?;
    let build_lib = super::compare::native_rustc(dir)?
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=spec",
            "-o",
        ])
        .arg(&rlib_path)
        .arg(&lib_path)
        .run()
        .map_err(|e| format!("rustc lib invoke: {e}"))?;
    if !build_lib.success() {
        return Err(format!(
            "valid lib failed to compile: {}",
            build_lib.stderr_lossy().trim()
        ));
    }
    let positive = compile_typestate_probe(
        dir,
        &rlib_path,
        "pos",
        &typestate_probe_src(machine, first_state, valid_rule),
    )?;
    if !positive.success() {
        return Err(format!(
            "typestate-probe-inconclusive: positive control failed: {}",
            positive.stderr_lossy().trim()
        ));
    }
    let negative = compile_typestate_probe(
        dir,
        &rlib_path,
        "neg",
        &typestate_probe_src(machine, first_state, Some(wrong_rule)),
    )?;
    if negative.success() {
        return Ok(false);
    }
    if negative_probe_is_e0599(&negative.stderr_lossy(), wrong_rule) {
        Ok(true)
    } else {
        Err(format!(
            "typestate-probe-inconclusive: negative probe failed without a sole E0599 for `{wrong_rule}`: {}",
            negative.stderr_lossy().trim()
        ))
    }
}

/// Enumerate and execute pre-elaboration semantic AST mutations across valid specs
/// (max `per_spec_cap` per spec), re-elaborating every mutant so mutations inside sub-machines
/// propagate accurately through `compose`, `Pool<M>`, and SOAC desugaring.
#[must_use]
pub fn run_core_ir_mutations(
    cases: &[(String, PathBuf, String)],
    per_spec_cap: usize,
) -> MutationKillReport {
    let mut report = MutationKillReport::default();
    for (id, _, src) in cases {
        let Ok(prog) = parse_program(src) else {
            continue;
        };
        let Ok(core) = check_and_elaborate(&prog) else {
            continue;
        };
        mutate_program(id, &prog, &core, per_spec_cap, &mut report);
    }
    report
}

#[doc(hidden)]
pub fn mutate_program(
    id: &str,
    prog: &Program,
    core: &CoreProgram,
    per_spec_cap: usize,
    report: &mut MutationKillReport,
) {
    if core.tests.is_empty() {
        return;
    }
    let baseline = crate::lang::core_eval::eval_program_all_tests(core);
    let replays = surface_mutants_with(prog, per_spec_cap, &BTreeSet::new(), &|mutant| {
        replay_mutant(id, &baseline, &mutant, MutantCheck::Elaborated)
    });
    record_mutant_kills(id, without_recipes(replays), report);
}

/// What was checked about a mutated program before it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutantCheck {
    /// The mutated source was checked and elaborated, so a soundness fault is a defect of Kayo.
    Elaborated,
    /// A checked program was edited, and no check reads its state sets again, so a soundness fault
    /// may come from the edit.
    Resealed,
}

/// Result of replaying one mutant, retained in place of its [`CoreProgram`].
struct MutantReplay {
    /// Sorted ids of the tests whose outcome changed.
    killers: Vec<String>,
    /// Why some test could not be compared.
    issue: Option<String>,
    /// Soundness fault that the edit does not explain.
    fault: Option<String>,
}

/// Replays the tests of `mutated` against `baseline` and drops the mutant.
fn replay_mutant(
    id: &str,
    baseline: &[(String, EvalOutcome)],
    mutated: &CoreProgram,
    check: MutantCheck,
) -> MutantReplay {
    let got = crate::lang::core_eval::eval_program_all_tests(mutated);
    let mut issue = None;
    let mut killers: Vec<String> = Vec::new();
    let mut fault = None;
    for ((name, before), (_, after)) in baseline.iter().zip(&got) {
        let found = match (before, after) {
            (EvalOutcome::SoundnessFault { reason }, _) => Some(("baseline", reason)),
            (_, EvalOutcome::SoundnessFault { reason }) if check == MutantCheck::Elaborated => {
                Some(("mutant", reason))
            }
            _ => None,
        };
        if let Some((side, reason)) = found {
            fault.get_or_insert_with(|| format!("{side} on {name}: {reason}"));
            continue;
        }
        if let EvalOutcome::Incomplete { reason } = before {
            issue = Some(format!("incomplete baseline on {name}: {reason}"));
            continue;
        }
        if let EvalOutcome::Incomplete { reason } = after {
            issue = Some(format!("incomplete mutant on {name}: {reason}"));
            continue;
        }
        if before != after {
            killers.push(if baseline.len() == 1 || name == id {
                id.to_owned()
            } else {
                format!("{id}::{name}")
            });
        }
    }
    killers.sort();
    killers.dedup();
    MutantReplay {
        killers,
        issue,
        fault,
    }
}

/// Records kills (with the full killing test set), survivors, and inconclusive replays in `report`.
fn record_mutant_kills(
    id: &str,
    replays: impl IntoIterator<Item = (String, MutantReplay)>,
    report: &mut MutationKillReport,
) {
    for (
        label,
        MutantReplay {
            killers,
            issue,
            fault,
        },
    ) in replays
    {
        report.total += 1;
        let tag = format!("{id}::{label}");
        if let Some(reason) = fault {
            report.soundness_faults.insert(tag, reason);
        } else if let Some(first_killer) = killers.first().cloned() {
            report.killed += 1;
            report.killed_tags.push(tag.clone());
            report.killed_by.push(Some(first_killer));
            report.killed_by_all.insert(tag.clone(), killers);
            if issue.is_none() {
                report.complete_kill_matrix_tags.insert(tag);
            }
        } else if let Some(detail) = issue {
            report.inconclusive.insert(tag, detail);
        } else {
            report.survived.push(tag);
        }
    }
}

/// Side of a refinement a Core-IR mutant perturbs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MutantOrigin {
    /// Specification-only declarations (must be 100% killed).
    Spec,
    /// The refinement `map` relation function (must be 100% killed).
    Relation,
    /// Implementation declarations, including helpers shared with the specification.
    Impl,
}

/// Declarations each [`MutantOrigin`] may mutate.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MutationScope {
    /// Specification-only declarations.
    pub spec: BTreeSet<DeclKey>,
    /// `map` relation function.
    pub relation: BTreeSet<DeclKey>,
    /// Implementation declarations.
    pub impl_decls: BTreeSet<DeclKey>,
}

impl MutationScope {
    /// Scope of refinement `name`: everything the implementation machine reaches under
    /// [`SliceProfile::Eval`] is `Impl`, the `map` function (when `map` names a `fn`) is
    /// `Relation`, and what only the specification machine reaches is `Spec`.
    #[must_use]
    pub fn for_refinement(core: &CoreProgram, name: &str) -> Option<Self> {
        use crate::lang::core_ir::{Expr as CoreExpr, TypeExpr};
        use crate::lang::slice::SliceProfile;
        let r = core.refinements.iter().find(|r| r.name == name)?;
        let machine = |ty: &TypeExpr| match ty {
            TypeExpr::Named(n, _) => Some((DeclNamespace::Machine, n.clone())),
            _ => None,
        };
        let imp = machine(&r.impl_ty)?;
        let spec = machine(&r.spec_ty)?;
        let relation: BTreeSet<DeclKey> = match &r.map_expr {
            Some(CoreExpr::Const(n, _)) if core.fns.iter().any(|f| &f.name == n) => {
                BTreeSet::from([(DeclNamespace::Value, n.clone())])
            }
            _ => BTreeSet::new(),
        };
        let impl_decls: BTreeSet<DeclKey> = core
            .slice_keys(&[imp], SliceProfile::Eval)
            .into_iter()
            .filter(|k| !relation.contains(k))
            .collect();
        let spec = core
            .slice_keys(&[spec], SliceProfile::Eval)
            .into_iter()
            .filter(|k| !impl_decls.contains(k) && !relation.contains(k))
            .collect();
        Some(Self {
            spec,
            relation,
            impl_decls,
        })
    }

    fn keys(&self, origin: MutantOrigin) -> &BTreeSet<DeclKey> {
        match origin {
            MutantOrigin::Spec => &self.spec,
            MutantOrigin::Relation => &self.relation,
            MutantOrigin::Impl => &self.impl_decls,
        }
    }
}

/// Kills Core-IR mutants of every [`MutantOrigin`] of `scope` against the program's `test`
/// corpus (a mutant is killed when any test outcome changes). The specification and relation
/// populations, which `Q5` requires to be killed in full, are evaluated exhaustively whatever
/// `cap_per_origin`; at most `cap_per_origin` implementation mutants are drawn uniformly from
/// their full population ([`sample_scoped_mutants`]).
#[must_use]
pub fn run_scoped_mutation_kills(
    core: &CoreProgram,
    scope: &MutationScope,
    cap_per_origin: usize,
) -> std::collections::BTreeMap<MutantOrigin, MutationKillReport> {
    let all: BTreeSet<DeclKey> = core
        .consts
        .iter()
        .map(|c| (DeclNamespace::Constant, c.name.clone()))
        .chain(core.fns.iter().map(|f| (DeclNamespace::Value, f.name.clone())))
        .chain(
            core.machines
                .iter()
                .map(|m| (DeclNamespace::Machine, m.name.clone())),
        )
        .collect();
    let baseline = crate::lang::core_eval::eval_program_all_tests(core);
    let mut out = std::collections::BTreeMap::new();
    for origin in [MutantOrigin::Spec, MutantOrigin::Relation, MutantOrigin::Impl] {
        let keep = scope.keys(origin);
        let excluded: BTreeSet<DeclKey> = all.difference(keep).cloned().collect();
        let id = format!("{origin:?}").to_lowercase();
        let replays = if keep.is_empty() || core.tests.is_empty() {
            Vec::new()
        } else {
            let cap = if origin == MutantOrigin::Impl {
                cap_per_origin
            } else {
                usize::MAX
            };
            scoped_mutants_with(core, origin, cap, &excluded, &|mutant| {
                replay_mutant(&id, &baseline, &mutant, MutantCheck::Resealed)
            })
            .0
        };
        let mut report = MutationKillReport::default();
        record_mutant_kills(&id, replays, &mut report);
        out.insert(origin, report);
    }
    out
}

/// Deterministic seeded sample of `cap` mutants drawn uniformly from every Core-IR mutant of
/// the declarations outside `excluded`, with the size of that population.
///
/// The seed is derived from the origin and the semantic digests of the mutable declarations
/// (constants, functions, machines) outside `excluded` only, so the sample is reproducible, not
/// a source-order prefix, and cannot be steered by editing any declaration outside the scope
/// (laws, structs, refinements, out-of-scope functions). Mutants whose re-seal fails are
/// replaced by further draws.
#[must_use]
pub fn sample_scoped_mutants(
    core: &CoreProgram,
    origin: MutantOrigin,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
) -> (Vec<(String, CoreProgram)>, usize) {
    scoped_mutants_with(core, origin, cap, excluded, &|mutant| mutant)
}

/// Same mutants as [`sample_scoped_mutants`], handing each program to `inspect` as soon as it
/// seals so that at most one is alive.
fn scoped_mutants_with<T>(
    core: &CoreProgram,
    origin: MutantOrigin,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
    inspect: &dyn Fn(CoreProgram) -> T,
) -> (Vec<(String, T)>, usize) {
    let mut population: Vec<(String, CoreEdit)> = core_sites(core, excluded, SiteOwners::Any)
        .into_iter()
        .flat_map(|(_, site)| core_edits(core, site, usize::MAX))
        .collect();
    let total = population.len();
    let table = core.digest_table();
    let mut hasher = blake3::Hasher::new_derive_key("kayo/v2/Q5ScopedMutantSample/1");
    hasher.update(format!("{origin:?}").as_bytes());
    for (key, def) in &table.defs {
        let mutable = matches!(
            key.0,
            DeclNamespace::Constant | DeclNamespace::Value | DeclNamespace::Machine
        );
        if mutable && !excluded.contains(key) {
            hasher.update(format!("{key:?}={def:?};").as_bytes());
        }
    }
    let mut rng = hasher.finalize_xof();
    let mut draw = |bound: usize| -> usize {
        let mut buf = [0u8; 8];
        rng.fill(&mut buf);
        let bound = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(u64::from_le_bytes(buf) % bound).unwrap_or(0)
    };
    let mut out = Vec::new();
    while out.len() < cap && !population.is_empty() {
        let (label, edit) = population.swap_remove(draw(population.len()));
        if let Ok(mutant) = core.try_reseal_without_smt_plan(|draft| edit(draft)) {
            out.push((label, inspect(mutant)));
        }
    }
    distinguish_mutants(&mut out);
    (out, total)
}

fn distinguish_mutants<T>(mutants: &mut [(String, T)]) {
    let mut counts = std::collections::BTreeMap::<String, usize>::new();
    for (label, _) in mutants {
        let count = counts.entry(label.clone()).or_default();
        *count += 1;
        if *count > 1 {
            let _ = write!(label, "#{count}");
        }
    }
}

/// Declaration that supplies mutants, expanded in growing prefixes so that only drawn declarations
/// pay for edit generation.
struct MutationSite<S, E> {
    site: S,
    drawn: usize,
    ready: VecDeque<(String, E)>,
    exhausted: bool,
}

impl<S, E> MutationSite<S, E> {
    const fn new(site: S) -> Self {
        Self {
            site,
            drawn: 0,
            ready: VecDeque::new(),
            exhausted: false,
        }
    }

    /// `expand(site, limit)` must return a prefix of one fixed edit sequence, with at least `limit`
    /// edits whenever the sequence is that long.
    fn draw(&mut self, expand: &impl Fn(&S, usize) -> Vec<(String, E)>) -> Option<(String, E)> {
        if self.ready.is_empty() && !self.exhausted {
            let limit = (self.drawn * 2).max(4);
            let mut edits = expand(&self.site, limit);
            self.exhausted = edits.len() < limit;
            edits.truncate(limit);
            self.ready = edits.into_iter().skip(self.drawn).collect();
        }
        let edit = self.ready.pop_front()?;
        self.drawn += 1;
        Some(edit)
    }
}

/// Moves `budget` evenly spaced items to the front, keeping the source order within both parts.
///
/// The order is unchanged when `budget >= items.len()`.
fn spread<T>(items: Vec<T>, budget: usize) -> VecDeque<T> {
    let total = items.len();
    let picks = budget.min(total);
    let mut slots: Vec<Option<T>> = items.into_iter().map(Some).collect();
    let mut out = VecDeque::with_capacity(total);
    for i in 0..picks {
        out.extend(slots[(2 * i + 1) * total / (2 * picks)].take());
    }
    out.extend(slots.into_iter().flatten());
    out
}

/// Groups `sites` by module and orders modules and their members by the budget each one gets.
fn stratify<S>(sites: Vec<(String, S)>, cap: usize) -> Vec<VecDeque<S>> {
    let mut modules: Vec<(String, Vec<S>)> = Vec::new();
    for (module, site) in sites {
        if let Some((_, members)) = modules.iter_mut().find(|(name, _)| *name == module) {
            members.push(site);
        } else {
            modules.push((module, vec![site]));
        }
    }
    let share = cap.div_ceil(modules.len().max(1));
    spread(modules, cap)
        .into_iter()
        .map(|(_, members)| spread(members, share))
        .collect()
}

/// Draws up to `cap` accepted mutants round-robin: one per module per round, and within a module
/// one per declaration before any declaration supplies a second.
///
/// `sites` pairs each declaration with its owning module, in source order.
fn sample_stratified<S, E, T>(
    sites: Vec<(String, S)>,
    cap: usize,
    expand: impl Fn(&S, usize) -> Vec<(String, E)>,
    accept: impl Fn(&S, E) -> Option<T>,
) -> Vec<(String, T)> {
    let mut queues: Vec<VecDeque<MutationSite<S, E>>> = stratify(sites, cap)
        .into_iter()
        .map(|members| members.into_iter().map(MutationSite::new).collect())
        .collect();
    let mut out = Vec::new();
    loop {
        let before = out.len();
        for queue in &mut queues {
            if out.len() >= cap {
                return out;
            }
            while let Some(mut site) = queue.pop_front() {
                let Some((label, edit)) = site.draw(&expand) else {
                    continue;
                };
                if let Some(accepted) = accept(&site.site, edit) {
                    out.push((label, accepted));
                    queue.push_back(site);
                    break;
                }
                queue.push_front(site);
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// Edits of one declaration, addressed by their position in its edit sequence.
struct SpeculativeSite<S, E> {
    site: S,
    edits: Vec<Option<(String, E)>>,
    exhausted: bool,
}

impl<S, E> SpeculativeSite<S, E> {
    /// Whether edit `nth` exists. Expands with the same limits as [`MutationSite::draw`].
    fn has(&mut self, nth: usize, expand: &impl Fn(&S, usize) -> Vec<(String, E)>) -> bool {
        if nth == self.edits.len() && !self.exhausted {
            let limit = (nth * 2).max(4);
            let mut edits = expand(&self.site, limit);
            self.exhausted = edits.len() < limit;
            edits.truncate(limit);
            self.edits.extend(edits.into_iter().skip(nth).map(Some));
        }
        nth < self.edits.len()
    }
}

/// Position of [`sample_stratified`] in its draw order. Cloning it allows draws to be predicted
/// and then discarded.
#[derive(Clone)]
struct DrawSchedule {
    /// Per module, the site index and the next edit of each declaration.
    queues: Vec<VecDeque<(usize, usize)>>,
    current: usize,
    progressed: bool,
}

impl DrawSchedule {
    fn peek(&mut self, mut has: impl FnMut(usize, usize) -> bool) -> Option<(usize, usize)> {
        loop {
            if self.current == self.queues.len() {
                if !std::mem::take(&mut self.progressed) {
                    return None;
                }
                self.current = 0;
            }
            let queue = &mut self.queues[self.current];
            while let Some(&(site, nth)) = queue.front() {
                if has(site, nth) {
                    return Some((site, nth));
                }
                queue.pop_front();
            }
            self.current += 1;
        }
    }

    /// Consumes the edit returned by the last [`Self::peek`].
    fn advance(&mut self, accepted: bool) {
        let queue = &mut self.queues[self.current];
        let Some((site, nth)) = queue.pop_front() else {
            return;
        };
        if accepted {
            queue.push_back((site, nth + 1));
            self.current += 1;
            self.progressed = true;
        } else {
            queue.push_front((site, nth + 1));
        }
    }
}

/// Same result as [`sample_stratified`] with an `accept` that runs `build` and then `commit`.
///
/// `build` runs in parallel on batches of at most `width` edits, predicted as if every edit were
/// accepted. `commit` runs on the calling thread in draw order. The rest of a batch is dropped
/// after a rejected edit, so at most `width` built values are alive.
fn sample_stratified_speculative<S: Sync, E: Sync, P: Send, T>(
    sites: Vec<(String, S)>,
    cap: usize,
    width: usize,
    expand: impl Fn(&S, usize) -> Vec<(String, E)>,
    build: impl Fn(&S, &E) -> Option<P> + Sync,
    commit: impl Fn(&S, E, P) -> T,
) -> Vec<(String, T)> {
    let mut arena: Vec<SpeculativeSite<S, E>> = Vec::new();
    let queues = stratify(sites, cap)
        .into_iter()
        .map(|members| {
            members
                .into_iter()
                .map(|site| {
                    arena.push(SpeculativeSite {
                        site,
                        edits: Vec::new(),
                        exhausted: false,
                    });
                    (arena.len() - 1, 0)
                })
                .collect()
        })
        .collect();
    let mut schedule = DrawSchedule {
        queues,
        current: 0,
        progressed: false,
    };
    let mut out = Vec::new();
    while out.len() < cap {
        let mut predicted = schedule.clone();
        let mut picks = Vec::new();
        while picks.len() < width.max(1).min(cap - out.len()) {
            let Some(pick) = predicted.peek(|site, nth| arena[site].has(nth, &expand)) else {
                break;
            };
            predicted.advance(true);
            picks.push(pick);
        }
        if picks.is_empty() {
            break;
        }
        let batch: Vec<Option<(&S, &E)>> = picks
            .iter()
            .map(|&(site, nth)| {
                let entry = &arena[site];
                entry.edits[nth].as_ref().map(|(_, edit)| (&entry.site, edit))
            })
            .collect();
        let results = kayo_par::map_dynamic(&batch, |pick| {
            pick.and_then(|(site, edit)| build(site, edit))
        });
        for (pick, result) in picks.into_iter().zip(results) {
            let drawn = schedule.peek(|site, nth| arena[site].has(nth, &expand));
            debug_assert_eq!(drawn, Some(pick));
            let accepted = result.is_some();
            schedule.advance(accepted);
            let entry = &mut arena[pick.0];
            let drawn = entry.edits[pick.1].take();
            if let (Some((label, edit)), Some(program)) = (drawn, result) {
                out.push((label, commit(&entry.site, edit, program)));
            }
            if !accepted {
                break;
            }
        }
    }
    out
}

/// Mutants elaborated at once by [`surface_mutants_with`].
fn speculation_width() -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(pool) = kayo_par::pool() {
        return pool.current_num_threads();
    }
    1
}

fn surface_rule_edits(mach: &MachineDecl, mi: usize) -> Vec<(String, TopItem)> {
    let MachineItem::Rule(rule) = &mach.items[mi] else {
        return Vec::new();
    };
    let edited = |edit: &dyn Fn(&mut RuleDecl)| {
        let mut m = mach.clone();
        if let MachineItem::Rule(r) = &mut m.items[mi] {
            edit(r);
        }
        TopItem::Machine(m)
    };
    let prefix = format!("machine.{}.rule.{}", mach.name, rule.name);
    let mut out = Vec::new();
    for (wi, wc) in rule.where_clauses.iter().enumerate() {
        if matches!(wc, WhereClause::Requires(_, _)) {
            out.push((
                format!("{prefix}.drop-requires-{wi}"),
                edited(&|r| {
                    r.where_clauses.remove(wi);
                }),
            ));
        }
    }
    if let Some(st) = &rule.state_trans
        && let StateExpr::If {
            cond,
            then_st,
            else_st,
        } = &st.to
    {
        out.push((
            format!("{prefix}.swap-state-if"),
            edited(&|r| {
                if let Some(mst) = &mut r.state_trans {
                    mst.to = StateExpr::If {
                        cond: cond.clone(),
                        then_st: else_st.clone(),
                        else_st: then_st.clone(),
                    };
                }
            }),
        ));
    }
    for (di, diff) in rule.diffs.iter().enumerate() {
        if let Some(after) = &diff.after {
            let mut expr_muts = Vec::new();
            collect_expr_mutations(after, &mut expr_muts, 2);
            for (tag, new_after) in expr_muts {
                out.push((
                    format!("{prefix}.tape.{}.{tag}", diff.tape),
                    edited(&|r| r.diffs[di].after = Some(new_after.clone())),
                ));
            }
        }
    }
    if let Some(re) = &rule.ret_expr {
        let mut expr_muts = Vec::new();
        collect_expr_mutations(re, &mut expr_muts, 1);
        for (tag, new_re) in expr_muts {
            out.push((
                format!("{prefix}.ret.{tag}"),
                edited(&|r| r.ret_expr = Some(new_re.clone())),
            ));
        }
    }
    out
}

/// Position of a mutable surface declaration: the item index, and the rule index for a machine.
type SurfaceSite = (usize, Option<usize>);

/// Whether `(ns, name)` is owned by the package being compiled ([`QualKey::ROOT_PKG`]) rather
/// than by an imported dependency package.
///
/// Declarations without a recorded owner (single-file programs) belong to the root package.
#[must_use]
pub fn is_root_package_decl(decl_modules: &DeclModules, ns: DeclNamespace, name: &str) -> bool {
    decl_modules
        .get(ns, name)
        .is_none_or(|module| QualKey::split_module_id(module).0 == QualKey::ROOT_PKG)
}

/// Owners whose declarations a mutant site enumeration may visit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SiteOwners {
    /// Root-package declarations only (default automatic mutation).
    RootPackage,
    /// Every declaration, including dependency packages (explicit [`MutationScope`]s).
    Any,
}

/// Owning module of the mutable declaration `(ns, name)`, or `None` when it is excluded.
fn site_module(
    decl_modules: &DeclModules,
    excluded: &BTreeSet<DeclKey>,
    owners: SiteOwners,
    ns: DeclNamespace,
    name: &str,
) -> Option<String> {
    let in_scope = !excluded.contains(&(ns, name.to_owned()))
        && (owners == SiteOwners::Any || is_root_package_decl(decl_modules, ns, name));
    in_scope.then(|| decl_modules.get(ns, name).cloned().unwrap_or_default())
}

fn surface_sites(prog: &Program, excluded: &BTreeSet<DeclKey>) -> Vec<(String, SurfaceSite)> {
    let module_of = |ns, name: &str| {
        site_module(&prog.decl_modules, excluded, SiteOwners::RootPackage, ns, name)
    };
    let mut sites = Vec::new();
    for (idx, item) in prog.items.iter().enumerate() {
        match item {
            TopItem::Const {
                name,
                value: Expr::Int(..),
                ..
            } => sites.extend(
                module_of(DeclNamespace::Constant, name).map(|module| (module, (idx, None))),
            ),
            TopItem::Fn(f) => sites.extend(
                module_of(DeclNamespace::Value, &f.name).map(|module| (module, (idx, None))),
            ),
            TopItem::Machine(mach) => {
                let Some(module) = module_of(DeclNamespace::Machine, &mach.name) else {
                    continue;
                };
                for (mi, mitem) in mach.items.iter().enumerate() {
                    if matches!(mitem, MachineItem::Rule(_)) {
                        sites.push((module.clone(), (idx, Some(mi))));
                    }
                }
            }
            _ => {}
        }
    }
    sites
}

fn surface_edits(
    prog: &Program,
    (idx, rule): SurfaceSite,
    limit: usize,
) -> Vec<(String, TopItem)> {
    match &prog.items[idx] {
        TopItem::Const {
            name,
            ty,
            value: Expr::Int(n, sp),
            span,
        } => vec![(
            format!("const.{name}.bump"),
            TopItem::Const {
                name: name.clone(),
                ty: ty.clone(),
                value: Expr::Int(n.saturating_add(1), *sp),
                span: *span,
            },
        )],
        TopItem::Fn(f) => {
            let mut expr_muts = Vec::new();
            collect_expr_mutations(&f.body, &mut expr_muts, limit.min(3));
            expr_muts
                .into_iter()
                .map(|(tag, body)| {
                    let mut mf = f.clone();
                    mf.body = body;
                    (format!("fn.{}.{tag}", f.name), TopItem::Fn(mf))
                })
                .collect()
        }
        TopItem::Machine(mach) => {
            rule.map_or_else(Vec::new, |mi| surface_rule_edits(mach, mi))
        }
        _ => Vec::new(),
    }
}

/// Generate up to `cap` semantic mutants at the surface AST level and re-elaborate each into a
/// sealed [`CoreProgram`] (general to any Kayo spec, including `compose` sub-machines & SOACs).
///
/// Mutants have no SMT plan ([`CoreProgram::try_reseal_without_smt_plan`]).
///
/// Mutants are sampled round-robin across source modules, and across declarations within a module.
/// Only root-package declarations ([`is_root_package_decl`]) are mutated: an imported dependency
/// package owns its own mutation gates. Declarations in `excluded` are never mutated.
#[must_use]
pub fn generate_surface_mutants(
    prog: &Program,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
) -> Vec<(String, CoreProgram)> {
    without_recipes(surface_mutants_with(prog, cap, excluded, &|core| core))
}

/// Re-applicable edit behind one automatic mutant, retained in place of its [`CoreProgram`].
#[derive(Clone)]
pub struct MutantRecipe(RecipeKind);

#[derive(Clone)]
enum RecipeKind {
    Surface {
        program: Arc<Program>,
        item: usize,
        replacement: Box<TopItem>,
    },
    Core(CoreEdit),
    Grammar {
        grammar: usize,
        replacement: Box<super::core_ir::CoreGrammar>,
    },
}

impl MutantRecipe {
    /// What [`Self::apply`] checks about the mutant.
    #[must_use]
    pub const fn check(&self) -> MutantCheck {
        match &self.0 {
            RecipeKind::Surface { .. } => MutantCheck::Elaborated,
            RecipeKind::Core(_) | RecipeKind::Grammar { .. } => MutantCheck::Resealed,
        }
    }

    /// Rebuilds the mutant without its SMT plan; `base` must be the program the recipe was
    /// generated from.
    ///
    /// # Errors
    /// Returns the elaboration error of the mutated program.
    pub fn apply(&self, base: &CoreProgram) -> Result<CoreProgram, crate::lang::LangError> {
        match &self.0 {
            RecipeKind::Surface {
                program,
                item,
                replacement,
            } => elaborate_surface_edit(program, *item, replacement),
            RecipeKind::Core(edit) => base.try_reseal_without_smt_plan(|draft| edit(draft)),
            RecipeKind::Grammar {
                grammar,
                replacement,
            } => base.try_reseal_without_smt_plan(|draft| {
                draft.grammars[*grammar] = (**replacement).clone();
            }),
        }
    }
}

fn elaborate_surface_edit(
    program: &Program,
    item: usize,
    replacement: &TopItem,
) -> Result<CoreProgram, crate::lang::LangError> {
    let mut mutated = program.clone();
    mutated.items[item] = replacement.clone();
    check_and_elaborate_with_options(&mutated, false)
}

/// Labelled mutant recipes, each with the value `inspect` extracted from its program.
pub type InspectedMutants<T> = Vec<(String, (MutantRecipe, T))>;

fn without_recipes<T>(mutants: InspectedMutants<T>) -> Vec<(String, T)> {
    mutants
        .into_iter()
        .map(|(label, (_, inspected))| (label, inspected))
        .collect()
}

/// Same mutants as [`generate_surface_mutants`], handing each program to `inspect` on the calling
/// thread in sample order.
///
/// Programs are elaborated in parallel, and at most one per worker of [`kayo_par::pool`] is alive.
#[must_use]
pub fn surface_mutants_with<T>(
    prog: &Program,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
    inspect: &dyn Fn(CoreProgram) -> T,
) -> InspectedMutants<T> {
    let prog = Arc::new(super::desugar::desugar_program(prog).unwrap_or_else(|_| prog.clone()));
    let mut out = sample_stratified_speculative(
        surface_sites(&prog, excluded),
        cap,
        speculation_width(),
        |&site, limit| surface_edits(&prog, site, limit),
        |&(item, _), replacement| elaborate_surface_edit(&prog, item, replacement).ok(),
        |&(item, _), replacement, program| {
            let inspected = inspect(program);
            let recipe = MutantRecipe(RecipeKind::Surface {
                program: Arc::clone(&prog),
                item,
                replacement: Box::new(replacement),
            });
            (recipe, inspected)
        },
    );
    distinguish_mutants(&mut out);
    out
}

/// Generate up to `cap` semantic Core-IR mutants for `core` (consts, functions, machines).
///
/// Mutants have no SMT plan ([`CoreProgram::try_reseal_without_smt_plan`]).
///
/// Mutants are sampled round-robin across source modules, and across declarations within a module.
/// Only root-package declarations ([`is_root_package_decl`]) are mutated: an imported dependency
/// package owns its own mutation gates. Declarations in `excluded` are never mutated.
/// A constant that a type index names ([`CoreProgramData::type_index_consts`]) is never mutated.
/// Grammar auto-mutants are produced only by [`generate_grammar_auto_mutants_standalone`].
#[must_use]
pub fn generate_core_mutants(
    core: &CoreProgram,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
) -> Vec<(String, CoreProgram)> {
    without_recipes(core_mutants_with(core, cap, excluded, &|core| core))
}

/// Same mutants as [`generate_core_mutants`], handing each program to `inspect` as soon as it
/// seals so that at most one is alive.
#[must_use]
pub fn core_mutants_with<T>(
    core: &CoreProgram,
    cap: usize,
    excluded: &BTreeSet<DeclKey>,
    inspect: &dyn Fn(CoreProgram) -> T,
) -> InspectedMutants<T> {
    let mut out = sample_stratified(
        core_sites(core, excluded, SiteOwners::RootPackage),
        cap,
        |&site, limit| core_edits(core, site, limit),
        |_, edit| {
            let inspected = inspect(core.try_reseal_without_smt_plan(|draft| edit(draft)).ok()?);
            Some((MutantRecipe(RecipeKind::Core(edit)), inspected))
        },
    );
    distinguish_mutants(&mut out);
    out
}

type CoreEdit = Arc<dyn Fn(&mut CoreProgramData) + Send + Sync>;

#[derive(Clone, Copy)]
enum CoreSite {
    Const(usize),
    Fn(usize),
    Rule(usize, usize),
}

fn core_sites(
    core: &CoreProgram,
    excluded: &BTreeSet<DeclKey>,
    owners: SiteOwners,
) -> Vec<(String, CoreSite)> {
    let module_of =
        |ns, name: &str| site_module(&core.decl_modules, excluded, owners, ns, name);
    let mut sites = Vec::new();
    // Type indices hold the value of a constant as a literal, which a bump would not follow.
    let type_used = core.type_index_consts();
    for (idx, c) in core.consts.iter().enumerate() {
        if type_used.contains(c.name.as_str()) {
            continue;
        }
        sites.extend(
            module_of(DeclNamespace::Constant, &c.name).map(|m| (m, CoreSite::Const(idx))),
        );
    }
    for (idx, f) in core.fns.iter().enumerate() {
        if f.origin != crate::lang::core_ir::FnOrigin::Synthesized {
            sites.extend(module_of(DeclNamespace::Value, &f.name).map(|m| (m, CoreSite::Fn(idx))));
        }
    }
    for (mi, mach) in core.machines.iter().enumerate() {
        if let Some(module) = module_of(DeclNamespace::Machine, &mach.name) {
            for ri in 0..mach.rules.len() {
                sites.push((module.clone(), CoreSite::Rule(mi, ri)));
            }
        }
    }
    sites
}

fn core_edits(core: &CoreProgram, site: CoreSite, limit: usize) -> Vec<(String, CoreEdit)> {
    use super::core_ir::{Expr, WhereClause};
    let mut out: Vec<(String, CoreEdit)> = Vec::new();
    match site {
        CoreSite::Const(idx) => {
            let c = &core.consts[idx];
            if let Expr::Int(n, sp) = &c.value {
                let value = Expr::Int(n.saturating_add(1), sp.clone());
                out.push((
                    format!("const.{}.bump", c.name),
                    Arc::new(move |draft| draft.consts[idx].value = value.clone()),
                ));
            }
        }
        CoreSite::Fn(idx) => {
            let f = &core.fns[idx];
            let mut expr_muts = Vec::new();
            collect_core_mutations(core, &f.body, &mut expr_muts, limit);
            for (tag, body) in expr_muts {
                out.push((
                    format!("fn.{}.{tag}", f.name),
                    Arc::new(move |draft| draft.fns[idx].body = body.clone()),
                ));
            }
        }
        CoreSite::Rule(mi, ri) => {
            let mach = &core.machines[mi];
            let rule = &mach.rules[ri];
            let prefix = format!("machine.{}.rule.{}", mach.name, rule.name);
            for (wi, wc) in rule.where_clauses.iter().enumerate() {
                if matches!(wc, WhereClause::Requires(_)) {
                    out.push((
                        format!("{prefix}.drop-requires-{wi}"),
                        Arc::new(move |draft| {
                            draft.machines[mi].rules[ri].where_clauses.remove(wi);
                        }),
                    ));
                }
            }
            if let Some(st) = &rule.state_trans
                && matches!(&st.to, Expr::If { .. })
            {
                let mut expr_muts = Vec::new();
                collect_core_mutations(core, &st.to, &mut expr_muts, 2);
                for (tag, new_to) in expr_muts {
                    out.push((
                        format!("{prefix}.state.{tag}"),
                        Arc::new(move |draft| {
                            if let Some(mst) = &mut draft.machines[mi].rules[ri].state_trans {
                                mst.to = new_to.clone();
                            }
                        }),
                    ));
                }
            }
            for (di, diff) in rule.diffs.iter().enumerate() {
                if let Some(after) = &diff.after {
                    if !is_identity_tape_update(diff, after) {
                        out.push((
                            format!("{prefix}.tape.{}.drop-update", diff.tape),
                            Arc::new(move |draft| {
                                draft.machines[mi].rules[ri].diffs[di].after = None;
                            }),
                        ));
                    }
                    let mut expr_muts = Vec::new();
                    collect_core_mutations(core, after, &mut expr_muts, 2);
                    for (tag, new_after) in expr_muts {
                        out.push((
                            format!("{prefix}.tape.{}.{tag}", diff.tape),
                            Arc::new(move |draft| {
                                draft.machines[mi].rules[ri].diffs[di].after =
                                    Some(new_after.clone());
                            }),
                        ));
                    }
                }
            }
            if let Some(re) = &rule.ret_expr {
                let mut expr_muts = Vec::new();
                collect_core_mutations(core, re, &mut expr_muts, 2);
                for (tag, new_re) in expr_muts {
                    out.push((
                        format!("{prefix}.ret.{tag}"),
                        Arc::new(move |draft| {
                            draft.machines[mi].rules[ri].ret_expr = Some(new_re.clone());
                        }),
                    ));
                }
            }
        }
    }
    out
}

/// Precomputed original-grammar synthesis baseline hoisted ONCE per grammar across all candidate
/// grammar auto-mutants (`GGEN-4` perf fix: avoids re-synthesizing & re-parsing `orig` M times!).
#[derive(Clone)]
enum CachedOrigAst {
    Unchecked,
    Rejected,
    Parsed(Option<crate::lang::val::Val>),
}

struct PreparedGrammarBaseline<'a> {
    orig: &'a super::core_ir::CoreGrammar,
    orig_pos_texts: Vec<String>,
    orig_pos_asts: std::cell::RefCell<Vec<CachedOrigAst>>,
    orig_negatives: Vec<String>,
}

impl<'a> PreparedGrammarBaseline<'a> {
    fn prepare(orig: &'a super::core_ir::CoreGrammar) -> Option<Self> {
        if orig.is_data_dependent() || orig.scanner_machine().is_some() {
            return None;
        }
        let synth = crate::lang::grammar_gen::cached_default_synthesis(orig);
        let orig_pos_texts: Vec<String> = synth
            .positive_texts()
            .into_iter()
            .map(str::to_owned)
            .collect();
        let orig_pos_asts =
            std::cell::RefCell::new(vec![CachedOrigAst::Unchecked; orig_pos_texts.len()]);
        let orig_negatives = synth.negatives.iter().map(|n| n.text.clone()).collect();
        Some(Self {
            orig,
            orig_pos_texts,
            orig_pos_asts,
            orig_negatives,
        })
    }

    fn orig_ast_at(&self, idx: usize) -> CachedOrigAst {
        let mut cache = self.orig_pos_asts.borrow_mut();
        match &cache[idx] {
            CachedOrigAst::Unchecked => {}
            other => return other.clone(),
        }
        let p = crate::lang::cst::parse_grammar_cst_with_options(
            self.orig,
            &self.orig_pos_texts[idx],
            true,
        );
        let entry = if p.is_ok() {
            CachedOrigAst::Parsed(p.ast)
        } else {
            CachedOrigAst::Rejected
        };
        cache[idx] = entry.clone();
        entry
    }

    /// Classifies `mutated` against `self.orig` using fast-path Phase 2a (`orig` positive probes,
    /// parsed lazily on demand) and Phase 3 (`orig` negative probes via zero-CPCT
    /// `grammar_accepts_str`) BEFORE lazily synthesizing `S(G')` (with `max_negatives: 0`).
    fn classify(&self, mutated: &super::core_ir::CoreGrammar) -> Option<&'static str> {
        use crate::lang::cst::{grammar_accepts_str, parse_grammar_cst_with_options};
        use crate::lang::grammar_gen::{GrammarGenConfig, synthesize_for_grammar};

        if mutated.is_data_dependent() || mutated.scanner_machine().is_some() {
            return None;
        }

        // Phase 2a: parse S(G) under G' -> catches narrowing AND AST-changing!
        for (idx, text) in self.orig_pos_texts.iter().enumerate() {
            let CachedOrigAst::Parsed(orig_ast) = self.orig_ast_at(idx) else {
                continue;
            };
            let p_mut = parse_grammar_cst_with_options(mutated, text, true);
            if !p_mut.is_ok() {
                return Some("narrowing");
            }
            if orig_ast != p_mut.ast {
                return Some("ast-changing");
            }
        }

        // Phase 3: parse Pottier LR(1) (including completed `NonAssocReject`) & Lämmel negatives
        // of G under G' using fast zero-CPCT `grammar_accepts_str` -> catches widening!
        for neg in &self.orig_negatives {
            if grammar_accepts_str(mutated, neg) {
                return Some("widening");
            }
        }

        // Phase 2b (lazy fallback): synthesize S(G') (NO dead `negatives`!) and parse under G.
        let s_mut = synthesize_for_grammar(
            mutated,
            &GrammarGenConfig {
                max_k2: 48,
                max_negatives: 0,
                trailing_newline: false,
            },
        );
        for text in s_mut.positive_texts() {
            let p_mut = parse_grammar_cst_with_options(mutated, text, true);
            if !p_mut.is_ok() {
                continue;
            }
            let p_orig = parse_grammar_cst_with_options(self.orig, text, true);
            if !p_orig.is_ok() {
                return Some("widening");
            }
            if p_orig.ast != p_mut.ast {
                return Some("ast-changing");
            }
        }

        None
    }
}

fn rule_display_name(r: &super::core_ir::CoreGrammarRule, idx: usize) -> String {
    match &r.rhs {
        super::core_ir::GrammarRhs::Ctor { variant, .. }
        | super::core_ir::GrammarRhs::UnitCtor { variant, .. } => variant.clone(),
        super::core_ir::GrammarRhs::BracketVar(_) => format!("rule{idx}"),
    }
}

fn grammar_nonterms_productive(g: &super::core_ir::CoreGrammar, required_nts: &[usize]) -> bool {
    use super::core_ir::{GrammarItem, GrammarRepeat};
    let n = g.nonterms.len();
    if n == 0 {
        return false;
    }
    let name_to_idx: std::collections::BTreeMap<&str, usize> = g
        .nonterms
        .iter()
        .enumerate()
        .map(|(i, nt)| (nt.name.as_str(), i))
        .collect();
    let mut prod = vec![false; n];
    loop {
        let mut changed = false;
        for (ni, nt) in g.nonterms.iter().enumerate() {
            if prod[ni] {
                continue;
            }
            let ok = nt.rules.iter().any(|r| {
                r.items.iter().all(|it| match it {
                    GrammarItem::NonTerm(_) => prod[ni],
                    GrammarItem::TypedNonTerm {
                        nonterm, repeat, ..
                    } => match repeat {
                        GrammarRepeat::Opt
                        | GrammarRepeat::Many0
                        | GrammarRepeat::Sep0(_)
                        | GrammarRepeat::Sep0Trailing(_) => true,
                        GrammarRepeat::One
                        | GrammarRepeat::Many1
                        | GrammarRepeat::Sep1(_)
                        | GrammarRepeat::Sep1Trailing(_) => name_to_idx
                            .get(nonterm.as_str())
                            .is_none_or(|&idx| prod[idx]),
                    },
                    GrammarItem::Lit(_)
                    | GrammarItem::TokCap { .. }
                    | GrammarItem::TokVariant { .. }
                    | GrammarItem::ByteRead { .. } => true,
                })
            });
            if ok {
                prod[ni] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    required_nts.iter().all(|&i| prod.get(i).copied().unwrap_or(false))
}

fn sync_grammar_rules_and_clear_table(g: &mut super::core_ir::CoreGrammar) {
    g.lr_table = None;
    g.clear_runtime_cache();
    g.lr_table = Some(crate::lang::grammar_lr::cached_lalr1_table(g));
}

fn try_push_grammar_candidate(
    baseline: &PreparedGrammarBaseline<'_>,
    gi: usize,
    tag: &str,
    mutated_g: super::core_ir::CoreGrammar,
    cap: usize,
    out: &mut Vec<(usize, String, super::core_ir::CoreGrammar)>,
) -> bool {
    if out.len() >= cap {
        return false;
    }
    if mutated_g
        .lr_table
        .as_ref()
        .is_some_and(|t| t.state_limit_exceeded)
    {
        return false;
    }
    if let Some(kind) = baseline.classify(&mutated_g) {
        out.push((gi, format!("{tag}[{kind}]"), mutated_g));
        true
    } else {
        false
    }
}

/// Generates up to `cap` distinguishability-filtered `CoreGrammar` auto-mutants of root-package
/// grammars with a dedicated budget (so specs with many functions/machines never starve grammar
/// mutants to zero — `GGEN-4`).
#[must_use]
pub fn generate_grammar_auto_mutants_standalone(
    core: &CoreProgram,
    cap: usize,
) -> Vec<(String, CoreProgram)> {
    without_recipes(grammar_mutants_with(core, cap, &|core| core))
}

/// Same mutants as [`generate_grammar_auto_mutants_standalone`], handing each program to
/// `inspect` as soon as it seals so that at most one is alive.
#[must_use]
pub fn grammar_mutants_with<T>(
    core: &CoreProgram,
    cap: usize,
    inspect: &dyn Fn(CoreProgram) -> T,
) -> InspectedMutants<T> {
    let mut out = Vec::new();
    if cap > 0 && !core.grammars.is_empty() {
        generate_grammar_auto_mutants(core, cap, inspect, &mut out);
        distinguish_mutants(&mut out);
    }
    out
}

#[expect(
    clippy::too_many_lines,
    reason = "generates family-balanced distinguishability-filtered CoreGrammar auto-mutants (prec swap, assoc flip, EBNF flip, rule drop)"
)]
fn generate_grammar_auto_mutants<T>(
    core: &CoreProgram,
    cap: usize,
    inspect: &dyn Fn(CoreProgram) -> T,
    out: &mut InspectedMutants<T>,
) {
    use super::core_ir::{Assoc, CoreGrammar, GrammarItem, GrammarRepeat};

    // Collect lightweight `(grammar_idx, tag, CoreGrammar)` candidates across 4 distinct mutation
    // families across ALL nonterminals, classify them BEFORE resealing, interleave round-robin,
    // and ONLY call `core.try_reseal_without_smt_plan(...)` on the final `cap` winners (~4x fewer full reseals!).
    let mut prec_swaps: Vec<(usize, String, CoreGrammar)> = Vec::new();
    let mut assoc_flips: Vec<(usize, String, CoreGrammar)> = Vec::new();
    let mut ebnf_flips: Vec<(usize, String, CoreGrammar)> = Vec::new();
    let mut drop_rules: Vec<(usize, String, CoreGrammar)> = Vec::new();

    for (gi, g) in core.grammars.iter().enumerate() {
        if !is_root_package_decl(&core.decl_modules, DeclNamespace::Grammar, &g.name) {
            continue;
        }
        let Some(baseline) = PreparedGrammarBaseline::prepare(g) else {
            continue;
        };

        // (a) Precedence level swaps across all nonterminals.
        for (ni, nt) in g.nonterms.iter().enumerate() {
            if prec_swaps.len() >= cap {
                break;
            }
            let leveled: Vec<(usize, usize)> = nt
                .rules
                .iter()
                .enumerate()
                .filter_map(|(ri, r)| (r.level > 0).then_some((ri, r.level)))
                .collect();
            'prec_swap: for a in 0..leveled.len() {
                for b in (a + 1)..leveled.len() {
                    if prec_swaps.len() >= cap {
                        break 'prec_swap;
                    }
                    let (ra, la) = leveled[a];
                    let (rb, lb) = leveled[b];
                    if la == lb {
                        continue;
                    }
                    let mut dg = g.clone();
                    dg.nonterms[ni].rules[ra].level = lb;
                    dg.nonterms[ni].rules[rb].level = la;
                    sync_grammar_rules_and_clear_table(&mut dg);
                    let na = rule_display_name(&nt.rules[ra], ra);
                    let nb = rule_display_name(&nt.rules[rb], rb);
                    if try_push_grammar_candidate(
                        &baseline,
                        gi,
                        &format!("grammar.{}.{}.prec-swap-{na}-{nb}", g.name, nt.name),
                        dg,
                        cap,
                        &mut prec_swaps,
                    ) {
                        break 'prec_swap;
                    }
                }
            }
        }

        // (b) Associativity flips (`Left <-> Right`, `NonAssoc -> Left`).
        for (ni, nt) in g.nonterms.iter().enumerate() {
            if assoc_flips.len() >= cap {
                break;
            }
            for (ri, r) in nt.rules.iter().enumerate() {
                if assoc_flips.len() >= cap {
                    break;
                }
                if r.level == 0 {
                    continue;
                }
                let flipped = match r.assoc {
                    Assoc::Left => Assoc::Right,
                    Assoc::Right | Assoc::NonAssoc => Assoc::Left,
                };
                let mut dg = g.clone();
                dg.nonterms[ni].rules[ri].assoc = flipped;
                sync_grammar_rules_and_clear_table(&mut dg);
                let rn = rule_display_name(r, ri);
                try_push_grammar_candidate(
                    &baseline,
                    gi,
                    &format!("grammar.{}.{}.assoc-flip-{rn}", g.name, nt.name),
                    dg,
                    cap,
                    &mut assoc_flips,
                );
            }
        }

        // (c) Type-preserving EBNF quantifier flips (`Many1 <-> Many0`, `Sep1 <-> Sep0`),
        //     spreading across distinct nonterminals.
        for (ni, nt) in g.nonterms.iter().enumerate() {
            if ebnf_flips.len() >= cap {
                break;
            }
            'nt_ebnf: for (ri, r) in nt.rules.iter().enumerate() {
                for (ii, it) in r.items.iter().enumerate() {
                    if ebnf_flips.len() >= cap {
                        break 'nt_ebnf;
                    }
                    let GrammarItem::TypedNonTerm { repeat, .. } = it else {
                        continue;
                    };
                    let mut candidates: Vec<(&'static str, GrammarRepeat)> = Vec::new();
                    match repeat {
                        GrammarRepeat::Many1 => candidates.push(("ebnf-flip", GrammarRepeat::Many0)),
                        GrammarRepeat::Many0 => candidates.push(("ebnf-flip", GrammarRepeat::Many1)),
                        GrammarRepeat::Sep1(s) => {
                            candidates.push(("ebnf-flip", GrammarRepeat::Sep0(s.clone())));
                        }
                        GrammarRepeat::Sep0(s) => {
                            candidates.push(("ebnf-flip", GrammarRepeat::Sep1(s.clone())));
                        }
                        GrammarRepeat::Sep1Trailing(s) => {
                            candidates.push(("ebnf-flip", GrammarRepeat::Sep0Trailing(s.clone())));
                            candidates.push(("trailing-drop", GrammarRepeat::Sep1(s.clone())));
                        }
                        GrammarRepeat::Sep0Trailing(s) => {
                            candidates.push(("ebnf-flip", GrammarRepeat::Sep1Trailing(s.clone())));
                            candidates.push(("trailing-drop", GrammarRepeat::Sep0(s.clone())));
                        }
                        GrammarRepeat::Opt | GrammarRepeat::One => continue,
                    }
                    let rn = rule_display_name(r, ri);
                    let mut pushed_any = false;
                    for (kind_tag, flipped_rep) in candidates {
                        let mut dg = g.clone();
                        if let GrammarItem::TypedNonTerm { repeat, .. } =
                            &mut dg.nonterms[ni].rules[ri].items[ii]
                        {
                            *repeat = flipped_rep;
                        }
                        sync_grammar_rules_and_clear_table(&mut dg);
                        if try_push_grammar_candidate(
                            &baseline,
                            gi,
                            &format!("grammar.{}.{}.{kind_tag}-{rn}-{ii}", g.name, nt.name),
                            dg,
                            cap,
                            &mut ebnf_flips,
                        ) {
                            pushed_any = true;
                        }
                    }
                    if pushed_any {
                        break 'nt_ebnf;
                    }
                }
            }
        }

        // (d) Rule drop across distinct nonterminals with >= 2 alternatives, filtering out any
        //     drop that destroys CFG productivity of the mutated or start nonterminal via a
        //     bottom-up productivity fixpoint across all nonterminals.
        for (ni, nt) in g.nonterms.iter().enumerate() {
            if drop_rules.len() >= cap {
                break;
            }
            if nt.rules.len() < 2 {
                continue;
            }
            for drop_idx in (0..nt.rules.len()).rev() {
                if drop_rules.len() >= cap {
                    break;
                }
                let rn = rule_display_name(&nt.rules[drop_idx], drop_idx);
                let mut dg = g.clone();
                dg.nonterms[ni].rules.remove(drop_idx);
                if !grammar_nonterms_productive(&dg, &[0, ni]) {
                    continue;
                }
                sync_grammar_rules_and_clear_table(&mut dg);
                if try_push_grammar_candidate(
                    &baseline,
                    gi,
                    &format!("grammar.{}.{}.drop-rule-{rn}", g.name, nt.name),
                    dg,
                    cap,
                    &mut drop_rules,
                ) {
                    break;
                }
            }
        }
    }

    // Round-robin interleave across the 4 families and reseal ONLY the `cap` selected winners!
    let mut queues = [
        prec_swaps.into_iter(),
        assoc_flips.into_iter(),
        ebnf_flips.into_iter(),
        drop_rules.into_iter(),
    ];
    while out.len() < cap {
        let mut progressed = false;
        for q in &mut queues {
            if out.len() >= cap {
                break;
            }
            for (gi, tag, mut_g) in q.by_ref() {
                progressed = true;
                let recipe = MutantRecipe(RecipeKind::Grammar {
                    grammar: gi,
                    replacement: Box::new(mut_g),
                });
                if let Ok(m) = recipe.apply(core) {
                    out.push((tag, (recipe, inspect(m))));
                    break;
                }
            }
        }
        if !progressed {
            break;
        }
    }
}

fn is_identity_tape_update(
    diff: &super::core_ir::TapeDiff,
    after: &super::core_ir::Expr,
) -> bool {
    use super::core_ir::{Expr as E, Pat as P};
    matches!(
        (&diff.pat, after),
        (P::Bind(v) | P::At(v, _), E::Var(v2, _)) if v.id == v2.id
    )
}

fn collect_pat_bound_var_ids(pat: &super::core_ir::Pat, out: &mut BTreeSet<u32>) {
    use super::core_ir::{FieldPat, Pat as P};
    match pat {
        P::Bind(v) => {
            out.insert(v.id);
        }
        P::At(v, inner) => {
            out.insert(v.id);
            collect_pat_bound_var_ids(inner, out);
        }
        P::Or(a, b) | P::Tuple(a, b) => {
            collect_pat_bound_var_ids(a, out);
            collect_pat_bound_var_ids(b, out);
        }
        P::Some(p) | P::Ok(p) | P::Err(p) | P::ListSingle(p) => {
            collect_pat_bound_var_ids(p, out);
        }
        P::ListCons { head, tail } => {
            collect_pat_bound_var_ids(head, out);
            collect_pat_bound_var_ids(tail, out);
        }
        P::Ctor { args, .. } => {
            for a in args {
                collect_pat_bound_var_ids(a, out);
            }
        }
        P::CtorStruct { fields, .. } | P::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => collect_pat_bound_var_ids(p, out),
                    FieldPat::Shorthand(v) => {
                        out.insert(v.id);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        P::Bits(bfs) => {
            for bf in bfs {
                if let super::core_ir::BitField::Var { name, .. } = bf {
                    out.insert(name.id);
                }
            }
        }
        P::Wild
        | P::Int(_)
        | P::BigZ(_)
        | P::U256(_)
        | P::Float(_, _)
        | P::Bool(_)
        | P::Str(_)
        | P::EqVar(_)
        | P::None
        | P::ListEmpty => {}
    }
}

fn pat_uses_any_var(pat: &super::core_ir::Pat, vars: &BTreeSet<u32>) -> bool {
    use super::core_ir::{FieldPat, Pat as P};
    match pat {
        P::EqVar(v) => vars.contains(&v.id),
        P::At(_, q) | P::Some(q) | P::Ok(q) | P::Err(q) | P::ListSingle(q) => {
            pat_uses_any_var(q, vars)
        }
        P::Or(x, y) | P::Tuple(x, y) | P::ListCons { head: x, tail: y } => {
            pat_uses_any_var(x, vars) || pat_uses_any_var(y, vars)
        }
        P::Ctor { args, .. } => args.iter().any(|q| pat_uses_any_var(q, vars)),
        P::CtorStruct { fields, .. } | P::Struct { fields, .. } => fields.iter().any(|f| {
            matches!(f, FieldPat::Named(_, q) if pat_uses_any_var(q, vars))
        }),
        P::Wild
        | P::Int(_)
        | P::BigZ(_)
        | P::U256(_)
        | P::Float(..)
        | P::Bool(_)
        | P::Str(_)
        | P::Bind(_)
        | P::None
        | P::Bits(_)
        | P::ListEmpty => false,
    }
}

fn expr_uses_any_var(expr: &super::core_ir::Expr, vars: &BTreeSet<u32>) -> bool {
    use super::core_ir::{Expr as E, QueryClause};
    if vars.is_empty() {
        return false;
    }
    let direct = match expr {
        E::Var(v, _) | E::Quantifier { list_id: v, .. } => vars.contains(&v.id),
        E::Let { pat, .. } | E::IsPat { pat, .. } => pat_uses_any_var(pat, vars),
        E::Match { arms, .. } => arms.iter().any(|(p, _)| pat_uses_any_var(p, vars)),
        E::TemporalMatch { clauses, .. } => clauses.iter().any(|c| match c {
            QueryClause::RequiresForall { list_id, .. } => vars.contains(&list_id.id),
            QueryClause::Let(p, _) => pat_uses_any_var(p, vars),
            QueryClause::Requires(_) => false,
        }),
        _ => false,
    };
    if direct {
        return true;
    }
    let mut found = false;
    super::core_ir::for_each_child(expr, &mut |child| {
        if !found && expr_uses_any_var(child, vars) {
            found = true;
        }
    });
    found
}

fn core_expr_children(x: &mut super::core_ir::Expr) -> Vec<&mut super::core_ir::Expr> {
    use super::core_ir::Expr as E;
    match x {
        E::Binary { lhs: a, rhs: b, .. }
        | E::Let {
            value: a, body: b, ..
        }
        | E::Tuple(a, b, _) => vec![a.as_mut(), b.as_mut()],
        E::Some(inner, _)
        | E::Ok(inner, _)
        | E::Err(inner, _)
        | E::Unary { expr: inner, .. }
        | E::Try(inner, _, _) => vec![inner.as_mut()],
        E::QualCall {
            args: Some(args), ..
        }
        | E::Call { args, .. } => args.iter_mut().collect(),
        E::MethodCall { base, args, .. } => {
            let mut v = Vec::with_capacity(1 + args.len());
            v.push(base.as_mut());
            v.extend(args.iter_mut());
            v
        }
        E::Match { arms, .. } => arms.iter_mut().map(|(_, x)| x).collect(),
        E::If {
            cond,
            then_br,
            else_br,
            ..
        } => vec![cond.as_mut(), then_br.as_mut(), else_br.as_mut()],
        // Lambdas have no Core node of their own: elaboration inlines them here.
        E::ListFold {
            list, init, body, ..
        } => vec![list.as_mut(), init.as_mut(), body.as_mut()],
        E::Quantifier { pred, .. } => vec![pred.as_mut()],
        _ => vec![],
    }
}

fn collect_match_arm_mutations(
    e: &super::core_ir::Expr,
    arms: &[(super::core_ir::Pat, super::core_ir::Expr)],
    out: &mut Vec<(String, super::core_ir::Expr)>,
    limit: usize,
) {
    let portable: Vec<bool> = arms
        .iter()
        .map(|(pat, body)| {
            let mut bound = BTreeSet::new();
            collect_pat_bound_var_ids(pat, &mut bound);
            !expr_uses_any_var(body, &bound)
        })
        .collect();
    for i in 0..arms.len() {
        if out.len() >= limit {
            break;
        }
        if let Some(j) =
            (0..arms.len()).find(|&j| j != i && portable[j] && arms[j].1 != arms[i].1)
        {
            let mut x = e.clone();
            if let super::core_ir::Expr::Match { arms: xarms, .. } = &mut x {
                xarms[i].1 = arms[j].1.clone();
            }
            out.push((format!("match-arm-{i}-to-{j}"), x));
        }
    }
}

fn collect_core_mutations(
    core: &CoreProgram,
    e: &super::core_ir::Expr,
    out: &mut Vec<(String, super::core_ir::Expr)>,
    limit: usize,
) {
    use super::core_ir::{CtorOwner, Expr as E, QualTarget, VariantKind};
    if out.len() >= limit {
        return;
    }
    match e {
        E::Binary { op, .. } => {
            if let Some(alt) = flip_binop(*op) {
                let mut x = e.clone();
                if let E::Binary { op: xop, .. } = &mut x {
                    *xop = alt;
                }
                out.push((format!("binop-{op:?}-to-{alt:?}"), x));
            }
        }
        E::If { .. } => {
            let mut x = e.clone();
            if let E::If {
                then_br, else_br, ..
            } = &mut x
            {
                std::mem::swap(then_br, else_br);
            }
            out.push(("swap-if".into(), x));
        }
        E::Bool(b, ty) => {
            out.push(("flip-bool".into(), E::Bool(!*b, ty.clone())));
        }
        E::Some(_, ty) => {
            out.push(("some-to-none".into(), E::None(ty.clone())));
        }
        E::QualCall {
            owner: Some(CtorOwner::Enum),
            target:
                QualTarget::Ctor {
                    enum_name,
                    owner: CtorOwner::Enum,
                    variant,
                },
            args: None,
            ..
        } => {
            if let Some(decl) = core.enums.iter().find(|ed| ed.name == *enum_name) {
                for sib in &decl.variants {
                    if out.len() >= limit {
                        break;
                    }
                    if matches!(sib.kind, VariantKind::Unit) && sib.name != *variant {
                        let mut x = e.clone();
                        if let E::QualCall { op, target, .. } = &mut x {
                            op.clone_from(&sib.name);
                            *target = QualTarget::Ctor {
                                enum_name: enum_name.clone(),
                                owner: CtorOwner::Enum,
                                variant: sib.name.clone(),
                            };
                        }
                        out.push((format!("ctor-{enum_name}-{variant}-to-{}", sib.name), x));
                    }
                }
            }
        }
        E::Match { arms, .. } if arms.len() >= 2 => {
            collect_match_arm_mutations(e, arms, out, limit);
        }
        _ => {}
    }
    for (i, child) in core_expr_children(&mut e.clone()).into_iter().enumerate() {
        if out.len() >= limit {
            break;
        }
        let mut changes = vec![];
        collect_core_mutations(core, child, &mut changes, limit.saturating_sub(out.len()));
        for (tag, value) in changes {
            if out.len() >= limit {
                break;
            }
            let mut y = e.clone();
            *core_expr_children(&mut y)[i] = value;
            out.push((tag, y));
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive surface AST expression mutator across all Expr variants"
)]
fn collect_expr_mutations(expr: &Expr, out: &mut Vec<(String, Expr)>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    match expr {
        Expr::Binary { op, lhs, rhs, span } => {
            if let Some(alt) = flip_binop(*op) {
                out.push((
                    format!("binop-{op:?}-to-{alt:?}"),
                    Expr::Binary {
                        op: alt,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                        span: *span,
                    },
                ));
            }
            let mut lhs_m = Vec::new();
            collect_expr_mutations(lhs, &mut lhs_m, limit.saturating_sub(out.len()));
            for (t, new_l) in lhs_m {
                out.push((
                    t,
                    Expr::Binary {
                        op: *op,
                        lhs: Box::new(new_l),
                        rhs: rhs.clone(),
                        span: *span,
                    },
                ));
            }
            let mut rhs_m = Vec::new();
            collect_expr_mutations(rhs, &mut rhs_m, limit.saturating_sub(out.len()));
            for (t, new_r) in rhs_m {
                out.push((
                    t,
                    Expr::Binary {
                        op: *op,
                        lhs: lhs.clone(),
                        rhs: Box::new(new_r),
                        span: *span,
                    },
                ));
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            out.push((
                "swap-if".to_owned(),
                Expr::If {
                    cond: cond.clone(),
                    then_br: else_br.clone(),
                    else_br: then_br.clone(),
                    span: *span,
                },
            ));
            for (child, part) in [cond, then_br, else_br].into_iter().enumerate() {
                let mut edits = Vec::new();
                collect_expr_mutations(part, &mut edits, limit.saturating_sub(out.len()));
                for (tag, edited) in edits {
                    let mut parts = [cond.clone(), then_br.clone(), else_br.clone()];
                    *parts[child] = edited;
                    let [cond, then_br, else_br] = parts;
                    out.push((
                        tag,
                        Expr::If {
                            cond,
                            then_br,
                            else_br,
                            span: *span,
                        },
                    ));
                }
            }
        }
        Expr::Bool(b, sp) => {
            out.push(("flip-bool".to_owned(), Expr::Bool(!b, *sp)));
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let mut vm = Vec::new();
            collect_expr_mutations(value, &mut vm, limit.saturating_sub(out.len()));
            for (t, new_v) in vm {
                out.push((
                    t,
                    Expr::Let {
                        pat: pat.clone(),
                        ty: ty.clone(),
                        value: Box::new(new_v),
                        body: body.clone(),
                        span: *span,
                    },
                ));
            }
            let mut bm = Vec::new();
            collect_expr_mutations(body, &mut bm, limit.saturating_sub(out.len()));
            for (t, new_b) in bm {
                out.push((
                    t,
                    Expr::Let {
                        pat: pat.clone(),
                        ty: ty.clone(),
                        value: value.clone(),
                        body: Box::new(new_b),
                        span: *span,
                    },
                ));
            }
        }
        Expr::Lambda { params, body, span } => {
            let mut bm = Vec::new();
            collect_expr_mutations(body, &mut bm, limit.saturating_sub(out.len()));
            for (t, new_b) in bm {
                out.push((
                    t,
                    Expr::Lambda {
                        params: params.clone(),
                        body: Box::new(new_b),
                        span: *span,
                    },
                ));
            }
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
            ..
        } => {
            for (ai, a) in args.iter().enumerate() {
                if out.len() >= limit {
                    break;
                }
                let mut am = Vec::new();
                collect_expr_mutations(a, &mut am, limit.saturating_sub(out.len()));
                for (t, new_a) in am {
                    let mut new_args = args.clone();
                    new_args[ai] = new_a;
                    out.push((
                        t,
                        Expr::QualCall {
                            explicit_type_args: Vec::new(),
                            ns: ns.clone(),
                            op: op.clone(),
                            args: Some(new_args),
                            span: *span,
                        },
                    ));
                }
            }
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            for (ai, (_, ab)) in arms.iter().enumerate() {
                if out.len() >= limit {
                    break;
                }
                let mut am = Vec::new();
                collect_expr_mutations(ab, &mut am, limit.saturating_sub(out.len()));
                for (t, new_ab) in am {
                    let mut new_arms = arms.clone();
                    new_arms[ai].1 = new_ab;
                    out.push((
                        t,
                        Expr::Match {
                            scrutinee: scrutinee.clone(),
                            arms: new_arms,
                            span: *span,
                        },
                    ));
                }
            }
        }
        _ => {}
    }
}

const fn flip_binop(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Add => Some(BinOp::Sub),
        BinOp::Sub | BinOp::Mul => Some(BinOp::Add),
        BinOp::Lt | BinOp::Le => Some(BinOp::Gt),
        BinOp::Gt | BinOp::Ge => Some(BinOp::Lt),
        BinOp::Eq => Some(BinOp::Ne),
        BinOp::Ne => Some(BinOp::Eq),
        BinOp::And => Some(BinOp::Or),
        BinOp::Or => Some(BinOp::And),
        _ => None,
    }
}

/// For every `(case, leg)` that returned [`LegVerdict::Agree`] on a runtime backend leg, synthesize
/// a source-mutated twin and verify the backend still agrees with `core-eval` (anti-hardcoding!).
#[must_use]
pub fn run_differential_mutants(
    cases: &[(String, PathBuf, String)],
    compare: &CompareReport,
    legs: &[CompareLeg],
) -> DifferentialMutantReport {
    let mut report = DifferentialMutantReport::default();
    for (case_meta, (id, _, src)) in compare.cases.iter().zip(cases.iter()) {
        let agreeing_legs: Vec<CompareLeg> = legs
            .iter()
            .copied()
            .filter(|&l| {
                !matches!(l, CompareLeg::CoreEval | CompareLeg::Tooling)
                    && matches!(case_meta.legs.get(l.as_str()), Some(LegVerdict::Agree))
            })
            .collect();
        if agreeing_legs.is_empty() {
            continue;
        }
        let Some(mutated_src) = synthesize_source_twin(src) else {
            continue;
        };
        let expected = evaluate_leg(CompareLeg::CoreEval, &mutated_src);
        for leg in agreeing_legs {
            report.checked += 1;
            let actual = evaluate_leg(leg, &mutated_src);
            let leg_name = leg.as_str();
            match judge_leg(leg, &expected, &actual) {
                verdict if verdict.determination().is_holds() => report.agreed += 1,
                LegVerdict::Incomplete { reason } => report.inconclusive.push(format!(
                    "{id} [{leg_name}]: mutated twin did not complete ({reason})"
                )),
                other => report.disagreements.push(format!(
                    "{id} [{leg_name}]: mutated twin diverged ({other:?})"
                )),
            }
        }
    }
    report
}

fn synthesize_source_twin(src: &str) -> Option<String> {
    // 1. Bump the first `const ... = <int>` initializer
    if let Some(mutated) = bump_const_int(src) {
        return Some(mutated);
    }
    // 2. Bump a standalone integer literal inside the `test` block (perturbing runtime inputs)
    if let Some(mutated) = bump_test_int_literal(src) {
        return Some(mutated);
    }
    // 3. Flip a whole-word `true` <-> `false` inside the `test` block
    if let Some(mutated) = flip_test_bool(src) {
        return Some(mutated);
    }
    // 4. Perturb a digit inside a string literal in `test` (e.g. grammar inputs `"1 + 2 * 3"`)
    if let Some(mutated) = bump_test_string_digit(src) {
        return Some(mutated);
    }
    None
}

fn bump_const_int(src: &str) -> Option<String> {
    let pos = src.find("const ")?;
    let eq_rel = src[pos..].find(" = ")?;
    let num_start = pos + eq_rel + 3;
    let digits_len = src[num_start..]
        .bytes()
        .take_while(u8::is_ascii_digit)
        .count();
    if digits_len == 0
        || src
            .as_bytes()
            .get(num_start + digits_len)
            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return None;
    }
    let n = src[num_start..num_start + digits_len].parse::<u64>().ok()?;
    let next = if n >= 250 { n.saturating_sub(1) } else { n + 1 };
    let mut out = String::with_capacity(src.len() + 2);
    out.push_str(&src[..num_start]);
    let _ = write!(out, "{next}");
    out.push_str(&src[num_start + digits_len..]);
    Some(out)
}

fn bump_test_int_literal(src: &str) -> Option<String> {
    let tpos = src
        .find("\ntest ")
        .map_or_else(|| src.find("test "), |p| Some(p + 1))?;
    let brace = src[tpos..].find('{')?;
    let start = tpos + brace + 1;
    let bytes = src.as_bytes();
    let mut i = start;
    let mut in_str = false;
    while i < bytes.len() {
        if bytes[i] == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
            i += 1;
            continue;
        }
        if !in_str && bytes[i].is_ascii_digit() {
            let prev_is_ident =
                i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let mut end = i;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            let next_is_ident =
                end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if !prev_is_ident
                && !next_is_ident
                && let Ok(n) = src[i..end].parse::<u64>()
            {
                let next = if n >= 250 { n.saturating_sub(1) } else { n + 1 };
                let mut out = String::with_capacity(src.len() + 2);
                out.push_str(&src[..i]);
                let _ = write!(out, "{next}");
                out.push_str(&src[end..]);
                return Some(out);
            }
            i = end;
            continue;
        }
        i += 1;
    }
    None
}

fn flip_test_bool(src: &str) -> Option<String> {
    let tpos = src
        .find("\ntest ")
        .map_or_else(|| src.find("test "), |p| Some(p + 1))?;
    for (needle, repl) in [("true", "false"), ("false", "true")] {
        if let Some(rel) = src[tpos..].find(needle) {
            let idx = tpos + rel;
            let end = idx + needle.len();
            let bytes = src.as_bytes();
            let prev_ok =
                idx == 0 || !(bytes[idx - 1].is_ascii_alphanumeric() || bytes[idx - 1] == b'_');
            let next_ok =
                end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if prev_ok && next_ok {
                let mut out = String::with_capacity(src.len() + 1);
                out.push_str(&src[..idx]);
                out.push_str(repl);
                out.push_str(&src[end..]);
                return Some(out);
            }
        }
    }
    None
}

fn bump_test_string_digit(src: &str) -> Option<String> {
    let tpos = src
        .find("\ntest ")
        .map_or_else(|| src.find("test "), |p| Some(p + 1))?;
    let bytes = src.as_bytes();
    let mut i = tpos;
    let mut in_str = false;
    while i < bytes.len() {
        if bytes[i] == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
            i += 1;
            continue;
        }
        if in_str && bytes[i].is_ascii_digit() {
            let next = if bytes[i] == b'9' { b'8' } else { bytes[i] + 1 };
            let mut out = String::with_capacity(src.len());
            out.push_str(&src[..i]);
            out.push(next as char);
            out.push_str(&src[i + 1..]);
            return Some(out);
        }
        i += 1;
    }
    None
}

/// Helper converting [`EvalOutcome`] directly to [`CanonicalOutcome`] (runtime phase).
#[must_use]
pub fn eval_outcome_to_canonical(outcome: EvalOutcome) -> CanonicalOutcome {
    match outcome {
        EvalOutcome::Finished(v) => CanonicalOutcome::Finished {
            value: canonicalize_val(&v),
        },
        EvalOutcome::Refused(code) => CanonicalOutcome::Refused {
            code,
            phase: RefusalPhase::Runtime,
        },
        EvalOutcome::Incomplete { reason } => CanonicalOutcome::Incomplete { reason },
        EvalOutcome::SoundnessFault { reason } => CanonicalOutcome::SoundnessFault { reason },
    }
}

/// Summary of Lean trace translation validation across concrete machine cases.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanTraceValidationSummary {
    /// Total concrete traces checked by Lean's kernel.
    pub checked: usize,
    /// Total transitions validated across all traces.
    pub transitions: usize,
    /// Validation errors (empty when every trace matches `<M>Run` under Lean).
    pub failures: Vec<String>,
}

/// Validate concrete `CoreEval` machine traces against emitted Lean `<M>Step`/`<M>Run`
/// transition relations using Lean's kernel (`decide`/`rfl`).
#[must_use]
pub fn run_lean_trace_translation_validation(
    cases: &[(String, CoreProgram)],
    prelude_dir: &std::path::Path,
) -> LeanTraceValidationSummary {
    let mut summary = LeanTraceValidationSummary::default();
    for (id, core) in cases {
        if core.machines.is_empty() {
            continue;
        }
        match crate::lang::backend::lean::validate_core_eval_trace_in_lean(core, prelude_dir) {
            Ok(rep) => {
                summary.checked += 1;
                summary.transitions += rep.transitions_checked;
            }
            Err(e) => {
                summary.failures.push(format!("{id}: {e}"));
            }
        }
    }
    summary
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::compare::soundness_fault_tests::{FAULTY, with_fault};

    #[test]
    fn a_fault_of_the_baseline_or_of_a_checked_mutant_is_not_a_kill() {
        let core = elaborate_spec(&format!("{FAULTY}test t {{ touch(1) }}")).expect("spec");
        let bad = with_fault(&core);
        let run = crate::lang::core_eval::eval_program_all_tests;
        for (baseline, mutant, check, defect) in [
            (&core, &bad, MutantCheck::Elaborated, true),
            (&core, &bad, MutantCheck::Resealed, false),
            (&bad, &core, MutantCheck::Resealed, true),
            (&bad, &bad, MutantCheck::Resealed, true),
        ] {
            let replay = replay_mutant("t", &run(baseline), mutant, check);
            assert_eq!(replay.fault.is_some(), defect, "{check:?}: {:?}", replay.fault);
            assert_eq!(replay.killers.is_empty(), defect, "{check:?}: {:?}", replay.killers);
            assert_eq!(replay.issue, None);
            let mut report = MutationKillReport::default();
            record_mutant_kills("t", [("m".to_owned(), replay)], &mut report);
            assert_eq!(report.soundness_faults.len(), usize::from(defect));
        }
    }

    #[test]
    fn metamorphic_properties_use_the_shared_transform_checker() {
        let case = |id: &str, src: &str| (id.to_owned(), PathBuf::from(id), src.to_owned());
        let cases = [
            case("ok", "fn f(x: Int) -> Int { x + 1 }\nfn g(y: Int) -> Int { f(y) }\ntest t { g(1) }"),
            case("refused", "test t { missing() }"),
            case("taken", "fn __kayo_transform_probe(x: Int) -> Int { x }\ntest t { 1 }"),
        ];
        let props = run_metamorphic_properties(&cases);
        let transforms = &props[0];
        assert_eq!(transforms.name, "source-transforms");
        assert_eq!((transforms.checked, transforms.passed), (2, 1));
        assert!(
            transforms.failures[0].starts_with("taken: IndependentFn: transformed program was rejected"),
            "{:?}",
            transforms.failures
        );
        assert_eq!((props[1].checked, props[1].passed), (2, 2), "{:?}", props[1].failures);
    }

    #[test]
    fn evaluate_test_returns_the_outcome_and_the_hits_of_one_test() {
        let core = elaborate_spec("fn f() -> Int { 1 }\ntest a { 2 }\ntest b { f() }").expect("spec");
        let run = |i: usize| evaluate_test(&core, &core.tests[i]);
        let (a, b) = (run(0), run(1));
        assert_ne!(a.outcome, b.outcome);
        assert!(a.coverage.1.is_empty());
        assert_eq!(b.coverage.1.get("f"), Some(&1));
    }

    fn diag(level: &str, code: Option<&str>, message: &str) -> String {
        serde_json::json!({
            "$message_type": "diagnostic",
            "level": level,
            "message": message,
            "code": code.map(|c| serde_json::json!({ "code": c, "explanation": null })),
        })
        .to_string()
    }

    #[test]
    fn typestate_probe_is_zero_arg_associated_fn_path() {
        assert_eq!(
            typestate_probe_src("Door", "Closed", Some("open")),
            "pub fn probe() { let _ = spec::DoorClosed::open; }\n"
        );
        assert_eq!(
            typestate_probe_src("Door", "Closed", Some("loop")),
            "pub fn probe() { let _ = spec::DoorClosed::r#loop; }\n"
        );
        assert_eq!(
            typestate_probe_src("Door", "Step", None),
            "pub fn probe() { let _ = core::mem::size_of::<spec::DoorStateHandle_Step>(); }\n"
        );
    }

    #[test]
    fn typestate_probe_controls() {
        let real = [
            diag(
                "error",
                Some("E0599"),
                "no function or associated item named `open` found for struct `DoorOpen` in the current scope",
            ),
            diag("error", None, "aborting due to 1 previous error"),
            diag(
                "failure-note",
                None,
                "For more information about this error, try `rustc --explain E0599`.",
            ),
        ]
        .join("\n");
        assert!(negative_probe_is_e0599(&real, "open"));

        let vacuous_arity = [
            diag(
                "error",
                Some("E0061"),
                "this method takes 1 argument but 0 arguments were supplied",
            ),
            diag("error", None, "aborting due to 1 previous error"),
        ]
        .join("\n");
        assert!(!negative_probe_is_e0599(&vacuous_arity, "open"));

        let wrong_item = diag(
            "error",
            Some("E0599"),
            "no function or associated item named `close` found for struct `DoorOpen`",
        );
        assert!(!negative_probe_is_e0599(&wrong_item, "open"));

        let broken_probe = diag("error", Some("E0433"), "failed to resolve: use of undeclared crate");
        assert!(!negative_probe_is_e0599(&broken_probe, "open"));
        assert!(!negative_probe_is_e0599("", "open"));
    }

    #[test]
    fn symmetric_purdom_grammar_auto_mutants_classify_narrowing_widening_and_ast_changing() {
        let src = r#"
enum Expr { Num(Int), Add(Expr, Expr), Mul(Expr, Expr), Eq(Expr, Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        a:Expr "==" b:Expr <-> Expr::Eq(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            left Expr::Mul;
            left Expr::Add;
            non_assoc Expr::Eq;
        }
    }
}
"#;
        let core = crate::lang::elaborate_spec(src).expect("elaborate ExprG");
        assert!(
            generate_core_mutants(&core, 12, &BTreeSet::new())
                .iter()
                .all(|(tag, _)| !tag.starts_with("grammar.")),
            "Core-IR mutants must not duplicate grammar auto-mutants"
        );
        let mutants = generate_grammar_auto_mutants_standalone(&core, 12);
        assert!(
            mutants.iter().any(|(tag, _)| tag.contains("prec-swap") && tag.ends_with("[ast-changing]")),
            "expected ast-changing prec-swap grammar mutant, got: {:?}",
            mutants.iter().map(|(t, _)| t).collect::<Vec<_>>()
        );
        assert!(
            mutants.iter().any(|(tag, _)| tag.contains("assoc-flip") && tag.ends_with("[widening]")),
            "expected widening non_assoc->left assoc-flip grammar mutant, got: {:?}",
            mutants.iter().map(|(t, _)| t).collect::<Vec<_>>()
        );
        assert!(
            mutants.iter().any(|(tag, _)| tag.contains("drop-rule") && tag.ends_with("[narrowing]")),
            "expected narrowing drop-rule grammar mutant, got: {:?}",
            mutants.iter().map(|(t, _)| t).collect::<Vec<_>>()
        );
        // Constructor-named tags (not raw indices!)
        assert!(
            mutants.iter().any(|(tag, _)| tag.contains("prec-swap-Mul-Add")
                || tag.contains("prec-swap-Add-Eq")
                || tag.contains("prec-swap-Eq-Add")),
            "expected constructor-named prec-swap tag, got: {:?}",
            mutants.iter().map(|(t, _)| t).collect::<Vec<_>>()
        );

        // Sabotage test: Phase 3 `NonAssocReject` MUST synthesize a completed probe (e.g. `0 == 0 == 0`)
        // that `NonAssoc -> Left` accepts directly via `grammar_accepts_str` (independent of k=2)!
        let orig_g = &core.grammars[0];
        let synth = crate::lang::grammar_gen::cached_default_synthesis(orig_g);
        let non_assoc_negs: Vec<&str> = synth
            .negatives
            .iter()
            .filter(|n| matches!(n.kind, crate::lang::grammar_gen::NegativeKind::NonAssocReject { .. }))
            .map(|n| n.text.as_str())
            .collect();
        assert!(
            !non_assoc_negs.is_empty(),
            "expected NonAssocReject probe for non_assoc Expr::Eq"
        );
        let eq_left_mutant = core
            .try_reseal(|draft| {
                let dg = &mut draft.grammars[0];
                for r in &mut dg.nonterms[0].rules {
                    if matches!(r.rhs, crate::lang::core_ir::GrammarRhs::Ctor { ref variant, .. } if variant == "Eq") {
                        r.assoc = crate::lang::core_ir::Assoc::Left;
                    }
                }
                sync_grammar_rules_and_clear_table(dg);
            })
            .expect("reseal eq-left");
        assert!(
            non_assoc_negs
                .iter()
                .any(|neg| crate::lang::cst::grammar_accepts_str(&eq_left_mutant.grammars[0], neg)),
            "completed NonAssocReject probe must be accepted by NonAssoc->Left mutant! probes={non_assoc_negs:?}"
        );

        // Ill-typed `Opt -> One` EBNF mutation MUST NOT be emitted.
        let opt_src = r#"
enum OptWrap { Wrap(Option<Int>) }
tokens OptLex { #[skip] Ws = "[ \t\r\n]+", Num: Int = "[0-9]+", }
grammar OptG: OptLex <-> OptWrap {
    OptWrap { "x" n:Num? <-> OptWrap::Wrap(n); }
}
"#;
        let opt_core = crate::lang::elaborate_spec(opt_src).expect("elaborate OptG");
        let opt_muts = generate_grammar_auto_mutants_standalone(&opt_core, 8);
        assert!(
            !opt_muts.iter().any(|(t, _)| t.contains("ebnf-flip")),
            "Opt -> One must never be emitted as an auto-mutant: {:?}",
            opt_muts.iter().map(|(t, _)| t).collect::<Vec<_>>()
        );
    }

    #[test]
    fn spread_keeps_order_within_budget_and_spaces_picks_beyond_it() {
        assert_eq!(spread(vec![0, 1, 2], 3), [0, 1, 2]);
        assert_eq!(spread(vec![0, 1, 2], 9), [0, 1, 2]);
        assert_eq!(spread(vec![0, 1, 2], 0), [0, 1, 2]);
        assert_eq!(spread((0..8).collect(), 2), [2, 6, 0, 1, 3, 4, 5, 7]);
        assert!(spread(Vec::<u8>::new(), 4).is_empty());
    }

    #[test]
    fn speculative_sampling_draws_the_sequential_sample() {
        let mut rejections = 0;
        for seed in 0..24usize {
            let site_count = seed % 11;
            let sites: Vec<(String, usize)> = (0..site_count)
                .map(|site| (format!("m{}", (site * 7 + seed) % (1 + seed % 4)), site))
                .collect();
            let expand = |&site: &usize, limit: usize| -> Vec<(String, usize)> {
                let len = (site * 5 + seed * 3) % 14;
                (0..len.min(limit.max(6)))
                    .map(|nth| (format!("s{site}.e{nth}"), site * 100 + nth))
                    .collect()
            };
            let accepts = |edit: usize| {
                let hash = blake3::hash(format!("{seed}/{edit}").as_bytes());
                usize::from(hash.as_bytes()[0]) % 4 >= seed % 5
            };
            for cap in [0, 1, 2, 3, 7, 16, usize::MAX] {
                let calls = std::cell::RefCell::new(Vec::new());
                let expected = sample_stratified(sites.clone(), cap, expand, |&site, edit| {
                    accepts(edit).then(|| {
                        calls.borrow_mut().push(edit);
                        (site, edit)
                    })
                });
                for width in [1, 2, 3, 8, 64] {
                    let live = std::sync::atomic::AtomicUsize::new(0);
                    let rejected = std::sync::atomic::AtomicUsize::new(0);
                    let committed = std::cell::RefCell::new(Vec::new());
                    let got = sample_stratified_speculative(
                        sites.clone(),
                        cap,
                        width,
                        expand,
                        |_, &edit| {
                            if !accepts(edit) {
                                rejected.fetch_add(1, Ordering::Relaxed);
                                return None;
                            }
                            live.fetch_add(1, Ordering::Relaxed);
                            Some(LiveGuard(&live))
                        },
                        |&site, edit, built| {
                            assert!(live.load(Ordering::Relaxed) <= width);
                            drop(built);
                            committed.borrow_mut().push(edit);
                            (site, edit)
                        },
                    );
                    assert_eq!(got, expected, "seed {seed} cap {cap} width {width}");
                    assert_eq!(committed.into_inner(), *calls.borrow());
                    assert_eq!(live.into_inner(), 0);
                    rejections += rejected.into_inner();
                }
            }
        }
        assert!(rejections > 0);
    }

    struct LiveGuard<'a>(&'a std::sync::atomic::AtomicUsize);

    impl Drop for LiveGuard<'_> {
        fn drop(&mut self) {
            self.0.fetch_sub(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn parallel_surface_mutants_equal_the_sequential_sample() {
        let src = "const K: U8 = 255;
            const L: Int = 4;
            fn f(x: Int) -> Int { if x > 0 { x + L } else { x * 2 } }
            fn g(x: Int) -> Bool { f(x) > 3 && x < 10 }
            machine Acc {
                tapes { total: Int }
                rule add(v: Int) { total: t => t + f(v) + 1, }
            }
            test t { f(3) }
            test u { Acc::init({ total: 0 }).add(2).last.tapes.total }";
        let prog = parse_program(src).expect("parse");
        let desugared = crate::lang::desugar::desugar_program(&prog).expect("desugar");
        let excluded = BTreeSet::new();
        let rejected = std::cell::Cell::new(0);
        for cap in [0, 1, 2, 5, 64, usize::MAX] {
            let mut expected = sample_stratified(
                surface_sites(&desugared, &excluded),
                cap,
                |&site, limit| surface_edits(&desugared, site, limit),
                |&(item, _), replacement| {
                    let program = elaborate_surface_edit(&desugared, item, &replacement).ok();
                    rejected.set(rejected.get() + usize::from(program.is_none()));
                    program
                },
            );
            distinguish_mutants(&mut expected);
            let order = std::cell::RefCell::new(Vec::new());
            let got = surface_mutants_with(&prog, cap, &excluded, &|program| {
                order.borrow_mut().push(program.semantic_digest.clone());
                program
            });
            let digests: Vec<String> =
                expected.iter().map(|(_, p)| p.semantic_digest.clone()).collect();
            assert_eq!(order.into_inner(), digests, "inspection order at cap {cap}");
            for (_, (recipe, program)) in &got {
                assert_eq!(&recipe.apply(program).expect("rebuild"), program);
            }
            assert_eq!(without_recipes(got), expected, "cap {cap}");
        }
        assert!(rejected.get() > 0, "the fixture must exercise adaptive redraw");
    }

    #[test]
    fn mutants_are_sampled_round_robin_across_modules_and_functions() {
        type Generate<'a> = &'a dyn Fn(usize, &BTreeSet<DeclKey>) -> Vec<(String, CoreProgram)>;

        fn owners(mutants: &[(String, CoreProgram)]) -> Vec<&str> {
            mutants
                .iter()
                .map(|(tag, _)| tag.split('.').nth(1).expect("declaration"))
                .collect()
        }

        let dir = std::env::temp_dir().join(format!(
            "kayo-stratified-mutants-{}-{}",
            std::process::id(),
            NEG_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        for (file, src) in [
            (
                "helpers.kayo",
                "pub fn h0(x: Int) -> Int { x + 1 - 2 }\npub fn h1(x: Int) -> Int { x + 2 - 3 }\n",
            ),
            (
                "theory.kayo",
                "pub fn t0(x: Int) -> Int { x + 3 - 4 }\npub fn t1(x: Int) -> Int { x + 4 - 5 }\n",
            ),
            (
                "main.kayo",
                "import helpers::{h0, h1};\nimport theory::{t0, t1};\nfn m0(x: Int) -> Int { h0(x) + h1(x) - t0(x) - t1(x) }\ntest t { m0(1) }\n",
            ),
        ] {
            fs::write(dir.join(file), src).expect("write module");
        }
        let prog = crate::lang::load_program_with_imports(&dir.join("main.kayo")).expect("load");
        let core = check_and_elaborate(&prog).expect("elaborate");
        let generators: [Generate<'_>; 2] = [
            &|cap, excluded| generate_surface_mutants(&prog, cap, excluded),
            &|cap, excluded| generate_core_mutants(&core, cap, excluded),
        ];
        for generator in generators {
            let excluded = ["t0", "t1", "h0"]
                .map(|name| (DeclNamespace::Value, name.to_owned()))
                .into();
            let scoped = generator(1000, &excluded);
            let mut functions = owners(&scoped);
            functions.dedup();
            functions.sort_unstable();
            functions.dedup();
            assert_eq!(functions, ["h1", "m0"]);

            let generate = |cap| generator(cap, &BTreeSet::new());
            let round = generate(3);
            let mut modules: Vec<char> = owners(&round)
                .iter()
                .filter_map(|name| name.chars().next())
                .collect();
            modules.sort_unstable();
            assert_eq!(modules, ['h', 'm', 't'], "{:?}", owners(&round));

            let wide = generate(6);
            let mut functions = owners(&wide);
            functions.sort_unstable();
            functions.dedup();
            assert_eq!(functions, ["h0", "h1", "m0", "t0", "t1"]);

            let tags = |mutants: Vec<(String, CoreProgram)>| -> Vec<String> {
                mutants.into_iter().map(|(tag, _)| tag).collect()
            };
            assert_eq!(tags(generate(6)), tags(wide));
            let all = tags(generate(1000));
            let distinct: std::collections::BTreeSet<&String> = all.iter().collect();
            assert_eq!(distinct.len(), all.len());
            assert!(all.len() > 6 && all.len() < 1000, "{all:?}");
            assert!(generate(0).is_empty());
        }
        let _ = fs::remove_dir_all(&dir);
    }

    /// Dependency package `dep` (module `dep::m`) with several functions and a machine.
    const MULTI_PKG_DEP: &str = "pub fn d0(x: Int) -> Int { x + 1 - 2 }\n\
        pub fn d1(x: Int) -> Int { x * 2 + 3 }\n\
        pub fn d2(x: Int) -> Bool { x > 3 && x < 10 }\n\
        pub fn d3(x: Int) -> Int { if x > 0 { x - 1 } else { x + 1 } }\n\
        pub machine Counter {\n    tapes { n: Int }\n    rule bump(v: Int) {\n        n: c => c + v + 1,\n    }\n}\n";

    /// Root package `app` importing every declaration of [`MULTI_PKG_DEP`].
    const MULTI_PKG_APP: &str = "import dep::m::{d0, d1, d2, d3, Counter};\n\
        const K: Int = 4;\n\
        fn r0(x: Int) -> Int { d0(x) + d1(x) - 1 }\n\
        fn r1(x: Int) -> Bool { d2(x) || x == 7 }\n\
        machine Acc {\n    tapes { total: Int }\n    rule add(v: Int) {\n        total: t => t + r0(v) + K,\n    }\n}\n\
        test t0 { r0(3) }\n\
        test t1 { r1(4) }\n\
        test t2 { Acc::init({ total: 0 }).add(2).last.tapes.total }\n\
        test t3 { Counter::init({ n: 0 }).bump(5).last.tapes.n + d3(2) }\n";

    /// Writes the `app -> dep` workspace under `root` and returns the `app` entry path.
    fn write_multi_pkg(root: &Path) -> PathBuf {
        let write = |rel: &str, contents: &str| {
            let path = root.join(rel);
            fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            fs::write(path, contents).expect("write");
        };
        write(
            "dep/kayo.toml",
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nentry = \"m.kayo\"\n",
        );
        write("dep/m.kayo", MULTI_PKG_DEP);
        write(
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
        );
        write("app/main.kayo", MULTI_PKG_APP);
        root.join("app/main.kayo")
    }

    #[test]
    fn automatic_mutants_target_only_root_package_declarations() {
        let dir = std::env::temp_dir().join(format!(
            "kayo-root-pkg-mutants-{}-{}",
            std::process::id(),
            NEG_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let entry = write_multi_pkg(&dir);
        let (prog, core) =
            crate::lang::load_and_elaborate_with_overrides(&entry, &std::collections::BTreeMap::new())
                .expect("load app -> dep");

        let dep_decls = [
            (DeclNamespace::Value, "d0"),
            (DeclNamespace::Value, "d1"),
            (DeclNamespace::Value, "d2"),
            (DeclNamespace::Value, "d3"),
            (DeclNamespace::Machine, "Counter"),
        ];
        let root_decls = [
            (DeclNamespace::Constant, "K"),
            (DeclNamespace::Value, "r0"),
            (DeclNamespace::Value, "r1"),
            (DeclNamespace::Machine, "Acc"),
        ];
        for (ns, name) in dep_decls {
            assert!(!is_root_package_decl(&core.decl_modules, ns, name), "{name}");
            assert!(!is_root_package_decl(&prog.decl_modules, ns, name), "{name}");
        }
        for (ns, name) in root_decls {
            assert!(is_root_package_decl(&core.decl_modules, ns, name), "{name}");
        }

        let owners = |mutants: &[(String, CoreProgram)]| -> BTreeSet<String> {
            mutants
                .iter()
                .map(|(tag, _)| tag.split('.').nth(1).expect("declaration").to_owned())
                .collect()
        };
        let root_names: BTreeSet<String> =
            root_decls.iter().map(|(_, n)| (*n).to_owned()).collect();
        let dep_names: BTreeSet<String> = dep_decls.iter().map(|(_, n)| (*n).to_owned()).collect();

        let core_mutants = generate_core_mutants(&core, usize::MAX, &BTreeSet::new());
        assert_eq!(owners(&core_mutants), root_names, "core mutants");
        let surface_mutants = generate_surface_mutants(&prog, usize::MAX, &BTreeSet::new());
        let surface_owners = owners(&surface_mutants);
        assert!(surface_owners.is_disjoint(&dep_names), "{surface_owners:?}");
        assert_eq!(surface_owners, root_names, "surface mutants");

        let explicit = sample_scoped_mutants(&core, MutantOrigin::Impl, usize::MAX, &BTreeSet::new());
        let explicit_owners = owners(&explicit.0);
        assert!(dep_names.is_subset(&explicit_owners), "{explicit_owners:?}");
        assert!(root_names.is_subset(&explicit_owners), "{explicit_owners:?}");
        let _ = fs::remove_dir_all(&dir);
    }

    const IF_SRC: &str =
        "fn f(x: Int) -> Int { if x > 0 { x + 1 } else { x * 2 } } test t { f(3) }";
    const LAMBDA_SRC: &str = "fn f(xs: List<Int>) -> Int { List::fold(xs, 0, |acc, x| acc + x) } \
        test t { f([1, 2]) }";

    #[test]
    fn core_mutator_reaches_if_and_lambda_children() {
        let if_tags = ["swap-if", "binop-Gt-to-Lt", "binop-Add-to-Sub", "binop-Mul-to-Add"];
        for (src, want) in [(IF_SRC, &if_tags[..]), (LAMBDA_SRC, &["binop-Add-to-Sub"][..])] {
            let core = crate::lang::elaborate_spec(src).expect("elaborate");
            let body = &core.fns.iter().find(|f| f.name == "f").expect("f").body;
            let mut edits = Vec::new();
            collect_core_mutations(&core, body, &mut edits, usize::MAX);
            assert!(edits.iter().all(|(_, edited)| edited != body), "{edits:?}");
            assert_eq!(edits.iter().map(|(tag, _)| tag.as_str()).collect::<Vec<_>>(), want);

            let sealed = generate_core_mutants(&core, 64, &BTreeSet::new());
            for tag in want {
                let label = format!("fn.f.{tag}");
                assert!(sealed.iter().any(|(l, _)| *l == label), "{label} must seal");
            }
        }
    }

    #[test]
    fn core_mutator_never_changes_a_const_that_indexes_a_type() {
        let labels = |src: &str| -> BTreeSet<String> {
            let core = crate::lang::elaborate_spec(src).expect("elaborate");
            let generated = generate_core_mutants(&core, usize::MAX, &BTreeSet::new());
            let scoped =
                sample_scoped_mutants(&core, MutantOrigin::Spec, usize::MAX, &BTreeSet::new()).0;
            let labels: BTreeSet<String> = generated.into_iter().map(|(l, _)| l).collect();
            assert_eq!(labels, scoped.into_iter().map(|(l, _)| l).collect(), "{src}");
            labels.into_iter().filter(|l| l.starts_with("const.")).collect()
        };
        let base = "struct Word<const N: Nat> { v: Int }\nconst B: Int = 4;\nconst W: Int = B + 4;\n\
                    const V: Int = 8;\nconst FREE: Int = 5;\n";
        let bumps = |names: &[&str]| -> BTreeSet<String> {
            names.iter().map(|n| format!("const.{n}.bump")).collect()
        };
        assert_eq!(labels(base), bumps(&["B", "V", "FREE"]));
        for user in [
            "fn f(w: Word<W>, v: Word<V>) -> Int { FREE }",
            "fn f<const N: Nat>() -> Int { N }\ntest t { f::<W>() + f::<V>() }",
            "relation r(w: Word<W>, v: Word<V>);",
        ] {
            assert_eq!(labels(&format!("{base}{user}\n")), bumps(&["FREE"]), "{user}");
        }
    }

    #[test]
    fn surface_mutator_reaches_if_and_lambda_children() {
        for (src, tag) in [
            (IF_SRC, "binop-Gt-to-Lt"),
            (IF_SRC, "binop-Add-to-Sub"),
            (IF_SRC, "binop-Mul-to-Add"),
            (LAMBDA_SRC, "binop-Add-to-Sub"),
        ] {
            let prog = parse_program(src).expect("parse");
            let body = prog
                .items
                .iter()
                .find_map(|item| match item {
                    TopItem::Fn(f) => Some(&f.body),
                    _ => None,
                })
                .expect("fn");
            let mut edits = Vec::new();
            collect_expr_mutations(body, &mut edits, usize::MAX);
            assert!(edits.iter().any(|(t, _)| t == tag), "{tag}: {edits:?}");
        }
    }

    #[test]
    fn mutant_replays_are_recorded_without_retaining_programs() {
        let prog = parse_program(IF_SRC).expect("parse");
        let core = check_and_elaborate(&prog).expect("elaborate");
        let mut report = MutationKillReport::default();
        mutate_program("case", &prog, &core, 8, &mut report);
        assert_eq!(
            report.total,
            generate_surface_mutants(&prog, 8, &BTreeSet::new()).len()
        );
        assert_eq!(report.killed + report.survived.len(), report.total, "{report:?}");
        assert!(report.killed_tags.contains(&"case::fn.f.swap-if".to_owned()), "{report:?}");
    }

    #[test]
    fn core_mutator_limit_keeps_a_prefix_of_the_edit_sequence() {
        let core = crate::lang::elaborate_spec(IF_SRC).expect("elaborate");
        let edits = |limit| {
            let mut out = Vec::new();
            collect_core_mutations(&core, &core.fns[0].body, &mut out, limit);
            out
        };
        let all = edits(usize::MAX);
        for limit in 0..=all.len() {
            assert_eq!(edits(limit), all[..limit], "limit {limit}");
        }
    }

    #[test]
    fn grammar_nonterms_productive_accepts_terminal_typed_nonterm() {
        let src = r#"
enum TermList { Items(List<Str>) }
tokens TermLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar TermG: TermLex <-> TermList {
    TermList {
        xs:Ident+ <-> TermList::Items(xs);
    }
}
"#;
        let core = crate::lang::elaborate_spec(src).expect("elaborate TermG");
        assert!(
            grammar_nonterms_productive(&core.grammars[0], &[0]),
            "TypedNonTerm referencing a terminal token must be treated as productive"
        );
    }

    const Q5_SRC: &str = "
fn spec_big(x: U8, y: U8) -> Bool { ((x < y) && (x != 3)) || ((y == 4) && (x > 1)) || (x == 200) || (y >= 17) || ((x <= 9) && (y != 8)) || ((x > 30) && (y < 40)) || (x == 77) }
fn impl_big(x: U8, y: U8) -> Bool { ((x < y) && (x != 3)) || ((y == 4) && (x > 1)) || (x == 200) || (y >= 17) }
test t0 { spec_big(1, 2) }
test t1 { impl_big(1, 2) }
";

    fn q5_scope() -> MutationScope {
        MutationScope {
            spec: BTreeSet::from([(DeclNamespace::Value, "spec_big".to_owned())]),
            relation: BTreeSet::new(),
            impl_decls: BTreeSet::from([(DeclNamespace::Value, "impl_big".to_owned())]),
        }
    }

    fn excluded_but(core: &CoreProgram, keep: &str) -> BTreeSet<DeclKey> {
        core.fns
            .iter()
            .filter(|f| f.name != keep)
            .map(|f| (DeclNamespace::Value, f.name.clone()))
            .collect()
    }

    #[test]
    fn q5_kills_the_whole_specification_population_whatever_the_cap() {
        let core = crate::lang::elaborate_spec(Q5_SRC).expect("elaborate");
        let (full, population) = sample_scoped_mutants(
            &core,
            MutantOrigin::Spec,
            usize::MAX,
            &excluded_but(&core, "spec_big"),
        );
        assert!(population > 16, "population {population}");
        let reports = run_scoped_mutation_kills(&core, &q5_scope(), 2);
        assert_eq!(reports[&MutantOrigin::Spec].total, full.len(), "spec mutants are never capped");
        assert_eq!(reports[&MutantOrigin::Impl].total, 2, "impl mutants are sampled");
    }

    #[test]
    fn q5_sample_seed_ignores_declarations_outside_the_scope() {
        let labels = |src: &str| -> Vec<String> {
            let core = crate::lang::elaborate_spec(src).expect("elaborate");
            sample_scoped_mutants(&core, MutantOrigin::Impl, 3, &excluded_but(&core, "impl_big"))
                .0
                .into_iter()
                .map(|(l, _)| l)
                .collect()
        };
        let base = labels(Q5_SRC);
        for extra in [
            "law grind: forall x: U8. x == x;\n",
            "struct Grind { a: U8 }\n",
            "fn grind(x: U8) -> U8 { x }\n",
        ] {
            assert_eq!(labels(&format!("{Q5_SRC}{extra}")), base, "{extra}");
        }
    }

    #[test]
    fn core_mutator_produces_killable_algebraic_and_state_machine_mutants() {
        let src = r"
pub enum PinRead {
    Unpinned,
    Present(U8),
    Dangling,
}
pub fn spec_pin_read(p: Option<U8>) -> PinRead {
    match p {
        Option::None => PinRead::Unpinned,
        Option::Some(v) => PinRead::Present(v),
    }
}
pub machine CasSpec {
    tapes {
        pinned: Option<U8>,
    }
    rule pin(v: U8) {
        pinned: _ => Option::Some(v),
    }
    rule gc_sweep() {
        pinned: p => p,
    }
    rule read_pinned() -> PinRead {
        pinned: p,
    } where {
        spec_pin_read(p)
    }
}
test t_unpinned {
    assert(CasSpec::init({ pinned: Option::None }).read_pinned().last.tapes.pinned == Option::None);
    spec_pin_read(Option::None)
}
test t_pinned {
    let t = CasSpec::init({ pinned: Option::None }).pin(7).gc_sweep();
    assert(t.last.tapes.pinned == Option::Some(7));
    spec_pin_read(t.last.tapes.pinned)
}
";
        let core = crate::lang::elaborate_spec(src).expect("elaborate CasSpec");
        let mutants = generate_core_mutants(&core, usize::MAX, &BTreeSet::new());
        let labels: BTreeSet<&str> = mutants.iter().map(|(l, _)| l.as_str()).collect();
        assert!(
            labels.contains("machine.CasSpec.rule.pin.tape.pinned.drop-update"),
            "{labels:?}"
        );
        assert!(
            labels.contains("machine.CasSpec.rule.pin.tape.pinned.some-to-none"),
            "{labels:?}"
        );
        assert!(
            !labels.contains("machine.CasSpec.rule.gc_sweep.tape.pinned.drop-update"),
            "identity tape update must not emit equivalent drop-update mutant: {labels:?}"
        );
        assert!(
            labels.contains("fn.spec_pin_read.match-arm-1-to-0"),
            "{labels:?}"
        );
        assert!(
            labels.contains("fn.spec_pin_read.ctor-PinRead-Unpinned-to-Dangling"),
            "{labels:?}"
        );
        let scope = MutationScope {
            spec: BTreeSet::from([
                (DeclNamespace::Machine, "CasSpec".to_owned()),
                (DeclNamespace::Value, "spec_pin_read".to_owned()),
            ]),
            relation: BTreeSet::new(),
            impl_decls: BTreeSet::new(),
        };
        let reports = run_scoped_mutation_kills(&core, &scope, 16);
        let spec = &reports[&MutantOrigin::Spec];
        assert!(spec.total >= 4, "{spec:?}");
        assert_eq!(spec.killed, spec.total, "all CasSpec mutants must be killed: {spec:?}");
    }

    #[test]
    fn match_arm_using_binder_via_eq_var_or_quantifier_is_not_portable() {
        use crate::lang::core_ir::{
            CoreTy, CovSite, Expr as CoreExpr, IntWidth, Pat as CorePat, QueryClause, VarId,
        };

        let src = "fn quant_arm(x: Option<List<U8>>) -> Bool { match x { Option::Some(xs) => (forall elem in xs. elem > 0), Option::None => true } }\ntest t { quant_arm(Option::Some([1])) }";
        let core = crate::lang::elaborate_spec(src).expect("elaborate quantifier arm");
        let f = core.fns.iter().find(|f| f.name == "quant_arm").expect("quant_arm");
        let mut edits = Vec::new();
        collect_core_mutations(&core, &f.body, &mut edits, usize::MAX);
        let tags: Vec<&str> = edits.iter().map(|(t, _)| t.as_str()).collect();
        assert!(!tags.contains(&"match-arm-1-to-0"), "quant_arm arm 0 uses xs: {tags:?}");
        assert!(tags.contains(&"match-arm-0-to-1"), "quant_arm arm 1 is portable: {tags:?}");

        let var = |id, name: &str| VarId { id, name_hint: name.to_owned() };
        let (v, other) = (var(7, "v"), var(1, "other"));
        let u8_ty = CoreTy::Int(IntWidth::U8);
        let opt_ty = CoreTy::Option(Box::new(u8_ty.clone()));
        let other_e = || Box::new(CoreExpr::Var(other.clone(), u8_ty.clone()));
        let b_true = || CoreExpr::Bool(true, CoreTy::Bool);
        let b_false = || CoreExpr::Bool(false, CoreTy::Bool);
        let eq_cases = [
            (
                "is_pat",
                CoreExpr::IsPat { expr: other_e(), pat: CorePat::EqVar(v.clone()), result_ty: CoreTy::Bool },
            ),
            (
                "let_pat",
                CoreExpr::Let {
                    pat: CorePat::Tuple(Box::new(CorePat::Wild), Box::new(CorePat::EqVar(v.clone()))),
                    ty: None,
                    value: Box::new(CoreExpr::Tuple(
                        Box::new(CoreExpr::Int(0, u8_ty.clone())),
                        other_e(),
                        CoreTy::Pair(Box::new(u8_ty.clone()), Box::new(u8_ty.clone())),
                    )),
                    body: Box::new(b_true()),
                    result_ty: CoreTy::Bool,
                },
            ),
            (
                "match_pat",
                CoreExpr::Match {
                    scrutinee: other_e(),
                    arms: vec![(CorePat::EqVar(v.clone()), b_true()), (CorePat::Wild, b_false())],
                    result_ty: CoreTy::Bool,
                    site: CovSite::UNASSIGNED,
                },
            ),
            (
                "temporal_requires_forall",
                CoreExpr::TemporalMatch {
                    trace: other_e(),
                    s1: var(10, "s1"),
                    mid: var(11, "mid"),
                    s2: var(12, "s2"),
                    clauses: vec![QueryClause::RequiresForall {
                        var: var(13, "m"),
                        list_id: v.clone(),
                        pred: b_true(),
                    }],
                    then_br: Box::new(b_true()),
                    else_br: Box::new(b_false()),
                    result_ty: CoreTy::Bool,
                },
            ),
        ];
        let vars = BTreeSet::from([v.id]);
        for (label, arm0_body) in eq_cases {
            assert!(expr_uses_any_var(&arm0_body, &vars), "{label}: must detect binder");
            let arm0_ref = arm0_body.clone();
            let outer = CoreExpr::Match {
                scrutinee: Box::new(CoreExpr::Var(other.clone(), opt_ty.clone())),
                arms: vec![
                    (CorePat::Some(Box::new(CorePat::Bind(v.clone()))), arm0_body),
                    (CorePat::None, b_false()),
                ],
                result_ty: CoreTy::Bool,
                site: CovSite::UNASSIGNED,
            };
            let mut outer_edits = Vec::new();
            collect_core_mutations(&core, &outer, &mut outer_edits, usize::MAX);
            assert!(
                !outer_edits.iter().any(|(t, m)| {
                    t == "match-arm-1-to-0"
                        && matches!(m, CoreExpr::Match { arms, .. } if arms[1].1 == arm0_ref)
                }),
                "{label}: outer arm 0 must NOT be copied into arm 1"
            );
        }
    }
}

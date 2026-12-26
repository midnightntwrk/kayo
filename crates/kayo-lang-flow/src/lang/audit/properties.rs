//! Structural and solver-backed assertions over sealed specifications.
mod codec;
mod structure;
use super::{
    AuditSettings, AxisScore, GapItem, GapSeverity, ProofAuditSummary, review::ReviewLedger,
};
use crate::lang::{
    backend::lean::{GeneratedLibrary, LeanBackend, LeanLayout, SpecRoot, audit, obligations},
    cache::{
        ArtifactCache, CacheKey, LeanPackageAuditKey, load_outcome_record, store_outcome_record,
    },
    core_ir::{CoreMachine, CoreProgram},
    prove,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

macro_rules! policy {
    ($name:ident, $default:ident, $($variant:ident),+) => {
        #[doc = concat!("Policy values for ", stringify!($name), ".")]
        #[derive(Debug,Default,Clone,Copy,PartialEq,Eq,Serialize,Deserialize)]
        #[serde(rename_all="snake_case")]
        pub enum $name {
            /// Default policy.
            #[default] $default,
            $(#[doc = stringify!($variant)] $variant),+
        }
    };
}

policy!(DeterminismRequirement, Any, Strict, Ordered);
policy!(ProgressRequirement, Any, DeadlockFree, NoDeadRules);
policy!(TotalityRequirement, Any, TotalFns);
policy!(StepComplexityRequirement, Any, O1);
policy!(CodecPolicyRequirement, Any, Roundtrip, Bijective);
policy!(BoundsRequirement, Any, Strict);
policy!(LeanProofsRequirement, Advisory, Verified);
policy!(LawsRequirement, NoRefutations, AllProved);
policy!(NoninterferenceRequirement, Any, Strict);

fn default_true() -> bool {
    true
}

/// Evidence for a single effective property requirement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecProperty {
    /// Manifest key.
    pub policy: String,
    /// Effective value after overrides.
    pub requirement: String,
    /// Specification or declaration under test.
    pub subject: String,
    /// Whether this assertion participates in gate accounting.
    #[serde(default = "default_true")]
    pub gated: bool,
    /// True for advisory measurements and for met or explicitly waived obligations.
    pub holds: bool,
    /// Counterexamples and inconclusive checks.
    pub failures: Vec<String>,
    /// Successful checks and discharges.
    pub evidence: Vec<String>,
    /// Explicitly waived obligations.
    pub waivers: Vec<String>,
}

impl SpecProperty {
    fn advisory(mut self) -> Self {
        self.gated = false;
        self.holds = true;
        self.evidence.append(&mut self.failures);
        self
    }

    fn measured(
        policy: &str,
        requirement: impl Serialize,
        subject: &str,
        gated: bool,
        evidence: String,
    ) -> Self {
        Self {
            gated,
            evidence: vec![evidence],
            ..Self::new(policy, requirement, subject, vec![])
        }
    }

    fn new(
        policy: &str,
        requirement: impl Serialize,
        subject: &str,
        failures: Vec<String>,
    ) -> Self {
        let requirement = serde_json::to_string(&requirement)
            .expect("serializable policy")
            .trim_matches('"')
            .to_owned();
        Self {
            policy: policy.into(),
            requirement,
            subject: subject.into(),
            gated: true,
            holds: failures.is_empty(),
            failures,
            evidence: vec![],
            waivers: vec![],
        }
    }
}

impl AuditSettings {
    pub(super) fn strict_bounds(&self) -> bool {
        self.fail_on_bounds_warnings || self.bounds == BoundsRequirement::Strict
    }
    pub(super) fn needs_proofs(&self) -> bool {
        self.lean_proofs == LeanProofsRequirement::Verified
            || self.strict_bounds()
            || self.laws == LawsRequirement::AllProved
            || self.determinism == DeterminismRequirement::Strict
            || self
                .determinism_overrides
                .values()
                .any(|v| *v == DeterminismRequirement::Strict)
    }
}

const NO_PROOF_PACKAGE: &str = "missing Lean proof package (lean/)";

fn check_sources(dir: &Path, generated: &GeneratedLibrary) -> Result<(), String> {
    for file in &generated.output.files {
        if std::fs::read_to_string(dir.join(&file.path)).as_ref().ok() != Some(&file.contents) {
            return Err(format!("missing or stale generated module {}", file.path));
        }
    }
    Ok(())
}

/// The generated library of `core` in the proof package `dir`.
fn generated_library(core: &CoreProgram, dir: &Path) -> Result<GeneratedLibrary, String> {
    let root = SpecRoot::detect(dir).unwrap_or_default();
    LeanLayout::for_package(core, root, dir)
        .and_then(|layout| LeanBackend::generate_library(core, &layout))
        .map_err(|e| e.to_string())
}

pub(super) struct LiveAudit {
    digest: kayo_cas_core::ContentDigest,
    result: Result<audit::AuditSummary, String>,
    /// The built package, unless the result is from a cache.
    stage: Option<audit::Stage>,
}

fn audit_package(
    dir: &Path,
    policy: ProofPolicy<'_>,
    cache: Option<&dyn ArtifactCache>,
) -> Result<(audit::AuditSummary, audit::Stage), String> {
    let _timer = crate::lang::Profile::start("proof.audit");
    let audit_policy = policy.audit_policy();
    let stage = audit::stage_package(dir, &audit_policy).map_err(|e| e.to_string())?;
    let summary = audit::audit_stage(&stage, policy.paranoid, &audit_policy, cache)
        .map_err(|e| e.to_string())?;
    Ok((summary, stage))
}

/// Audit of a Lean package, and whether its verdict is from `cache`.
///
/// A verdict applies to the digest of every input of the package and to the trust base, so a hit
/// needs no build.
///
/// # Errors
/// Returns why the audit rejects the package, or why its inputs cannot be read.
pub fn audit_lean_package(
    dir: &Path,
    paranoid: bool,
    kore_lean_roots: &[String],
    cache: Option<&dyn ArtifactCache>,
) -> Result<(audit::AuditSummary, bool), String> {
    let policy = ProofPolicy::requested(paranoid, kore_lean_roots);
    audit::initialize_manifest(dir).map_err(|e| e.to_string())?;
    let digest = audit::package_digest(dir).map_err(|e| e.to_string())?;
    let verdicts = cache.map(|cache| ProofCache::new(cache, &digest, &BTreeMap::new(), policy));
    if let Some((summary, _)) = verdicts.as_ref().and_then(ProofCache::load) {
        return Ok((summary, true));
    }
    let (summary, _) = audit_package(dir, policy, cache)?;
    if let Some(verdicts) = verdicts
        && policy.evidence_gap(&summary).is_none()
        && audit::package_digest(dir).is_ok_and(|now| now == digest)
    {
        verdicts.store(&summary, &BTreeMap::new());
    }
    Ok((summary, false))
}

pub(super) fn live_audit(
    dir: &Path,
    core: &CoreProgram,
    paranoid: bool,
    kore_lean_roots: &[String],
    cache: Option<&dyn ArtifactCache>,
) -> Result<LiveAudit, String> {
    let policy = ProofPolicy::requested(paranoid, kore_lean_roots);
    let mut stage = None;
    let mut live = live_audit_with(dir, core, policy, cache, || {
        let (summary, built) = audit_package(dir, policy, cache)?;
        stage = Some(built);
        Ok(summary)
    })?;
    live.stage = stage;
    Ok(live)
}

fn live_audit_with(
    dir: &Path,
    core: &CoreProgram,
    policy: ProofPolicy<'_>,
    cache: Option<&dyn ArtifactCache>,
    run_audit: impl FnOnce() -> Result<audit::AuditSummary, String>,
) -> Result<LiveAudit, String> {
    let digest = audit::package_digest(dir).map_err(|e| e.to_string())?;
    let generated = generated_library(core, dir)?;
    check_sources(dir, &generated)?;
    // The empty statement set claims no discharged law, so `Assertions::verify` still has to
    // discharge every pending one.
    let cache = cache.map(|c| ProofCache::new(c, &digest, &BTreeMap::new(), policy));
    if let Some((summary, _)) = cache.as_ref().and_then(ProofCache::load) {
        return Ok(LiveAudit {
            digest,
            result: Ok(summary),
            stage: None,
        });
    }
    let result = run_audit();
    check_sources(dir, &generated)?;
    if let (Some(cache), Ok(summary)) = (&cache, &result)
        && policy.evidence_gap(summary).is_none()
        && audit::package_digest(dir).is_ok_and(|now| now == digest)
    {
        cache.store(summary, &BTreeMap::new());
    }
    Ok(LiveAudit {
        digest,
        result,
        stage: None,
    })
}

#[derive(Default)]
pub(super) struct Assertions {
    pub(super) live: Option<Result<LiveAudit, String>>,
    pub(super) paranoid: bool,
    proof_dir: Option<PathBuf>,
    rows: Vec<SpecProperty>,
    unchecked_laws: usize,
    unchecked_bounds: bool,
    unsupported_bounds: usize,
    machines: BTreeSet<String>,
    codecs: BTreeSet<String>,
    grammars: BTreeSet<String>,
    packages: Vec<(
        String,
        String,
        Result<GeneratedLibrary, String>,
    )>,
    statements: BTreeMap<String, String>,
}

impl Assertions {
    /// Assertions about the specification whose Lean proof package is `proof_dir`.
    pub(super) fn new(paranoid: bool, proof_dir: Option<PathBuf>) -> Self {
        Self {
            paranoid,
            proof_dir,
            ..Self::default()
        }
    }

    pub fn inspect(
        &mut self,
        id: &str,
        core: &CoreProgram,
        s: &AuditSettings,
        proofs: &ProofAuditSummary,
        sources: &[(String, String)],
    ) {
        if s.lean_proofs == LeanProofsRequirement::Verified
            || (s.laws == LawsRequirement::AllProved && proofs.laws_unknown > 0)
        {
            let generated = self.proof_dir.as_deref().map_or_else(
                || Err(NO_PROOF_PACKAGE.to_owned()),
                |dir| generated_library(core, dir),
            );
            self.packages
                .push((id.to_owned(), core.semantic_digest.clone(), generated));
            for law in &core.laws {
                if s.laws == LawsRequirement::AllProved
                    && proofs.laws.iter().any(|row| {
                        row.case_id == id && row.law_name == law.name && row.status == "unknown"
                    })
                {
                    self.statements.insert(
                        format!("{id}::{}", law.name),
                        obligations::statement(core, law),
                    );
                }
            }
        }
        let analysis = structure::Analysis::new(core);
        self.declarations(id, core, s, &analysis);
        self.machine_assertions(id, core, s, proofs, &analysis);
        self.grammars
            .extend(core.grammars.iter().map(|g| g.name.clone()));
        self.codecs
            .extend(core.mappings.iter().map(|g| g.name.clone()));
        self.codecs.extend(self.grammars.iter().cloned());
        let timer = crate::lang::Profile::start("proof.codec");
        codec::inspect(&mut self.rows, id, core, s, sources);
        drop(timer);

        let (smt_plan, _) = crate::lang::smt_ir::Plan::lower(core);
        if !proofs.checked_specs.contains(id) {
            self.unchecked_laws +=
                core.laws.len() + core.hooks.iter().map(|h| h.laws.len()).sum::<usize>();
            self.unchecked_bounds |= !smt_plan.bounds.is_empty();
        }
        self.unsupported_bounds += smt_plan.unsupported_bounds.len();
        if s.strict_bounds() {
            let mut failures: Vec<_> = proofs
                .bounds_warnings
                .iter()
                .filter(|b| b.case_id == id)
                .map(|b| {
                    format!(
                        "arithmetic bounds warning at {} {} witness {}",
                        b.location, b.op, b.counterexample
                    )
                })
                .collect();
            failures.extend(
                smt_plan
                    .unsupported_bounds
                    .iter()
                    .map(|location| format!("unsupported arithmetic bounds at {location}")),
            );
            if !smt_plan.bounds.is_empty() && !proofs.checked_specs.contains(id) {
                failures.push("Z3 bounds report unavailable".into());
            }
            self.rows.push(SpecProperty::new(
                "bounds",
                BoundsRequirement::Strict,
                id,
                failures,
            ));
        }
        if s.laws == LawsRequirement::AllProved
            && !smt_plan.laws.is_empty()
            && !proofs.checked_specs.contains(id)
        {
            self.rows.push(SpecProperty::new(
                "laws",
                s.laws,
                id,
                vec!["Z3 law report unavailable".into()],
            ));
        }
    }

    fn declarations(
        &mut self,
        id: &str,
        core: &CoreProgram,
        s: &AuditSettings,
        analysis: &structure::Analysis,
    ) {
        let partial = core
            .fns
            .iter()
            .filter(|f| f.is_partial)
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>();
        let unmeasured = analysis.unmeasured_recursive_fns(core);
        let summary = if partial.is_empty() && unmeasured.is_empty() {
            format!("0 partial fn(s) (all {} fns total)", core.fns.len())
        } else if partial.is_empty() {
            "0 partial fn(s)".into()
        } else {
            format!("{} partial fn(s): {}", partial.len(), partial.join(", "))
        };
        if s.totality == TotalityRequirement::TotalFns {
            let failures = partial
                .iter()
                .map(|name| format!("partial fn {name}"))
                .chain(unmeasured)
                .collect();
            let mut row = SpecProperty::new("totality", s.totality, id, failures);
            row.evidence.push(summary);
            self.rows.push(row);
        } else {
            let mut row = SpecProperty::measured("totality", s.totality, id, false, summary);
            if !unmeasured.is_empty() {
                row.evidence.push(unmeasured.join(", "));
            }
            self.rows.push(row);
        }

        let effects = core
            .hooks
            .iter()
            .map(|h| &h.name)
            .chain(core.machines.iter().flat_map(|m| &m.hooks))
            .collect::<BTreeSet<_>>();
        let summary = if effects.is_empty() {
            "0 external effect(s) declared".into()
        } else {
            format!(
                "external effect(s): {}",
                effects
                    .iter()
                    .map(|name| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        if let Some(allowed) = &s.allowed_effects {
            let failures = effects
                .into_iter()
                .filter(|h| !allowed.contains(h))
                .map(|h| format!("unexpected external effect {h}"))
                .collect();
            let mut row = SpecProperty::new("allowed_effects", allowed, id, failures);
            row.evidence.push(summary);
            self.rows.push(row);
        } else {
            self.rows.push(SpecProperty::measured(
                "allowed_effects",
                "any",
                id,
                false,
                summary,
            ));
        }
    }

    fn machine_assertions(
        &mut self,
        id: &str,
        core: &CoreProgram,
        s: &AuditSettings,
        proofs: &ProofAuditSummary,
        checks: &structure::Analysis,
    ) {
        let (global_count, failures) = checks.global_choices(core);
        if s.determinism != DeterminismRequirement::Any
            && (!failures.is_empty() || core.machines.is_empty())
        {
            self.rows.push(SpecProperty::new(
                "determinism",
                s.determinism,
                id,
                failures,
            ));
        }
        if core.machines.is_empty() {
            if s.determinism == DeterminismRequirement::Any {
                self.rows.push(SpecProperty::measured(
                    "determinism",
                    s.determinism,
                    id,
                    false,
                    format!("{global_count} unconstrained<T>(), 0 machines"),
                ));
            }
            self.rows.push(SpecProperty::measured(
                "progress",
                s.progress,
                id,
                s.progress != ProgressRequirement::Any,
                "not applicable (0 machines)".into(),
            ));
            self.rows.push(SpecProperty::measured(
                "step_complexity",
                s.step_complexity,
                id,
                s.step_complexity != StepComplexityRequirement::Any,
                "not applicable (0 machines)".into(),
            ));
        }
        for m in &core.machines {
            let (local_count, failures, costs) = checks.rule_issues(m);
            self.machines.insert(m.name.clone());
            let subject = format!("{id}::{}", m.name);
            let policy = *s
                .determinism_overrides
                .get(&m.name)
                .unwrap_or(&s.determinism);
            self.rows.push(machine_determinism(
                id,
                core,
                m,
                proofs,
                policy,
                global_count + local_count,
                failures,
            ));
            self.rows.push(machine_progress(core, m, s, &subject));
            let cost = *s
                .step_complexity_overrides
                .get(&m.name)
                .unwrap_or(&s.step_complexity);
            if cost == StepComplexityRequirement::O1 {
                self.rows
                    .push(SpecProperty::new("step_complexity", cost, &subject, costs));
            } else {
                let summary = if costs.is_empty() {
                    format!("all {} rule(s) O(1)", m.rules.len())
                } else {
                    costs.join(", ")
                };
                self.rows.push(SpecProperty::measured(
                    "step_complexity",
                    cost,
                    &subject,
                    false,
                    summary,
                ));
            }
            if let Some(secrets) = s.secret_tapes.get(&m.name) {
                self.isolation(core, m, secrets, &subject, s.noninterference);
            }
        }
    }

    fn isolation(
        &mut self,
        core: &CoreProgram,
        m: &CoreMachine,
        secrets: &[String],
        subject: &str,
        policy: NoninterferenceRequirement,
    ) {
        let mut failures: Vec<_> = secrets
            .iter()
            .filter(|n| !m.tapes.iter().any(|t| t.name == **n))
            .map(|n| format!("unknown secret tape {n}"))
            .collect();
        if secrets.is_empty() {
            failures.push("empty secret_tapes".into());
        }
        if failures.is_empty() {
            failures = prove::noninterference(core, m, secrets);
        }
        let secret_set: BTreeSet<String> = secrets.iter().cloned().collect();
        let ct_note = if failures.is_empty() {
            match kayo_lang_verify::lang::funnel_v2::check_machine_constant_time(
                core,
                &m.name,
                &secret_set,
            ) {
                Ok(rules) => Some(format!(
                    "CT shape + two-run verified across {rules} rule(s)"
                )),
                Err(f) => {
                    let wit = f
                        .witness
                        .as_deref()
                        .map_or_else(String::new, |w| format!(" [witness: {w}]"));
                    failures.push(format!("CT(Q6): {}{wit}", f.detail));
                    None
                }
            }
        } else {
            None
        };
        let mut row = SpecProperty::new("noninterference", policy, subject, failures);
        if policy == NoninterferenceRequirement::Any {
            if row.failures.is_empty() {
                row.evidence.push("no observable interference found".into());
            }
            row = row.advisory();
        }
        if let Some(note) = ct_note {
            row.evidence.push(note);
        }
        row.evidence
            .push(format!("secret tapes [{}]", secrets.join(", ")));
        self.rows.push(row);
    }

    fn validate_targets(&mut self, s: &AuditSettings) {
        let mut validate = |key: &str, name: &str, known: &BTreeSet<String>| {
            if !known.contains(name) {
                self.rows.push(SpecProperty::new(
                    key,
                    "override",
                    name,
                    vec![format!("unknown override target {name}")],
                ));
            }
        };
        for n in s.determinism_overrides.keys() {
            validate("determinism", n, &self.machines);
        }
        for n in s.progress_overrides.keys() {
            validate("progress", n, &self.machines);
        }
        for n in s.step_complexity_overrides.keys() {
            validate("step_complexity", n, &self.machines);
        }
        for n in s.codec_policy_overrides.keys() {
            validate("codec_policy", n, &self.codecs);
        }
        for n in s.grammar_class_overrides.keys() {
            validate("grammar_class", n, &self.grammars);
        }
        for name in s
            .secret_tapes
            .keys()
            .filter(|n| !self.machines.contains(*n))
        {
            self.rows.push(Self::secret_issue(
                s,
                name,
                format!("unknown machine {name}"),
            ));
        }
        if s.secret_tapes.is_empty() {
            self.rows.push(Self::secret_issue(
                s,
                "spec",
                "no secret_tapes configured".into(),
            ));
        }
    }

    fn secret_issue(s: &AuditSettings, name: &str, message: String) -> SpecProperty {
        let row = SpecProperty::new("noninterference", s.noninterference, name, vec![message]);
        if s.noninterference == NoninterferenceRequirement::Strict {
            row
        } else {
            row.advisory()
        }
    }

    fn unavailable_properties(&mut self, s: &AuditSettings) {
        for policy in [
            "totality",
            "allowed_effects",
            "determinism",
            "progress",
            "step_complexity",
            "codec_policy",
        ] {
            self.rows.push(SpecProperty::measured(
                policy,
                "unavailable",
                "spec",
                false,
                "no compiled specification".into(),
            ));
        }
        if s.strict_bounds() {
            self.rows.push(SpecProperty::measured(
                "bounds",
                s.bounds,
                "spec",
                false,
                "no compiled specification".into(),
            ));
        }
    }

    fn advisory_bounds(&mut self, s: &AuditSettings, proofs: &ProofAuditSummary) {
        if !s.strict_bounds() {
            let mut summary = if proofs.bounds_safe == 0 && proofs.bounds_warnings.is_empty() {
                "0 checked fixed-width ops in rules".into()
            } else {
                format!(
                    "{} safe, {} possible overflow warning(s)",
                    proofs.bounds_safe,
                    proofs.bounds_warnings.len()
                )
            };
            if self.unchecked_bounds {
                summary.push_str(" (Z3 report unavailable)");
            }
            if self.unsupported_bounds > 0 {
                use std::fmt::Write as _;
                let _ = write!(
                    summary,
                    ", {} unsupported location(s)",
                    self.unsupported_bounds
                );
            }
            self.rows.push(SpecProperty::measured(
                "bounds", s.bounds, "spec", false, summary,
            ));
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "finalizes structural, bounds, Lean package, and law waiver properties"
    )]
    pub fn finish(
        mut self,
        s: &AuditSettings,
        proofs: &mut ProofAuditSummary,
        ledger: &ReviewLedger,
        dir: Option<&Path>,
        cache: Option<&dyn ArtifactCache>,
    ) -> Vec<SpecProperty> {
        if self.rows.is_empty() {
            self.unavailable_properties(s);
        }
        self.validate_targets(s);
        self.advisory_bounds(s, proofs);
        let verified = s.lean_proofs == LeanProofsRequirement::Verified;
        let all = s.laws == LawsRequirement::AllProved;
        let mut roots = BTreeMap::new();
        let mut lean_row = SpecProperty::new("lean_proofs", s.lean_proofs, "spec", vec![]);
        let refused_root = refused_kore_lean_root(s, dir);
        let wants_audit = verified || (all && proofs.laws_unknown > 0 && dir.is_some());
        let not_run = refused_root.clone().or_else(|| {
            (wants_audit
                && self.live.is_none()
                && !self.packages.is_empty()
                && solver_proofs_disabled(proofs))
            .then(|| "Lean proof package audit not run: proofs disabled by --no-prove".to_owned())
        });
        if let Some(detail) = not_run {
            if let Some(pkg) = &mut proofs.lean_proof_package {
                pkg.audit_passed = refused_root.as_ref().map(|_| false);
                pkg.audit_detail = Some(detail.clone());
                pkg.verified_theorems = None;
                pkg.sandboxed = None;
                pkg.axioms.clear();
            }
            for theorem in &mut proofs.lean_theorems {
                theorem.zero_sorry = false;
                theorem.status = "unverified".into();
            }
            lean_row.holds = false;
            lean_row.failures.push(detail);
        } else if wants_audit {
            let result = self.verify(dir, &s.lean_kore_equiv_roots, cache);
            let library = self.packages.first().and_then(|(.., library)| library.as_ref().ok());
            for theorem in &mut proofs.lean_theorems {
                theorem.zero_sorry = result.as_ref().is_ok_and(|(summary, _)| {
                    library.is_some_and(|library| {
                        is_proved(summary, &library.qualified_name(&theorem.theorem_name))
                    })
                });
                theorem.status = if theorem.zero_sorry {
                    "proved"
                } else {
                    "unverified"
                }
                .into();
            }
            if let Some(pkg) = &mut proofs.lean_proof_package {
                pkg.audit_passed = Some(result.is_ok());
                pkg.audit_detail = result.as_ref().err().cloned();
                if let Ok((ref summary, _)) = result {
                    pkg.verified_theorems = Some(summary.theorems);
                    pkg.theorem_names.clone_from(&summary.theorem_names);
                    pkg.sandboxed = Some(summary.sandboxed);
                    pkg.axioms.clone_from(&summary.axioms);
                } else {
                    pkg.verified_theorems = None;
                    pkg.sandboxed = None;
                    pkg.axioms.clear();
                }
            }
            match result {
                Ok((summary, names)) => {
                    roots = names;
                    if let Some(pkg) = &proofs.lean_proof_package {
                        lean_row.evidence.push(format!(
                            "verified {} theorems in {} (lake check, sandboxed={})",
                            summary.theorems, pkg.path, summary.sandboxed
                        ));
                    }
                }
                Err(detail) => {
                    lean_row.holds = false;
                    lean_row.failures.push(detail);
                }
            }
        } else {
            lean_row
                .evidence
                .push(proofs.lean_proof_package.as_ref().map_or_else(
                    || "no lean/ proof package found".into(),
                    |pkg| format!("found {} (advisory, not gated)", pkg.path),
                ));
        }
        self.rows.push(if verified || refused_root.is_some() {
            lean_row
        } else {
            lean_row.advisory()
        });
        let mut law_row = laws(s, proofs, ledger, &roots, &self.statements);
        let summary = if proofs.laws_total == 0 && self.unchecked_laws == 0 {
            "0 laws declared".into()
        } else {
            format!(
                "{} proved, {} unknown, {} refuted, {} tool error",
                proofs.laws_proved,
                proofs.laws_unknown + self.unchecked_laws,
                proofs.laws_refuted,
                proofs.laws_tool_error
            )
        };
        law_row.evidence.insert(0, summary);
        self.rows
            .push(if all { law_row } else { law_row.advisory() });
        self.rows.sort_by_key(|row| !row.gated);
        self.rows
    }

    fn verify(
        &self,
        dir: Option<&Path>,
        kore_lean_roots: &[String],
        cache: Option<&dyn ArtifactCache>,
    ) -> Result<(audit::AuditSummary, BTreeMap<String, String>), String> {
        let dir = dir.ok_or(NO_PROOF_PACKAGE)?;
        let [(_, _digest, package)] = self.packages.as_slice() else {
            return Err("expected one sealed specification per Lean package".into());
        };
        let generated = package.as_ref().map_err(Clone::clone)?;
        check_sources(dir, generated)?;
        if self.live.is_none() {
            audit::initialize_manifest(dir).map_err(|e| e.to_string())?;
            check_sources(dir, generated)?;
        }
        let pkg_digest = audit::package_digest(dir).map_err(|e| e.to_string())?;

        let mut target_leaves = BTreeSet::new();
        for id in self.statements.keys() {
            if let Some((_, law)) = id.rsplit_once("::") {
                target_leaves.insert(format!("law_{law}"));
            }
        }
        let policy = ProofPolicy::requested(self.paranoid, kore_lean_roots);
        let cache = cache.map(|c| ProofCache::new(c, &pkg_digest, &self.statements, policy));
        if let Some(hit) = cache.as_ref().and_then(ProofCache::load) {
            return Ok(hit);
        }

        let fresh;
        let (summary, stage) = if let Some(live) = &self.live {
            let checked = live.as_ref().map_err(Clone::clone)?;
            if checked.digest != pkg_digest {
                return Err("Lean package changed during verification".into());
            }
            (checked.result.clone()?, checked.stage.as_ref())
        } else {
            let (summary, stage) = audit_package(dir, policy, cache.as_ref().map(|c| c.cache))?;
            fresh = stage;
            (summary, Some(&fresh))
        };
        if let Some(gap) = policy.evidence_gap(&summary) {
            return Err(gap);
        }

        let timer = crate::lang::Profile::start("proof.discover");
        let discovered =
            audit::discover_law_theorems(dir, &target_leaves, &policy.audit_policy())
                .map_err(|e| e.to_string())?;
        drop(timer);
        let mut obligations_to_check = Vec::new();
        let mut discharged = BTreeMap::new();
        for id in self.statements.keys() {
            let Some((_, law)) = id.rsplit_once("::") else {
                continue;
            };
            let target = format!("law_{law}");
            let Some(root) = discovered.get(&target) else {
                continue;
            };
            obligations_to_check.push((root.clone(), target));
            discharged.insert(id.clone(), root.clone());
        }
        if !obligations_to_check.is_empty() {
            let timer = crate::lang::Profile::start("proof.statements");
            let (laws, audit_policy) = (&obligations_to_check, policy.audit_policy());
            stage
                .map_or_else(
                    || audit::verify_law_statements(dir, laws, self.paranoid, &audit_policy),
                    |stage| audit::verify_stage_laws(stage, laws, self.paranoid, &audit_policy),
                )
                .map_err(|e| e.to_string())?;
            drop(timer);
        }
        check_sources(dir, generated)?;
        if pkg_digest != audit::package_digest(dir).map_err(|e| e.to_string())? {
            return Err("Lean package changed during verification".into());
        }
        if let Some(cache) = cache {
            cache.store(&summary, &discharged);
        }
        Ok((summary, discharged))
    }
}

fn machine_progress(
    core: &CoreProgram,
    m: &CoreMachine,
    s: &AuditSettings,
    subject: &str,
) -> SpecProperty {
    let progress = *s.progress_overrides.get(&m.name).unwrap_or(&s.progress);
    let mut failures = structure::unreachable(m);
    if progress == ProgressRequirement::Any {
        return SpecProperty::measured(
            "progress",
            progress,
            subject,
            false,
            format!(
                "{} states reachable, {} rules (static)",
                m.states.len() - failures.len(),
                m.rules.len()
            ),
        );
    }
    failures.extend(prove::progress(
        core,
        m,
        progress == ProgressRequirement::DeadlockFree,
    ));
    SpecProperty::new("progress", progress, subject, failures)
}

fn machine_determinism(
    id: &str,
    core: &CoreProgram,
    machine: &CoreMachine,
    proofs: &ProofAuditSummary,
    policy: DeterminismRequirement,
    choices: usize,
    mut failures: Vec<String>,
) -> SpecProperty {
    let subject = format!("{id}::{}", machine.name);
    let pairs = proofs
        .overlaps
        .iter()
        .filter(|p| p.case_id == id && p.machine == machine.name);
    let summary = if proofs.checked_specs.contains(id) {
        let disjoint = pairs.clone().filter(|p| p.status == "disjoint").count();
        format!("{disjoint}/{} rule pairs disjoint", pairs.clone().count())
    } else {
        let (smt_plan, _) = crate::lang::smt_ir::Plan::lower(core);
        let count = smt_plan
            .pairs
            .iter()
            .filter(|p| p.machine == machine.name)
            .count();
        format!("{count} rule pairs (Z3 not run)")
    };
    if policy == DeterminismRequirement::Strict {
        if !proofs.checked_specs.contains(id) {
            failures.push("Z3 overlap report unavailable".into());
        }
        for p in pairs.filter(|p| p.status != "disjoint") {
            failures.push(format!("{} rules {} {}", p.status, p.pair, p.detail));
        }
    }
    let mut row = SpecProperty::new("determinism", policy, &subject, failures);
    row.evidence
        .push(format!("{summary}, {choices} unconstrained<T>()"));
    if policy == DeterminismRequirement::Any {
        row.advisory()
    } else {
        row
    }
}

/// Evidence requirements a cached Lean package audit must meet.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct ProofPolicy<'a> {
    sandboxed: bool,
    paranoid: bool,
    kore_lean_roots: &'a [String],
}

impl<'a> ProofPolicy<'a> {
    fn requested(paranoid: bool, kore_lean_roots: &'a [String]) -> Self {
        Self {
            sandboxed: audit::sandbox_required(),
            paranoid,
            kore_lean_roots,
        }
    }

    fn audit_policy(self) -> audit::AuditPolicy {
        audit::AuditPolicy {
            allow_kore_lean: false,
            allow_kore_lean_roots: self.kore_lean_roots.to_vec(),
        }
    }

    /// Why `summary` does not carry the kernel evidence this policy demands, if it does not.
    ///
    /// A bare `paranoid`/`sandboxed` flag is never trusted on its own: the summary must name
    /// every pinned checker (all of [`audit::PARANOID_CHECKERS`] under `--paranoid`, otherwise
    /// `Lean default`) as having succeeded, carry Lake's `accepted` judgement, and report only
    /// permitted axioms.
    fn evidence_gap(self, summary: &audit::AuditSummary) -> Option<String> {
        if summary.judgement != "accepted" {
            return Some(format!(
                "Lean audit judgement `{}` is not `accepted`",
                summary.judgement
            ));
        }
        if self.sandboxed && !summary.sandboxed {
            return Some("Lean audit ran without the required sandbox".into());
        }
        if self.paranoid && !summary.paranoid {
            return Some(
                "Lean audit did not replay the external kernel checkers (--paranoid)".into(),
            );
        }
        let required: &[&str] = if self.paranoid {
            &audit::PARANOID_CHECKERS
        } else {
            &["Lean default"]
        };
        let missing: Vec<&str> = required
            .iter()
            .copied()
            .filter(|req| !summary.kernels.iter().any(|k| k == req))
            .collect();
        if !missing.is_empty() {
            return Some(format!(
                "Lean audit lacks successful kernel checker evidence for {missing:?} (saw {:?})",
                summary.kernels
            ));
        }
        let forbidden: Vec<&str> = summary
            .axioms
            .iter()
            .map(String::as_str)
            .filter(|a| !audit::PERMITTED_AXIOMS.contains(a))
            .collect();
        if !forbidden.is_empty() {
            return Some(format!("Lean audit reports non-permitted axioms {forbidden:?}"));
        }
        None
    }
}

struct ProofCache<'a> {
    cache: &'a dyn ArtifactCache,
    key: CacheKey,
    policy: ProofPolicy<'a>,
}

impl<'a> ProofCache<'a> {
    fn new(
        cache: &'a dyn ArtifactCache,
        digest: &kayo_cas_core::ContentDigest,
        statements: &BTreeMap<String, String>,
        policy: ProofPolicy<'a>,
    ) -> Self {
        let key = LeanPackageAuditKey {
            package_digest: *digest,
            sandboxed: policy.sandboxed,
            paranoid: policy.paranoid,
            kore_lean_roots: policy.kore_lean_roots,
            statements,
        }
        .to_cache_key(crate::lang::cache::detect_external_tools());
        Self { cache, key, policy }
    }

    fn load(&self) -> Option<(audit::AuditSummary, BTreeMap<String, String>)> {
        let (summary, discharged): (audit::AuditSummary, _) =
            load_outcome_record(self.cache, &self.key)?;
        if self.policy.evidence_gap(&summary).is_some() {
            return None;
        }
        Some((summary, discharged))
    }

    fn store(&self, summary: &audit::AuditSummary, discharged: &BTreeMap<String, String>) {
        store_outcome_record(self.cache, &self.key, &(summary, discharged));
    }
}

/// Whether the audit found a proof of the theorem with the qualified name `name`.
fn is_proved(summary: &audit::AuditSummary, name: &str) -> bool {
    [&summary.theorem_names, &summary.dependency_theorems]
        .into_iter()
        .any(|proved| proved.binary_search_by(|proved| proved.as_str().cmp(name)).is_ok())
}

/// Why the package in `dir` cannot grant `lean_kore_equiv_roots`, whatever proofs the audit runs.
fn refused_kore_lean_root(s: &AuditSettings, dir: Option<&Path>) -> Option<String> {
    let dir = dir.filter(|_| !s.lean_kore_equiv_roots.is_empty())?;
    ProofPolicy::requested(false, &s.lean_kore_equiv_roots)
        .audit_policy()
        .validate_for(dir)
        .err()
        .map(|e| format!("lean_kore_equiv_roots: {e}"))
}

/// Whether the solver pass was switched off (`--no-prove`): Z3 is installed, yet no inspected
/// specification produced a solver report or a law row.
fn solver_proofs_disabled(proofs: &ProofAuditSummary) -> bool {
    proofs.z3_available && proofs.checked_specs.is_empty() && proofs.laws.is_empty()
}

/// Minimum hex length of a `REVIEW.toml` `[law_waivers]` digest binding (`"spec::law@<hex>"`).
const MIN_WAIVER_DIGEST_HEX: usize = 8;

fn statement_digest(statements: &BTreeMap<String, String>, id: &str) -> Option<String> {
    statements
        .get(id)
        .map(|s| kayo_cas_core::digest_bytes(s.as_bytes()).to_string())
}

enum LawWaiver<'a> {
    Applies(&'a str),
    Stale { bound: &'a str, current: Option<String> },
    Absent,
}

/// Resolves `[law_waivers]` for `id`: an unbound `"spec::law"` key always applies, while a
/// `"spec::law@<hex>"` key applies only when `<hex>` prefixes the law statement digest.
fn law_waiver<'a>(
    ledger: &'a ReviewLedger,
    id: &str,
    statements: &BTreeMap<String, String>,
) -> LawWaiver<'a> {
    let current = statement_digest(statements, id);
    let mut stale = None;
    for (key, reason) in &ledger.law_waivers {
        if reason.trim().is_empty() {
            continue;
        }
        match key.split_once('@') {
            None if key == id => return LawWaiver::Applies(reason),
            Some((law, bound)) if law == id => {
                let bound_ok = bound.len() >= MIN_WAIVER_DIGEST_HEX
                    && bound.bytes().all(|b| b.is_ascii_hexdigit())
                    && current
                        .as_deref()
                        .is_some_and(|d| d.starts_with(&bound.to_ascii_lowercase()));
                if bound_ok {
                    return LawWaiver::Applies(reason);
                }
                if stale.is_none() {
                    stale = Some(bound);
                }
            }
            _ => {}
        }
    }
    stale.map_or(LawWaiver::Absent, |bound| LawWaiver::Stale { bound, current })
}

fn laws(
    s: &AuditSettings,
    proofs: &mut ProofAuditSummary,
    ledger: &ReviewLedger,
    roots: &BTreeMap<String, String>,
    statements: &BTreeMap<String, String>,
) -> SpecProperty {
    let mut row = SpecProperty::new("laws", s.laws, "spec", vec![]);
    for law in &mut proofs.laws {
        let id = format!("{}::{}", law.case_id, law.law_name);
        if law.status == "unknown" && s.laws == LawsRequirement::AllProved {
            if let Some(root) = roots.get(&id) {
                law.discharge = Some(format!("verified by {root}"));
                row.evidence.push(format!("{id} verified by {root}"));
                continue;
            }
            match law_waiver(ledger, &id, statements) {
                LawWaiver::Applies(reason) => {
                    law.discharge = Some(format!("waived ({reason})"));
                    row.waivers.push(format!("{id} waived ({reason})"));
                    continue;
                }
                LawWaiver::Stale { bound, current } => {
                    row.failures.push(format!(
                        "{id} waiver bound to statement digest {bound} is stale (current {})",
                        current.as_deref().unwrap_or("unavailable")
                    ));
                    continue;
                }
                LawWaiver::Absent => {}
            }
        } else if law.status == "proved" || law.status == "unknown" {
            continue;
        }
        let digest = statement_digest(statements, &id)
            .map(|d| format!(" (statement digest {d})"))
            .unwrap_or_default();
        row.failures
            .push(format!("{id} {} {}{digest}", law.status, law.detail));
    }
    for key in ledger.law_waivers.keys() {
        let id = key.split_once('@').map_or(key.as_str(), |(law, _)| law);
        let Some((spec, _)) = id.rsplit_once("::") else {
            row.evidence
                .push(format!("orphaned law waiver `{key}`: expected `specification::law`"));
            continue;
        };
        let matched = proofs
            .laws
            .iter()
            .any(|law| format!("{}::{}", law.case_id, law.law_name) == id);
        if proofs.checked_specs.contains(spec) && !matched {
            row.evidence
                .push(format!("orphaned law waiver `{key}` matches no law of `{spec}`"));
        }
    }
    row.holds = row.failures.is_empty();
    row
}

pub(super) fn reconcile(
    rows: &[SpecProperty],
    axes: &mut Vec<AxisScore>,
    gaps: &mut Vec<GapItem>,
    failures: &mut Vec<String>,
) {
    let mut failed = 0;
    let mut passed = 0;
    let mut waived = 0;
    for row in rows.iter().filter(|row| row.gated) {
        if row.holds {
            if row.waivers.is_empty() {
                passed += 1;
            } else {
                waived += 1;
            }
        } else {
            failed += 1;
        }
        for detail in &row.failures {
            let summary = format!(
                "{}={} on {} — {detail}",
                row.policy, row.requirement, row.subject
            );
            failures.push(summary.clone());
            gaps.push(GapItem {
                severity: GapSeverity::Soundness,
                axis: row.policy.clone(),
                id: row.subject.clone(),
                file: None,
                summary,
                action: format!("Resolve the {} assertion", row.policy),
            });
        }
    }
    if passed + waived + failed == 0 {
        return;
    }
    axes.push(AxisScore::build(
        "proofs",
        "spec-properties",
        "Spec Property Assertions",
        true,
        passed,
        failed,
        waived,
        0,
        "proofs",
    ));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsandboxed_evidence_cannot_satisfy_a_sandboxed_request() {
        let cache = crate::lang::cache::MemoryCache::new();
        let digest = kayo_cas_core::ContentDigest::from_bytes([1; 32]);
        let statements = BTreeMap::new();
        let opt_out = ProofCache::new(&cache, &digest, &statements, ProofPolicy::default());
        let required = ProofCache::new(
            &cache,
            &digest,
            &statements,
            ProofPolicy {
                sandboxed: true,
                ..ProofPolicy::default()
            },
        );
        let mut summary = audit::AuditSummary {
            judgement: "accepted".into(),
            sandboxed: false,
            paranoid: false,
            axioms: vec![],
            kernels: vec!["Lean default".into()],
            modules: 1,
            theorems: 1,
            theorem_names: vec!["Proof".into()],
            dependency_theorems: vec![],
            summary_line: String::new(),
        };
        store_outcome_record(&cache, &opt_out.key, &false);
        assert!(opt_out.load().is_none());
        opt_out.store(&summary, &BTreeMap::new());
        assert!(opt_out.load().is_some());
        assert_ne!(opt_out.key.digest(), required.key.digest());
        assert!(required.load().is_none());

        // Even a misplaced record under the correct key must supply sandbox evidence.
        required.store(&summary, &BTreeMap::new());
        assert!(required.load().is_none());
        summary.sandboxed = true;
        required.store(&summary, &BTreeMap::new());
        assert!(required.load().is_some());
    }

    #[test]
    fn default_kernel_evidence_cannot_satisfy_a_paranoid_request() {
        let cache = crate::lang::cache::MemoryCache::new();
        let digest = kayo_cas_core::ContentDigest::from_bytes([2; 32]);
        let statements = BTreeMap::new();
        let default_kernels = ProofCache::new(&cache, &digest, &statements, ProofPolicy::default());
        let paranoid = ProofCache::new(
            &cache,
            &digest,
            &statements,
            ProofPolicy {
                paranoid: true,
                ..ProofPolicy::default()
            },
        );
        assert_ne!(default_kernels.key.digest(), paranoid.key.digest());
        let mut summary = audit::AuditSummary {
            judgement: "accepted".into(),
            sandboxed: false,
            paranoid: false,
            axioms: vec![],
            kernels: vec!["Lean default".into()],
            modules: 1,
            theorems: 1,
            theorem_names: vec!["Proof".into()],
            dependency_theorems: vec![],
            summary_line: String::new(),
        };
        default_kernels.store(&summary, &BTreeMap::new());
        assert!(default_kernels.load().is_some());
        assert!(paranoid.load().is_none());
        paranoid.store(&summary, &BTreeMap::new());
        assert!(paranoid.load().is_none());
        // A bare `paranoid` flag without the pinned checkers' evidence must fail closed.
        summary.paranoid = true;
        paranoid.store(&summary, &BTreeMap::new());
        assert!(paranoid.load().is_none());
        for omitted in audit::PARANOID_CHECKERS {
            summary.kernels = audit::PARANOID_CHECKERS
                .iter()
                .filter(|k| **k != omitted)
                .map(|k| (*k).to_owned())
                .collect();
            paranoid.store(&summary, &BTreeMap::new());
            assert!(paranoid.load().is_none(), "accepted without `{omitted}`");
        }
        summary.kernels = audit::PARANOID_CHECKERS
            .iter()
            .map(|k| (*k).to_owned())
            .collect();
        paranoid.store(&summary, &BTreeMap::new());
        assert!(paranoid.load().is_some());

        // Rejected judgements and non-permitted axioms never satisfy any request.
        summary.judgement = "rejected".into();
        paranoid.store(&summary, &BTreeMap::new());
        assert!(paranoid.load().is_none());
        summary.judgement = "accepted".into();
        summary.axioms = vec!["sorryAx".into()];
        paranoid.store(&summary, &BTreeMap::new());
        assert!(paranoid.load().is_none());
    }

    #[test]
    fn manifest_refuses_an_isolated_kore_lean_root() {
        let parse = |roots: &str| {
            toml::from_str::<AuditSettings>(&format!("lean_kore_equiv_roots = [{roots}]"))
        };
        assert_eq!(parse("'Equiv'").expect("settings").lean_kore_equiv_roots, ["Equiv"]);
        for root in [
            "Spec", "Proofs", "KayoSpec", "Spec.Ast", "KoreLean", "KayoPrelude", "Init", "Std",
            "Lean", "",
        ] {
            let error = parse(&format!("'Equiv', '{root}'")).expect_err(root).to_string();
            assert!(error.contains("lean_kore_equiv_roots"), "{error}");
        }
    }

    #[test]
    fn a_relocated_generated_root_is_refused_in_every_proof_mode() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir(dir.path().join("IrSpec")).expect("generated root");
        std::fs::write(dir.path().join("IrSpec/.kayo-generated"), "").expect("marker");
        let no_prove = ProofAuditSummary {
            z3_available: true,
            ..ProofAuditSummary::default()
        };
        assert!(solver_proofs_disabled(&no_prove));
        let lean_row = |lean_proofs, roots: &[&str]| {
            let settings = AuditSettings {
                lean_proofs,
                lean_kore_equiv_roots: roots.iter().map(|root| (*root).to_owned()).collect(),
                ..AuditSettings::default()
            };
            let mut assertions = Assertions::default();
            assertions
                .packages
                .push(("spec".into(), String::new(), Err("not generated".into())));
            assertions
                .finish(
                    &settings,
                    &mut no_prove.clone(),
                    &ReviewLedger::default(),
                    Some(dir.path()),
                    None,
                )
                .into_iter()
                .find(|row| row.policy == "lean_proofs")
                .expect("lean row")
        };
        for mode in [LeanProofsRequirement::Advisory, LeanProofsRequirement::Verified] {
            for root in ["IrSpec", "IrSpec.Ast"] {
                let row = lean_row(mode, &[root]);
                assert!(row.gated && !row.holds, "{row:?}");
                assert!(row.failures[0].contains("holds generated modules"), "{row:?}");
            }
        }
        let row = lean_row(LeanProofsRequirement::Advisory, &["Equiv"]);
        assert!(!row.gated && row.holds, "{row:?}");
        let row = lean_row(LeanProofsRequirement::Verified, &["Equiv"]);
        assert!(row.failures[0].contains("--no-prove"), "{row:?}");
    }

    #[test]
    fn evidence_for_a_kore_lean_root_cannot_satisfy_an_isolated_request() {
        let cache = crate::lang::cache::MemoryCache::new();
        let digest = kayo_cas_core::ContentDigest::from_bytes([3; 32]);
        let statements = BTreeMap::new();
        let roots = ["Equiv".to_owned()];
        let exempt = ProofPolicy::requested(false, &roots);
        let isolated = ProofPolicy::requested(false, &[]);
        ProofCache::new(&cache, &digest, &statements, exempt)
            .store(&accepted(exempt), &BTreeMap::new());
        let load = |policy| ProofCache::new(&cache, &digest, &statements, policy).load();
        assert!(load(exempt).is_some());
        assert!(load(isolated).is_none());
    }

    #[test]
    fn a_theorem_is_proved_only_in_the_library_that_owns_it() {
        let workspace = tempfile::tempdir().expect("tempdir");
        let write = |path: &str, text: &str| {
            let path = workspace.path().join(path);
            std::fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            std::fs::write(path, text).expect("write");
        };
        let manifest = |name: &str| {
            format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n")
        };
        let recursive = "partial fn down(n: Int) -> Int { if n <= 0 { 0 } else { down(n - 2) } }\n";
        write("lib/kayo.toml", &manifest("lib-pkg"));
        write("lib/main.kayo", &format!("import util::{{lower}};\n{recursive}pub partial fn both(n: Int) -> Int {{ down(n) + lower(n) }}\n"));
        write("lib/util.kayo", &format!("{recursive}pub partial fn lower(n: Int) -> Int {{ down(n) }}\n"));
        write("lib/lean/lakefile.toml", "name = \"lib-proofs\"\n");
        write(
            "app/kayo.toml",
            &format!("{}[dependencies]\nlib-pkg = {{ path = \"../lib\" }}\n", manifest("app")),
        );
        write("app/main.kayo", &format!("import lib_pkg::main::{{both}};\n{recursive}pub partial fn all(n: Int) -> Int {{ both(n) + down(n) }}\n"));
        write(
            "app/lean/lakefile.toml",
            "name = \"app-proofs\"\n[[require]]\nname = \"lib-proofs\"\npath = \"../../lib/lean\"\n",
        );
        let core = |package: &str| {
            crate::lang::elaborate_project_or_path(&workspace.path().join(package)).expect("core")
        };
        let lean = |package: &str| workspace.path().join(package).join("lean");
        let root = SpecRoot::new("LibSpec").expect("root");
        LeanBackend::write_library(&core("lib"), root, &lean("lib")).expect("library");

        let library = generated_library(&core("app"), &lean("app")).expect("generated");
        let owned = [
            ("kayo_down_fuel_mono", "KayoSpec.kayo_down_fuel_mono"),
            ("kayo_down_p7lib_pkg4main_fuel_mono", "KayoSpec.LibSpec.kayo_down_fuel_mono"),
            ("kayo_down_p7lib_pkg4util_fuel_mono", "KayoSpec.LibSpec.kayo_down_m4util_fuel_mono"),
        ];
        let mut summary = accepted(ProofPolicy::requested(false, &[]));
        for (theorem, name) in owned {
            assert_eq!(library.qualified_name(theorem), name);
            assert!(!is_proved(&summary, name));
        }
        // A handwritten theorem of a dependency has the leaf name, but not the owner.
        summary.dependency_theorems = [
            "KayoSpec.LibSpec.Zz.kayo_down_fuel_mono",
            "KayoSpec.Zz.kayo_down_fuel_mono",
            "LibProofs.kayo_down_fuel_mono",
        ]
        .map(str::to_owned)
        .to_vec();
        for (theorem, _) in owned {
            assert!(!is_proved(&summary, &library.qualified_name(theorem)), "{theorem}");
        }
        summary.dependency_theorems = vec!["KayoSpec.LibSpec.kayo_down_fuel_mono".to_owned()];
        let proved = owned.map(|(theorem, _)| is_proved(&summary, &library.qualified_name(theorem)));
        assert_eq!(proved, [false, true, false]);
    }

    fn accepted(policy: ProofPolicy<'_>) -> audit::AuditSummary {
        audit::AuditSummary {
            judgement: "accepted".into(),
            sandboxed: policy.sandboxed,
            paranoid: policy.paranoid,
            axioms: vec![],
            kernels: vec!["Lean default".into()],
            modules: 1,
            theorems: 1,
            theorem_names: vec!["Proof".into()],
            dependency_theorems: vec![],
            summary_line: String::new(),
        }
    }

    fn lean_package(core: &CoreProgram) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        let prelude =
            kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
                .expect("prelude");
        LeanBackend::write_modular_project(core, dir.path(), &prelude).expect("emit package");
        std::fs::write(dir.path().join("lake-manifest.json"), "{}").expect("manifest");
        dir
    }

    #[test]
    fn live_audit_probes_then_stores_the_empty_statement_record() {
        let core = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("core");
        let package = lean_package(&core);
        let dir = package.path();
        let cache = crate::lang::cache::MemoryCache::new();
        let policy = ProofPolicy::requested(false, &[]);
        let runs = std::cell::Cell::new(0);
        let live = |cache: Option<&dyn ArtifactCache>, result: Result<audit::AuditSummary, String>| {
            live_audit_with(dir, &core, policy, cache, || {
                runs.set(runs.get() + 1);
                result
            })
            .expect("sources match")
        };

        assert!(live(Some(&cache), Err("lake failed".into())).result.is_err());
        let mut rejected = accepted(policy);
        rejected.judgement = "rejected".into();
        assert!(live(Some(&cache), Ok(rejected)).result.is_ok());
        assert_eq!(cache.blob_count(), 0, "only accepted evidence is stored");

        assert!(live(Some(&cache), Ok(accepted(policy))).result.is_ok());
        assert_eq!(runs.get(), 3);
        let warm = live(Some(&cache), Err("the audit must not run".into()));
        assert_eq!(warm.result.expect("cached summary").theorems, 1);
        assert_eq!(runs.get(), 3);

        let digest = audit::package_digest(dir).expect("digest");
        let empty = ProofCache::new(&cache, &digest, &BTreeMap::new(), policy);
        assert!(empty.load().expect("stored record").1.is_empty());
        let statements = BTreeMap::from([("spec::pending".to_owned(), "True".to_owned())]);
        assert!(
            ProofCache::new(&cache, &digest, &statements, policy).load().is_none(),
            "a pending law must still be discharged"
        );

        live(None, Ok(accepted(policy)));
        assert_eq!(runs.get(), 4, "no cache always audits");
        std::fs::write(dir.join("Extra.lean"), "theorem extra : True := trivial\n").expect("edit");
        live(Some(&cache), Ok(accepted(policy)));
        assert_eq!(runs.get(), 5, "a changed package misses");
    }

    #[test]
    fn live_audit_never_stores_a_package_that_changed_during_the_audit() {
        let core = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("core");
        let package = lean_package(&core);
        let dir = package.path();
        let cache = crate::lang::cache::MemoryCache::new();
        let policy = ProofPolicy::requested(false, &[]);
        let live = live_audit_with(dir, &core, policy, Some(&cache), || {
            std::fs::write(dir.join("Extra.lean"), "theorem extra : True := trivial\n")
                .expect("concurrent edit");
            Ok(accepted(policy))
        })
        .expect("generated sources are unchanged");
        assert_ne!(live.digest, audit::package_digest(dir).expect("digest"));
        assert_eq!(cache.blob_count(), 0);
    }

    #[test]
    fn law_waivers_honor_digest_binding_and_report_orphans() {
        let settings = AuditSettings {
            laws: LawsRequirement::AllProved,
            ..AuditSettings::default()
        };
        let statements = BTreeMap::from([("spec::assoc".to_owned(), "forall x, x = x".to_owned())]);
        let digest = statement_digest(&statements, "spec::assoc").expect("digest");
        let unknown = || ProofAuditSummary {
            z3_available: true,
            checked_specs: BTreeSet::from(["spec".to_owned()]),
            laws: vec![crate::lang::prove::ProofLawRow {
                case_id: "spec".into(),
                law_name: "assoc".into(),
                discharge: None,
                status: "unknown".into(),
                detail: String::new(),
            }],
            ..ProofAuditSummary::default()
        };
        let run = |waivers: &[(&str, &str)]| {
            let ledger = ReviewLedger {
                law_waivers: waivers
                    .iter()
                    .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                    .collect(),
                ..ReviewLedger::default()
            };
            laws(&settings, &mut unknown(), &ledger, &BTreeMap::new(), &statements)
        };

        let unbound = run(&[("spec::assoc", "reviewed")]);
        assert!(unbound.holds && unbound.waivers.len() == 1, "{unbound:?}");

        let bound_key = format!("spec::assoc@{}", &digest[..16]);
        let bound = run(&[(bound_key.as_str(), "reviewed")]);
        assert!(bound.holds && bound.waivers.len() == 1, "{bound:?}");

        let stale = run(&[("spec::assoc@0123456789abcdef", "reviewed")]);
        assert!(!stale.holds && stale.waivers.is_empty(), "{stale:?}");
        assert!(stale.failures[0].contains("stale"), "{stale:?}");

        let orphan = run(&[("spec::assoc", "reviewed"), ("spec::gone", "reviewed")]);
        assert!(orphan.holds, "{orphan:?}");
        assert!(
            orphan
                .evidence
                .iter()
                .any(|e| e.contains("orphaned law waiver `spec::gone`")),
            "{orphan:?}"
        );
    }
}

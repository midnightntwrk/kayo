//! Structural and solver-backed assertions over sealed specifications.
mod codec;
mod structure;
use super::{
    AuditSettings, AxisScore, CaseAuditEntry, GapItem, GapSeverity, ProofAuditSummary,
    review::ReviewLedger,
};
use crate::lang::{
    backend::lean::audit,
    cache::{ArtifactCache, MemoryCache},
    core_ir::{CoreMachine, CoreProgram},
    prove,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::LazyLock,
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

/// Evidence for a single effective property requirement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecProperty {
    /// Manifest key.
    pub policy: String,
    /// Effective value after overrides.
    pub requirement: String,
    /// Specification or declaration under test.
    pub subject: String,
    /// True when all obligations were met or explicitly waived.
    pub holds: bool,
    /// Counterexamples and inconclusive checks.
    pub failures: Vec<String>,
    /// Successful checks and discharges.
    pub evidence: Vec<String>,
    /// Explicitly waived obligations.
    pub waivers: Vec<String>,
}

impl SpecProperty {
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
        self.strict_bounds()
            || self.laws == LawsRequirement::AllProved
            || self.determinism == DeterminismRequirement::Strict
            || self
                .determinism_overrides
                .values()
                .any(|v| *v == DeterminismRequirement::Strict)
    }
}

#[derive(Default)]
pub(super) struct Assertions {
    rows: Vec<SpecProperty>,
    machines: BTreeSet<String>,
}

impl Assertions {
    pub fn inspect(
        &mut self,
        id: &str,
        core: &CoreProgram,
        s: &AuditSettings,
        proofs: &ProofAuditSummary,
        cases: &[CaseAuditEntry],
    ) {
        if s.totality == TotalityRequirement::TotalFns {
            let failures = core
                .fns
                .iter()
                .filter(|f| f.is_partial)
                .map(|f| format!("partial fn {}", f.name))
                .collect();
            self.rows
                .push(SpecProperty::new("totality", s.totality, id, failures));
        }
        if let Some(allowed) = &s.allowed_effects {
            let failures = core
                .hooks
                .iter()
                .filter(|h| !allowed.contains(&h.name))
                .map(|h| format!("unexpected external effect {}", h.name))
                .collect();
            self.rows
                .push(SpecProperty::new("allowed_effects", allowed, id, failures));
        }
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
            if !core.smt.bounds.is_empty() && !proofs.checked_specs.contains(id) {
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
            && !core.laws.is_empty()
            && !proofs.checked_specs.contains(id)
        {
            self.rows.push(SpecProperty::new(
                "laws",
                s.laws,
                id,
                vec!["Z3 law report unavailable".into()],
            ));
        }
        codec::inspect(&mut self.rows, id, core, s, cases);
        self.machine_assertions(id, core, s, proofs);
    }

    fn machine_assertions(
        &mut self,
        id: &str,
        core: &CoreProgram,
        s: &AuditSettings,
        proofs: &ProofAuditSummary,
    ) {
        let checks = structure::Analysis::new(core, s);
        if s.determinism != DeterminismRequirement::Any {
            let failures = checks.global_choices(core);
            if !failures.is_empty() || core.machines.is_empty() {
                self.rows.push(SpecProperty::new(
                    "determinism",
                    s.determinism,
                    id,
                    failures,
                ));
            }
        }
        for m in &core.machines {
            self.machines.insert(m.name.clone());
            let subject = format!("{id}::{}", m.name);
            let d = *s
                .determinism_overrides
                .get(&m.name)
                .unwrap_or(&s.determinism);
            if d != DeterminismRequirement::Any {
                let mut failures = checks.rule_issues(m, true);
                if d == DeterminismRequirement::Strict {
                    if !proofs.checked_specs.contains(id) {
                        failures.push("Z3 overlap report unavailable".into());
                    }
                    for p in &proofs.overlaps {
                        if p.case_id == id && p.machine == m.name && p.status != "disjoint" {
                            failures.push(format!("{} rules {} {}", p.status, p.pair, p.detail));
                        }
                    }
                }
                self.rows
                    .push(SpecProperty::new("determinism", d, &subject, failures));
            }
            let progress = *s.progress_overrides.get(&m.name).unwrap_or(&s.progress);
            if progress != ProgressRequirement::Any {
                let mut failures = structure::unreachable(m);
                failures.extend(prove::progress(
                    core,
                    m,
                    progress == ProgressRequirement::DeadlockFree,
                ));
                self.rows
                    .push(SpecProperty::new("progress", progress, &subject, failures));
            }
            let cost = *s
                .step_complexity_overrides
                .get(&m.name)
                .unwrap_or(&s.step_complexity);
            if cost == StepComplexityRequirement::O1 {
                self.rows.push(SpecProperty::new(
                    "step_complexity",
                    cost,
                    &subject,
                    checks.rule_issues(m, false),
                ));
            }
            if s.noninterference == NoninterferenceRequirement::Strict
                && let Some(secrets) = s.secret_tapes.get(&m.name)
            {
                self.isolation(core, m, secrets, &subject);
            }
        }
    }

    fn isolation(
        &mut self,
        core: &CoreProgram,
        m: &CoreMachine,
        secrets: &[String],
        subject: &str,
    ) {
        let mut failures: Vec<_> = secrets
            .iter()
            .filter(|n| !m.tapes.iter().any(|t| t.name == **n))
            .map(|n| format!("unknown secret tape {n}"))
            .collect();
        if failures.is_empty() {
            failures = prove::noninterference(core, m, secrets);
        }
        let mut row = SpecProperty::new("noninterference", "strict", subject, failures);
        row.evidence
            .push(format!("secret tapes [{}]", secrets.join(", ")));
        self.rows.push(row);
    }

    pub fn finish(
        mut self,
        s: &AuditSettings,
        proofs: &mut ProofAuditSummary,
        ledger: &ReviewLedger,
        dir: Option<&Path>,
        cache: Option<&dyn ArtifactCache>,
    ) -> Vec<SpecProperty> {
        if s.noninterference == NoninterferenceRequirement::Strict {
            for name in s
                .secret_tapes
                .keys()
                .filter(|n| !self.machines.contains(*n))
            {
                self.rows.push(SpecProperty::new(
                    "noninterference",
                    "strict",
                    name,
                    vec![format!("unknown machine {name}")],
                ));
            }
            if s.secret_tapes.is_empty() {
                self.rows.push(SpecProperty::new(
                    "noninterference",
                    "strict",
                    "spec",
                    vec!["no secret_tapes configured".into()],
                ));
            }
        }
        let verified = s.lean_proofs == LeanProofsRequirement::Verified;
        let all = s.laws == LawsRequirement::AllProved;
        let mut roots = BTreeSet::new();
        if verified || (all && proofs.laws_unknown > 0 && dir.is_some()) {
            let result = verify(dir, cache);
            if let Some(pkg) = &mut proofs.lean_proof_package {
                pkg.audit_passed = Some(result.is_ok());
                pkg.freeze_check_passed = Some(result.is_ok());
                pkg.frozen_theorems = result.as_ref().ok().map(BTreeSet::len);
            }
            let mut row = SpecProperty::new(
                "lean_proofs",
                "verified",
                "spec",
                result.as_ref().err().cloned().into_iter().collect(),
            );
            if let Ok(names) = result {
                roots = names;
                row.evidence
                    .push(format!("{} verified frozen theorem(s)", roots.len()));
            }
            if verified {
                self.rows.push(row);
            }
        }
        if all || proofs.laws_total > 0 {
            self.rows.push(laws(s, proofs, ledger, &roots));
        }
        self.rows
    }
}

fn verify(
    dir: Option<&Path>,
    cache: Option<&dyn ArtifactCache>,
) -> Result<BTreeSet<String>, String> {
    static LOCAL: LazyLock<MemoryCache> = LazyLock::new(MemoryCache::new);
    let dir = dir.ok_or("missing Lean proof package (lean/)")?;
    let freeze = dir.join("freeze.txt");
    let text = std::fs::read_to_string(&freeze).map_err(|e| format!("{} {e}", freeze.display()))?;
    audit::run(
        dir,
        audit::Mode::Check(&freeze),
        Some(cache.unwrap_or(&*LOCAL)),
    )
    .map_err(|e| e.to_string())?;
    if std::fs::read_to_string(&freeze).as_ref().ok() != Some(&text) {
        return Err("freeze changed during audit".into());
    }
    Ok(text
        .lines()
        .skip(3)
        .filter_map(|l| l.split_once(' ').map(|(name, _)| name.to_owned()))
        .collect())
}

fn laws(
    s: &AuditSettings,
    proofs: &mut ProofAuditSummary,
    ledger: &ReviewLedger,
    roots: &BTreeSet<String>,
) -> SpecProperty {
    let mut row = SpecProperty::new("laws", s.laws, "spec", vec![]);
    for law in &mut proofs.laws {
        let id = format!("{}::{}", law.case_id, law.law_name);
        if law.status == "unknown" && s.laws == LawsRequirement::AllProved {
            let name = format!("law_{}", law.law_name);
            if let Some(root) = roots.iter().find(|r| r.rsplit('.').next() == Some(&name)) {
                law.discharge = Some(format!("verified by {root}"));
                row.evidence.push(format!("{id} verified by {root}"));
                continue;
            }
            if let Some(reason) = ledger.law_waivers.get(&id).filter(|r| !r.trim().is_empty()) {
                law.discharge = Some(format!("waived ({reason})"));
                row.waivers.push(format!("{id} waived ({reason})"));
                continue;
            }
        } else if law.status == "proved" || law.status == "unknown" {
            continue;
        }
        row.failures
            .push(format!("{id} {} {}", law.status, law.detail));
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
    if rows.is_empty() {
        return;
    }
    let mut passed = 0;
    let mut waived = 0;
    for row in rows {
        if row.holds {
            if row.waivers.is_empty() {
                passed += 1;
            } else {
                waived += 1;
            }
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
    axes.push(AxisScore::build(
        "proofs",
        "spec-properties",
        "Spec Property Assertions",
        true,
        passed,
        rows.len() - passed - waived,
        waived,
        0,
        "proofs",
    ));
}

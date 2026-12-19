//! Structural and solver-backed assertions over sealed specifications.
mod codec;
mod structure;
use super::{
    AuditSettings, AxisScore, GapItem, GapSeverity, ProofAuditSummary, review::ReviewLedger,
};
use crate::lang::{
    backend::lean::{LeanBackend, audit, obligations},
    cache::ArtifactCache,
    core_ir::{CoreMachine, CoreProgram},
    prove,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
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
        self.lean_proofs == LeanProofsRequirement::Verified
            || self.strict_bounds()
            || self.grammar_class != super::GrammarClassRequirement::Any
            || !self.grammar_class_overrides.is_empty()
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
    codecs: BTreeSet<String>,
    grammars: BTreeSet<String>,
    packages: Vec<(
        String,
        String,
        Result<crate::lang::backend::BackendOutput, String>,
    )>,
    statements: BTreeMap<String, String>,
}

impl Assertions {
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
            let generated = kayo_process::find_repo_resource(
                Some("KAYO_PRELUDE_DIR"),
                "lean/kayo-prelude",
            )
            .ok_or_else(|| {
                "cannot locate lean/kayo-prelude (set KAYO_PRELUDE_DIR or KAYO_REPO_ROOT)"
                    .to_owned()
            })
            .and_then(|prelude| LeanBackend::emit_modular(core, &prelude).map_err(|e| e.to_string()));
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
        let analysis = structure::Analysis::new(core, s);
        if s.totality == TotalityRequirement::TotalFns {
            let mut failures: Vec<String> = core
                .fns
                .iter()
                .filter(|f| f.is_partial)
                .map(|f| format!("partial fn {}", f.name))
                .collect();
            failures.extend(analysis.unmeasured_recursive_fns(core));
            self.rows
                .push(SpecProperty::new("totality", s.totality, id, failures));
        }
        if let Some(allowed) = &s.allowed_effects {
            let failures = core
                .hooks
                .iter()
                .map(|h| &h.name)
                .chain(core.machines.iter().flat_map(|m| &m.hooks))
                .filter(|h| !allowed.contains(h))
                .map(|h| format!("unexpected external effect {h}"))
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
            failures.extend(
                core.smt
                    .unsupported_bounds
                    .iter()
                    .map(|location| format!("unsupported arithmetic bounds at {location}")),
            );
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
            && !core.smt.laws.is_empty()
            && !proofs.checked_specs.contains(id)
        {
            self.rows.push(SpecProperty::new(
                "laws",
                s.laws,
                id,
                vec!["Z3 law report unavailable".into()],
            ));
        }
        self.grammars
            .extend(core.grammars.iter().map(|g| g.name.clone()));
        self.codecs
            .extend(core.mappings.iter().map(|g| g.name.clone()));
        self.codecs.extend(self.grammars.iter().cloned());
        codec::inspect(&mut self.rows, id, core, s, sources);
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
        if secrets.is_empty() {
            failures.push("empty secret_tapes".into());
        }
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
        let mut roots = BTreeMap::new();
        if verified || (all && proofs.laws_unknown > 0 && dir.is_some()) {
            let result = self.verify(dir, cache);
            for theorem in &mut proofs.lean_theorems {
                theorem.zero_sorry = result.is_ok();
                theorem.status = if result.is_ok() { "proved" } else { "unverified" }.into();
            }
            if let Some(pkg) = &mut proofs.lean_proof_package {
                pkg.audit_passed = Some(result.is_ok());
                if let Ok((ref summary, _)) = result {
                    pkg.verified_theorems = Some(summary.theorems);
                    pkg.sandboxed = Some(summary.sandboxed);
                    pkg.axioms.clone_from(&summary.axioms);
                } else {
                    pkg.verified_theorems = None;
                    pkg.sandboxed = None;
                    pkg.axioms.clear();
                }
            }
            let mut row = SpecProperty::new(
                "lean_proofs",
                "verified",
                "spec",
                result.as_ref().err().cloned().into_iter().collect(),
            );
            if let Ok((summary, names)) = result {
                roots = names;
                row.evidence.push(format!(
                    "{} verified theorem(s) (lake check, sandboxed={})",
                    summary.theorems, summary.sandboxed
                ));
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
    fn verify(
        &self,
        dir: Option<&Path>,
        cache: Option<&dyn ArtifactCache>,
    ) -> Result<(audit::AuditSummary, BTreeMap<String, String>), String> {
        const DOMAIN: &str = "hillclimb-lean-package-audit";
        const SCHEMA: u16 = 1;
        let dir = dir.ok_or("missing Lean proof package (lean/)")?;
        let [(_, _digest, package)] = self.packages.as_slice() else {
            return Err("expected one sealed specification per Lean package".into());
        };
        let generated = package.as_ref().map_err(Clone::clone)?;
        let check_sources = || {
            for file in &generated.files {
                if Path::new(&file.path)
                    .extension()
                    .is_some_and(|ext| ext == "lean")
                    && file.path != "lakefile.lean"
                    && std::fs::read_to_string(dir.join(&file.path)).as_ref().ok()
                        != Some(&file.contents)
                {
                    return Err(format!("missing or stale generated module {}", file.path));
                }
            }
            Ok(())
        };
        check_sources()?;

        let mut target_leaves = BTreeSet::new();
        for id in self.statements.keys() {
            if let Some((_, law)) = id.rsplit_once("::") {
                target_leaves.insert(format!("law_{law}"));
            }
        }
        let cache_key = cache.map(|_| {
            let pkg_digest = hash_lean_package_closure(dir);
            let mut parts: Vec<&[u8]> = vec![pkg_digest.as_bytes()];
            for leaf in &target_leaves {
                parts.push(leaf.as_bytes());
            }
            crate::lang::cache::CacheKey::from_parts(
                DOMAIN,
                SCHEMA,
                crate::lang::cache::ToolchainId::detect_external_tools(),
                &parts,
            )
        });
        if let (Some(c), Some(key)) = (cache, &cache_key)
            && let Ok(Some(digest)) = c.get_ref(DOMAIN, key)
            && let Ok(Some(blob)) = c.get_blob(&digest)
            && blob.kind == crate::lang::cache::CacheArtifactKind::OutcomeRecord
            && blob.schema == SCHEMA
            && let Ok((summary, discharged)) = serde_json::from_slice::<(
                audit::AuditSummary,
                BTreeMap<String, String>,
            )>(&blob.payload)
        {
            return Ok((summary, discharged));
        }

        let summary = audit::run_with_policy(
            dir,
            audit::Mode::Audit { paranoid: false },
            audit::AuditPolicy::default(),
        )
        .map_err(|e| e.to_string())?;

        let discovered = audit::discover_law_theorems(dir, &target_leaves)
            .map_err(|e| e.to_string())?;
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
            audit::verify_law_statements(dir, &obligations_to_check, false)
                .map_err(|e| e.to_string())?;
        }
        check_sources()?;
        if let (Some(c), Some(key)) = (cache, &cache_key)
            && let Ok(bytes) = serde_json::to_vec(&(&summary, &discharged))
            && let Ok(digest) = c.put_blob(
                crate::lang::cache::CacheArtifactKind::OutcomeRecord,
                SCHEMA,
                &[],
                &bytes,
            )
        {
            let _ = c.put_ref(DOMAIN, key, digest);
        }
        Ok((summary, discharged))
    }
}

fn hash_lean_package_closure(dir: &Path) -> kayo_kore::ContentDigest {
    let mut files = Vec::new();
    let mut roots = vec![dir.to_path_buf()];
    for anc in dir.ancestors() {
        let candidate = anc.join("lean").join("kayo-prelude");
        if candidate.is_dir() {
            roots.push(candidate);
            break;
        }
        let sibling = anc.join("kayo-prelude");
        if sibling.is_dir() && sibling != dir {
            roots.push(sibling);
            break;
        }
    }
    for root in roots {
        collect_lean_closure_files(&root, &root, &mut files);
    }
    files.sort();
    let mut hasher = blake3::Hasher::new();
    for (label, path) in files {
        crate::lang::cache::update_len_prefixed(&mut hasher, label.as_bytes());
        if let Ok(bytes) = std::fs::read(&path) {
            crate::lang::cache::update_len_prefixed(&mut hasher, &bytes);
        }
    }
    kayo_kore::ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn collect_lean_closure_files(root: &Path, cur: &Path, out: &mut Vec<(String, std::path::PathBuf)>) {
    let Ok(entries) = std::fs::read_dir(cur) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if name_str == ".lake" || name_str == "target" || name_str.starts_with('.') {
                continue;
            }
            collect_lean_closure_files(root, &path, out);
        } else if path.extension().is_some_and(|e| e == "lean" || e == "toml")
            || name_str == "lean-toolchain"
            || name_str == "lake-manifest.json"
        {
            let rel = path.strip_prefix(root).unwrap_or(&path);
            let root_name = root.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            out.push((format!("{root_name}/{}", rel.display()), path));
        }
    }
}

fn laws(
    s: &AuditSettings,
    proofs: &mut ProofAuditSummary,
    ledger: &ReviewLedger,
    roots: &BTreeMap<String, String>,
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

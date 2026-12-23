#![forbid(unsafe_code)]
//! Effective execution plan resolved once per audit.
//!
//! Each axis is resolved independently with the precedence CLI over `--fast` over manifest over
//! default. The plan is serialized into [`super::AuditReport::plan`] and never mutated afterwards.

use serde::{Deserialize, Serialize};

use crate::lang::compare::{CompareLeg, NotRunReason};

/// Origin of one resolved plan axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum PlanSource {
    /// Explicit command-line selection.
    Cli,
    /// `--fast` inner-loop mode.
    Fast,
    /// Flow manifest selection or requirement.
    Manifest,
    /// Built-in default.
    Default,
}

impl PlanSource {
    /// Reason reported for a leg or axis that this source switched off.
    #[must_use]
    pub const fn not_run_reason(self) -> NotRunReason {
        match self {
            Self::Fast => NotRunReason::FastMode,
            Self::Manifest => NotRunReason::DisabledByManifest,
            Self::Cli | Self::Default => NotRunReason::DisabledByCli,
        }
    }
}

/// One resolved plan axis and its origin.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Axis<T> {
    /// Resolved value.
    pub value: T,
    /// Origin of the value.
    pub source: PlanSource,
}

impl<T> Axis<T> {
    const fn new(value: T, source: PlanSource) -> Self {
        Self { value, source }
    }
}

/// Unresolved command-line request.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PlanRequest {
    /// `--fast` inner-loop mode.
    pub fast: bool,
    /// Explicit `--legs` selection.
    pub subject_legs: Option<Vec<CompareLeg>>,
    /// Explicit `--object-legs` selection (`Some(vec![])` disables object comparisons).
    pub object_legs: Option<Vec<CompareLeg>>,
    /// Explicit proof selection (`Some(false)` for `--no-prove`).
    pub prove: Option<bool>,
    /// Explicit mutation selection (`Some(false)` for `--no-mutations`).
    pub mutations: Option<bool>,
    /// Explicit fuzzing selection (`Some(false)` for `--no-fuzz`).
    pub fuzz: Option<bool>,
}

/// Manifest inputs consulted by [`EffectiveExecutionPlan::resolve`].
#[derive(Clone, Copy, Debug)]
pub struct ManifestPlanInputs<'a> {
    /// Resolved `[spec].legs`, absent in corpus mode.
    pub spec_legs: Option<&'a [CompareLeg]>,
    /// Resolved `[oracle].legs`, absent when the manifest declares none.
    pub oracle_legs: Option<&'a [CompareLeg]>,
    /// Whether `[hillclimb]`, `[oracle] prove`, `expected_*`, spec laws, or Tier-B scanner proofs
    /// require live proofs.
    pub needs_proofs: bool,
    /// Whether this audit target executes generated differential / grammar fuzzing (`true` in
    /// manifest/flow mode; `false` in standalone corpus mode).
    pub supports_fuzz: bool,
    /// Whether the legs come from `[[subject]]` entries rather than `[spec].legs`/`[oracle].legs`.
    pub subjects_declared: bool,
}

impl Default for ManifestPlanInputs<'_> {
    fn default() -> Self {
        Self {
            spec_legs: None,
            oracle_legs: None,
            needs_proofs: false,
            supports_fuzz: true,
            subjects_declared: false,
        }
    }
}

/// Unmet-requirement message recorded when `--no-prove` overrides a manifest proof requirement.
pub const UNMET_PROOFS: &str = "manifest requires proofs; disabled by --no-prove";
/// Unmet-requirement message recorded when `--no-fuzz` disables strict differential fuzzing.
pub const UNMET_FUZZ: &str = "differential fuzzing disabled by --no-fuzz";

/// Single source of truth for which legs and axes an audit executes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectiveExecutionPlan {
    /// Corpus subject legs.
    pub subject_legs: Axis<Vec<CompareLeg>>,
    /// Object-language comparison legs.
    pub object_legs: Axis<Vec<CompareLeg>>,
    /// Generated differential fuzzing legs (`subject_legs ∩ {native, lean}`).
    pub fuzz_legs: Axis<Vec<CompareLeg>>,
    /// Live Lean verification of emitted theorems.
    pub lean_live: Axis<bool>,
    /// Live Z3 laws, overlaps and bounds.
    pub z3_proofs: Axis<bool>,
    /// `check-obligations` Lean pre-proof diagnostics.
    pub lean_obligations: Axis<bool>,
    /// Surface and Core-IR mutation campaigns.
    pub mutations: Axis<bool>,
    /// Manifest requirements switched off by the command line; each one fails the gate.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unmet_manifest_requirements: Vec<String>,
}

fn default_subject_legs() -> Vec<CompareLeg> {
    CompareLeg::CANONICAL
        .into_iter()
        .chain([CompareLeg::Tooling])
        .collect()
}

fn format_dropped_legs(required: &[CompareLeg], actual: &[CompareLeg]) -> Option<String> {
    let missing: Vec<&str> = required
        .iter()
        .filter(|leg| !actual.contains(leg))
        .map(|leg| leg.as_str())
        .collect();
    (!missing.is_empty()).then(|| missing.join(", "))
}

struct ResolvedAxes {
    subject_legs: Axis<Vec<CompareLeg>>,
    object_legs: Axis<Vec<CompareLeg>>,
    fuzz_legs: Axis<Vec<CompareLeg>>,
    lean_live: Axis<bool>,
    z3_proofs: Axis<bool>,
    lean_obligations: Axis<bool>,
    mutations: Axis<bool>,
}

fn resolve_axes(req: &PlanRequest, manifest: &ManifestPlanInputs<'_>) -> ResolvedAxes {
    let subject_legs = if req.fast {
        Axis::new(vec![CompareLeg::CoreEval], PlanSource::Fast)
    } else if let Some(legs) = &req.subject_legs {
        Axis::new(legs.clone(), PlanSource::Cli)
    } else if let Some(legs) = manifest.spec_legs {
        Axis::new(legs.to_vec(), PlanSource::Manifest)
    } else {
        Axis::new(default_subject_legs(), PlanSource::Default)
    };

    // `[spec].legs` and `[oracle].legs` are independent planes: `--legs` governs subject legs,
    // `--object-legs` governs oracle legs, and `--fast` collapses both unless explicitly overridden.
    let object_legs = if let Some(legs) = &req.object_legs {
        Axis::new(legs.clone(), PlanSource::Cli)
    } else if req.fast {
        Axis::new(Vec::new(), PlanSource::Fast)
    } else if let Some(legs) = manifest.oracle_legs {
        Axis::new(legs.to_vec(), PlanSource::Manifest)
    } else {
        Axis::new(Vec::new(), PlanSource::Default)
    };

    let z3_proofs = match req.prove {
        Some(value) => Axis::new(value, PlanSource::Cli),
        None if manifest.needs_proofs => Axis::new(true, PlanSource::Manifest),
        None => Axis::new(true, PlanSource::Default),
    };
    let lean_obligations = z3_proofs.clone();
    let lean_live = Axis::new(
        z3_proofs.value && subject_legs.value.contains(&CompareLeg::Lean),
        if z3_proofs.value {
            subject_legs.source
        } else {
            z3_proofs.source
        },
    );
    let fuzz_legs = if !manifest.supports_fuzz {
        Axis::new(Vec::new(), PlanSource::Manifest)
    } else if req.fuzz == Some(false) {
        Axis::new(Vec::new(), PlanSource::Cli)
    } else {
        let legs: Vec<CompareLeg> = subject_legs
            .value
            .iter()
            .copied()
            .filter(|leg| match leg {
                CompareLeg::Native => true,
                CompareLeg::Lean => lean_live.value,
                _ => false,
            })
            .collect();
        let source = if !z3_proofs.value
            && subject_legs.value.contains(&CompareLeg::Lean)
            && legs.is_empty()
        {
            z3_proofs.source
        } else {
            subject_legs.source
        };
        Axis::new(legs, source)
    };
    let mutations = req.mutations.map_or_else(
        || Axis::new(true, PlanSource::Default),
        |value| Axis::new(value, PlanSource::Cli),
    );

    ResolvedAxes {
        subject_legs,
        object_legs,
        fuzz_legs,
        lean_live,
        z3_proofs,
        lean_obligations,
        mutations,
    }
}

fn compute_unmet_manifest_requirements(
    req: &PlanRequest,
    manifest: &ManifestPlanInputs<'_>,
    baseline: &ResolvedAxes,
    effective: &ResolvedAxes,
) -> Vec<String> {
    let mut unmet = Vec::new();
    let (spec, object) = if manifest.subjects_declared {
        ("[[subject]] role `spec`", "[[subject]] role `object`")
    } else {
        ("[spec].legs", "[oracle].legs")
    };
    if manifest.spec_legs.is_some() {
        if let Some(dropped) =
            format_dropped_legs(&baseline.subject_legs.value, &effective.subject_legs.value)
        {
            let via = if req.fast { "--fast" } else { "--legs" };
            unmet.push(format!(
                "manifest {spec} requires {dropped}; disabled by {via}"
            ));
        } else if baseline.lean_live.value && !effective.lean_live.value {
            unmet.push(format!(
                "manifest {spec} requires live lean verification; disabled by --no-prove"
            ));
        }
    }
    if manifest.oracle_legs.is_some()
        && let Some(dropped) =
            format_dropped_legs(&baseline.object_legs.value, &effective.object_legs.value)
    {
        let via = if req.object_legs.is_some() {
            "--object-legs"
        } else {
            "--fast"
        };
        unmet.push(format!(
            "manifest {object} requires {dropped}; disabled by {via}"
        ));
    }
    if manifest.needs_proofs && baseline.z3_proofs.value && !effective.z3_proofs.value {
        unmet.push(UNMET_PROOFS.to_owned());
    }
    if manifest.supports_fuzz
        && !baseline.fuzz_legs.value.is_empty()
        && req.fuzz == Some(false)
    {
        unmet.push(UNMET_FUZZ.to_owned());
    }
    unmet
}

impl EffectiveExecutionPlan {
    /// Resolves every axis once from the command-line request and the manifest, enforcing
    /// structural monotonicity (`effective >= baseline`) for all manifest-declared axes under `--gate`.
    #[must_use]
    pub fn resolve(req: &PlanRequest, manifest: &ManifestPlanInputs<'_>) -> Self {
        let baseline = resolve_axes(&PlanRequest::default(), manifest);
        let effective = resolve_axes(req, manifest);
        let unmet_manifest_requirements =
            compute_unmet_manifest_requirements(req, manifest, &baseline, &effective);

        Self {
            subject_legs: effective.subject_legs,
            object_legs: effective.object_legs,
            fuzz_legs: effective.fuzz_legs,
            lean_live: effective.lean_live,
            z3_proofs: effective.z3_proofs,
            lean_obligations: effective.lean_obligations,
            mutations: effective.mutations,
            unmet_manifest_requirements,
        }
    }

    /// Reason reported for a subject leg that the plan did not select.
    #[must_use]
    pub const fn subject_not_run_reason(&self) -> NotRunReason {
        self.subject_legs.source.not_run_reason()
    }

    /// Returns `true` iff generated differential / grammar fuzzing runs.
    #[must_use]
    pub fn runs_fuzz(&self) -> bool {
        !self.fuzz_legs.value.is_empty()
    }

    /// Returns `true` iff the generated fuzzing axis includes the Lean batch.
    #[must_use]
    pub fn fuzz_includes_lean(&self) -> bool {
        self.fuzz_legs.value.contains(&CompareLeg::Lean)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plan_cli_no_prove_beats_manifest_needs_proofs() {
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                prove: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                needs_proofs: true,
                ..ManifestPlanInputs::default()
            },
        );
        assert_eq!(plan.z3_proofs, Axis::new(false, PlanSource::Cli));
        assert!(!plan.lean_obligations.value);
        assert!(!plan.lean_live.value);
        assert_eq!(plan.unmet_manifest_requirements, vec![UNMET_PROOFS.to_owned()]);
    }

    #[test]
    fn plan_manifest_needs_proofs_without_cli_override() {
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest::default(),
            &ManifestPlanInputs {
                needs_proofs: true,
                ..ManifestPlanInputs::default()
            },
        );
        assert_eq!(plan.z3_proofs, Axis::new(true, PlanSource::Manifest));
        assert!(plan.unmet_manifest_requirements.is_empty());
    }

    #[test]
    fn plan_cli_legs_keep_manifest_oracle_legs_independent() {
        let oracle = [CompareLeg::Native, CompareLeg::Lean];
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval]),
                prove: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: Some(&CompareLeg::CANONICAL),
                oracle_legs: Some(&oracle),
                needs_proofs: false,
                supports_fuzz: true,
                subjects_declared: false,
            },
        );
        assert_eq!(plan.subject_legs, Axis::new(vec![CompareLeg::CoreEval], PlanSource::Cli));
        assert_eq!(plan.object_legs, Axis::new(oracle.to_vec(), PlanSource::Manifest));
        assert!(plan.fuzz_legs.value.is_empty());
        assert!(!plan.runs_fuzz());
        assert!(!plan.fuzz_includes_lean());
        assert!(!plan.lean_live.value);
    }

    #[test]
    fn plan_cli_legs_matching_spec_legs_passes_gate_with_wider_oracle_legs() {
        let spec = [CompareLeg::CoreEval, CompareLeg::Native];
        let oracle = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean];
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval, CompareLeg::Native]),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: Some(&spec),
                oracle_legs: Some(&oracle),
                needs_proofs: false,
                supports_fuzz: true,
                subjects_declared: false,
            },
        );
        assert_eq!(plan.object_legs, Axis::new(oracle.to_vec(), PlanSource::Manifest));
        assert_eq!(plan.fuzz_legs, Axis::new(vec![CompareLeg::Native], PlanSource::Cli));
        assert!(plan.runs_fuzz());
        assert!(!plan.fuzz_includes_lean());
        assert!(
            plan.unmet_manifest_requirements.is_empty(),
            "passing the manifest's own [spec].legs must not drop [oracle].legs or fail --gate: {:?}",
            plan.unmet_manifest_requirements
        );
    }

    #[test]
    fn plan_cli_object_legs_win_over_fast() {
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fast: true,
                object_legs: Some(vec![CompareLeg::Symbolic]),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs::default(),
        );
        assert_eq!(plan.object_legs, Axis::new(vec![CompareLeg::Symbolic], PlanSource::Cli));
    }

    #[test]
    fn plan_fast_keeps_z3() {
        let oracle = [CompareLeg::Native];
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fast: true,
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: Some(&CompareLeg::CANONICAL),
                oracle_legs: Some(&oracle),
                needs_proofs: false,
                supports_fuzz: true,
                subjects_declared: false,
            },
        );
        assert_eq!(plan.subject_legs, Axis::new(vec![CompareLeg::CoreEval], PlanSource::Fast));
        assert_eq!(plan.object_legs, Axis::new(Vec::new(), PlanSource::Fast));
        assert!(plan.z3_proofs.value);
        assert!(!plan.runs_fuzz());
        assert_eq!(plan.subject_not_run_reason(), NotRunReason::FastMode);
        assert_eq!(
            plan.unmet_manifest_requirements,
            vec![
                "manifest [spec].legs requires native, symbolic, kore-lean, lean; disabled by --fast"
                    .to_owned(),
                "manifest [oracle].legs requires native; disabled by --fast".to_owned(),
            ]
        );
    }

    #[test]
    fn plan_gate_monotonicity_rejects_dropped_manifest_legs_and_proofs() {
        let spec = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean];
        let oracle = [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean];
        let manifest = ManifestPlanInputs {
            spec_legs: Some(&spec),
            oracle_legs: Some(&oracle),
            needs_proofs: false,
            supports_fuzz: true,
            subjects_declared: false,
        };

        // `--legs core-eval` drops `[spec].legs` while leaving `[oracle].legs` independent.
        let restricted = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval]),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(
            restricted.unmet_manifest_requirements,
            vec!["manifest [spec].legs requires native, lean; disabled by --legs".to_owned()]
        );

        // `--object-legs none` drops `[oracle].legs`.
        let no_oracle = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                object_legs: Some(Vec::new()),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(
            no_oracle.unmet_manifest_requirements,
            vec![
                "manifest [oracle].legs requires core-eval, native, lean; disabled by --object-legs"
                    .to_owned(),
            ]
        );

        // `--no-prove` disables live Lean required by `[spec].legs`.
        let no_prove = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                prove: Some(false),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(
            no_prove.unmet_manifest_requirements,
            vec![
                "manifest [spec].legs requires live lean verification; disabled by --no-prove"
                    .to_owned(),
            ]
        );

        // A manifest that only declares `legs = ["core-eval"]` has no unmet requirements under `--fast`.
        let core_only = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fast: true,
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: Some(&[CompareLeg::CoreEval]),
                oracle_legs: None,
                needs_proofs: false,
                supports_fuzz: true,
                subjects_declared: false,
            },
        );
        assert!(core_only.unmet_manifest_requirements.is_empty());

        // Corpus mode (`supports_fuzz = false`) must not fail `--gate` on `--no-fuzz`.
        let corpus_no_fuzz = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fuzz: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: None,
                oracle_legs: None,
                needs_proofs: false,
                supports_fuzz: false,
                subjects_declared: false,
            },
        );
        assert!(corpus_no_fuzz.unmet_manifest_requirements.is_empty());
        assert!(!corpus_no_fuzz.runs_fuzz());
    }

    #[test]
    fn plan_names_subjects_when_the_manifest_declares_them() {
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::Native]),
                object_legs: Some(Vec::new()),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                spec_legs: Some(&[CompareLeg::CoreEval, CompareLeg::Native]),
                oracle_legs: Some(&[CompareLeg::Lean]),
                subjects_declared: true,
                ..ManifestPlanInputs::default()
            },
        );
        assert_eq!(plan.subject_legs.value, [CompareLeg::Native]);
        assert!(plan.object_legs.value.is_empty());
        assert_eq!(
            plan.unmet_manifest_requirements,
            vec![
                "manifest [[subject]] role `spec` requires core-eval; disabled by --legs"
                    .to_owned(),
                "manifest [[subject]] role `object` requires lean; disabled by --object-legs"
                    .to_owned(),
            ]
        );
    }

    #[test]
    fn plan_default_matches_legacy() {
        let corpus = EffectiveExecutionPlan::resolve(
            &PlanRequest::default(),
            &ManifestPlanInputs::default(),
        );
        assert_eq!(corpus.subject_legs.value, default_subject_legs());
        assert_eq!(corpus.subject_legs.source, PlanSource::Default);
        assert_eq!(corpus.subject_not_run_reason(), NotRunReason::DisabledByCli);
        assert!(corpus.object_legs.value.is_empty());
        assert!(corpus.z3_proofs.value);
        assert!(corpus.mutations.value);
        assert!(corpus.lean_live.value);
        assert!(corpus.runs_fuzz());
        assert!(corpus.fuzz_includes_lean());

        let spec = [CompareLeg::CoreEval, CompareLeg::Native];
        let oracle = [CompareLeg::Symbolic];
        let flow = EffectiveExecutionPlan::resolve(
            &PlanRequest::default(),
            &ManifestPlanInputs {
                spec_legs: Some(&spec),
                oracle_legs: Some(&oracle),
                needs_proofs: false,
                supports_fuzz: true,
                subjects_declared: false,
            },
        );
        assert_eq!(flow.subject_legs, Axis::new(spec.to_vec(), PlanSource::Manifest));
        assert_eq!(flow.subject_not_run_reason(), NotRunReason::DisabledByManifest);
        assert_eq!(flow.object_legs, Axis::new(oracle.to_vec(), PlanSource::Manifest));
        assert!(!flow.lean_live.value);
        assert!(flow.runs_fuzz());
    }

    #[test]
    fn plan_narrowing_flags_record_dropped_manifest_legs() {
        let spec = [CompareLeg::CoreEval, CompareLeg::Native];
        let oracle = [CompareLeg::Native];
        let manifest = ManifestPlanInputs {
            spec_legs: Some(&spec),
            oracle_legs: Some(&oracle),
            needs_proofs: false,
            supports_fuzz: true,
            subjects_declared: false,
        };
        let fast = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fast: true,
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(fast.unmet_manifest_requirements.len(), 2);
        assert!(fast.unmet_manifest_requirements[0].contains("native"));
        assert!(fast.unmet_manifest_requirements[0].contains("--fast"));
        assert!(fast.unmet_manifest_requirements[1].contains("native"));

        let subset = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval]),
                object_legs: Some(Vec::new()),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(subset.unmet_manifest_requirements.len(), 2);
        assert!(subset.unmet_manifest_requirements[0].contains("--legs"));
        assert!(subset.unmet_manifest_requirements[1].contains("--object-legs"));

        let superset = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval, CompareLeg::Native]),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert!(superset.unmet_manifest_requirements.is_empty());

        let manifest_only = EffectiveExecutionPlan::resolve(&PlanRequest::default(), &manifest);
        assert!(manifest_only.unmet_manifest_requirements.is_empty());
    }

    #[test]
    fn plan_no_mutations_is_cli_sourced() {
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                mutations: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs::default(),
        );
        assert_eq!(plan.mutations, Axis::new(false, PlanSource::Cli));
        assert!(plan.unmet_manifest_requirements.is_empty());
    }

    #[test]
    fn plan_no_fuzz_and_no_prove_govern_fuzz_legs() {
        let no_fuzz = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fuzz: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs::default(),
        );
        assert_eq!(no_fuzz.fuzz_legs, Axis::new(Vec::new(), PlanSource::Cli));
        assert!(!no_fuzz.runs_fuzz());
        assert_eq!(
            no_fuzz.unmet_manifest_requirements,
            vec![UNMET_FUZZ.to_owned()]
        );

        let lean_no_prove = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval, CompareLeg::Lean]),
                prove: Some(false),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs::default(),
        );
        assert!(
            lean_no_prove.fuzz_legs.value.is_empty(),
            "--legs lean --no-prove must not schedule live Lean fuzzing"
        );
        assert!(!lean_no_prove.runs_fuzz());
    }
}

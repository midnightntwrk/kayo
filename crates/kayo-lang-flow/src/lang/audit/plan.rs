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
}

/// Manifest inputs consulted by [`EffectiveExecutionPlan::resolve`].
#[derive(Clone, Copy, Debug, Default)]
pub struct ManifestPlanInputs<'a> {
    /// Resolved `[spec].legs`, absent in corpus mode.
    pub spec_legs: Option<&'a [CompareLeg]>,
    /// Resolved `[oracle].legs`, absent when the manifest declares none.
    pub oracle_legs: Option<&'a [CompareLeg]>,
    /// Whether `[hillclimb]` settings require live proofs.
    pub needs_proofs: bool,
}

/// Unmet-requirement message recorded when `--no-prove` overrides a manifest proof requirement.
pub const UNMET_PROOFS: &str = "manifest requires proofs; disabled by --no-prove";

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

impl EffectiveExecutionPlan {
    /// Resolves every axis once from the command-line request and the manifest.
    #[must_use]
    pub fn resolve(req: &PlanRequest, manifest: &ManifestPlanInputs<'_>) -> Self {
        let subject_legs = if req.fast {
            Axis::new(vec![CompareLeg::CoreEval], PlanSource::Fast)
        } else if let Some(legs) = &req.subject_legs {
            Axis::new(legs.clone(), PlanSource::Cli)
        } else if let Some(legs) = manifest.spec_legs {
            Axis::new(legs.to_vec(), PlanSource::Manifest)
        } else {
            Axis::new(default_subject_legs(), PlanSource::Default)
        };

        let object_legs = if let Some(legs) = &req.object_legs {
            Axis::new(legs.clone(), PlanSource::Cli)
        } else if req.fast {
            Axis::new(Vec::new(), PlanSource::Fast)
        } else if let Some(selected) = &req.subject_legs {
            let legs = manifest
                .oracle_legs
                .unwrap_or_default()
                .iter()
                .copied()
                .filter(|leg| selected.contains(leg))
                .collect();
            Axis::new(legs, PlanSource::Cli)
        } else if let Some(legs) = manifest.oracle_legs {
            Axis::new(legs.to_vec(), PlanSource::Manifest)
        } else {
            Axis::new(Vec::new(), PlanSource::Default)
        };

        let fuzz_legs = Axis::new(
            subject_legs
                .value
                .iter()
                .copied()
                .filter(|leg| matches!(leg, CompareLeg::Native | CompareLeg::Lean))
                .collect(),
            subject_legs.source,
        );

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
        let mutations = req.mutations.map_or_else(
            || Axis::new(true, PlanSource::Default),
            |value| Axis::new(value, PlanSource::Cli),
        );

        let mut unmet_manifest_requirements = Vec::new();
        if manifest.needs_proofs && !z3_proofs.value {
            unmet_manifest_requirements.push(UNMET_PROOFS.to_owned());
        }
        if let Some(required) = manifest.spec_legs
            && subject_legs.source != PlanSource::Manifest
        {
            let flag = if req.fast { "--fast" } else { "--legs" };
            for leg in required.iter().filter(|l| !subject_legs.value.contains(*l)) {
                unmet_manifest_requirements.push(format!(
                    "manifest [spec].legs requires `{}`; dropped by {flag}",
                    leg.as_str()
                ));
            }
        }
        if let Some(required) = manifest.oracle_legs
            && object_legs.source != PlanSource::Manifest
        {
            let flag = if req.object_legs.is_some() {
                "--object-legs"
            } else if req.fast {
                "--fast"
            } else {
                "--legs"
            };
            for leg in required.iter().filter(|l| !object_legs.value.contains(*l)) {
                unmet_manifest_requirements.push(format!(
                    "manifest [oracle].legs requires object leg `{}`; dropped by {flag}",
                    leg.as_str()
                ));
            }
        }

        Self {
            subject_legs,
            object_legs,
            fuzz_legs,
            lean_live,
            z3_proofs,
            lean_obligations,
            mutations,
            unmet_manifest_requirements,
        }
    }

    /// Reason reported for a subject leg that the plan did not select.
    #[must_use]
    pub const fn subject_not_run_reason(&self) -> NotRunReason {
        self.subject_legs.source.not_run_reason()
    }

    /// Returns `true` iff the generated fuzzing axis runs (it requires the Native leg).
    #[must_use]
    pub fn runs_fuzz(&self) -> bool {
        self.fuzz_legs.value.contains(&CompareLeg::Native)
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
    fn plan_cli_legs_restrict_object_and_fuzz() {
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
            },
        );
        assert_eq!(plan.subject_legs, Axis::new(vec![CompareLeg::CoreEval], PlanSource::Cli));
        assert_eq!(plan.object_legs, Axis::new(Vec::new(), PlanSource::Cli));
        assert!(plan.fuzz_legs.value.is_empty());
        assert!(!plan.runs_fuzz());
        assert!(!plan.fuzz_includes_lean());
        assert!(!plan.lean_live.value);
    }

    #[test]
    fn plan_cli_legs_intersect_oracle_legs() {
        let oracle = [CompareLeg::Native, CompareLeg::Lean];
        let plan = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval, CompareLeg::Native]),
                ..PlanRequest::default()
            },
            &ManifestPlanInputs {
                oracle_legs: Some(&oracle),
                ..ManifestPlanInputs::default()
            },
        );
        assert_eq!(plan.object_legs.value, vec![CompareLeg::Native]);
        assert_eq!(plan.fuzz_legs, Axis::new(vec![CompareLeg::Native], PlanSource::Cli));
        assert!(plan.runs_fuzz());
        assert!(!plan.fuzz_includes_lean());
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
            },
        );
        assert_eq!(plan.subject_legs, Axis::new(vec![CompareLeg::CoreEval], PlanSource::Fast));
        assert_eq!(plan.object_legs, Axis::new(Vec::new(), PlanSource::Fast));
        assert!(plan.z3_proofs.value);
        assert!(!plan.runs_fuzz());
        assert_eq!(plan.subject_not_run_reason(), NotRunReason::FastMode);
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
        };
        let fast = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                fast: true,
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert_eq!(fast.unmet_manifest_requirements.len(), 2);
        assert!(fast.unmet_manifest_requirements[0].contains("`native`"));
        assert!(fast.unmet_manifest_requirements[0].contains("--fast"));
        assert!(fast.unmet_manifest_requirements[1].contains("object leg `native`"));

        let subset = EffectiveExecutionPlan::resolve(
            &PlanRequest {
                subject_legs: Some(vec![CompareLeg::CoreEval]),
                ..PlanRequest::default()
            },
            &manifest,
        );
        assert!(
            subset
                .unmet_manifest_requirements
                .iter()
                .all(|m| m.contains("--legs"))
        );
        assert_eq!(subset.unmet_manifest_requirements.len(), 2);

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
    }
}

//! Object-language comparisons on independently elaborated corpus programs.
use super::{CaseAuditEntry, LegCell, LegCellStatus};
use crate::lang::cache::{ArtifactCache, ObjectOutcomeKey, OutcomeBatchKey};
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, KORE_LEAN_BUDGET, KORE_LEAN_TIMEOUT_SECS, LegVerdict,
    evaluate_core_leg, evaluate_object_kore, judge_leg, kore_lean_timeout,
};
use crate::lang::flow::{KayoFlowManifest, KayoFlowProgramEntry, artifacts::Outcomes};
use crate::lang::prove::{
    LawProofStatus, OverlapZ3Status, ProveReport, prove_core_laws_with_z3,
    prove_core_laws_with_z3_cached,
};
use crate::lang::{LangError, elaborate_spec};
use std::collections::BTreeMap;

/// Per-invocation overrides of the object driver.
#[derive(Default)]
pub struct ObjectOptions<'a> {
    /// Explicit `--object-legs` request; an explicit empty set disables backend comparisons.
    /// The effective set is resolved by [`super::EffectiveExecutionPlan`].
    pub legs: Option<Vec<CompareLeg>>,
    /// Maximum concurrent corpus workers.
    pub jobs: Option<usize>,
    /// Shared verified artifact store.
    pub cache: Option<&'a dyn ArtifactCache>,
}

fn error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "object",
        detail: detail.into(),
    }
}

fn law_status_label(status: &LawProofStatus) -> &'static str {
    match status {
        LawProofStatus::Proved => "proved",
        LawProofStatus::Refuted => "refuted",
        LawProofStatus::Unknown => "unknown",
        LawProofStatus::ToolError => "toolerror",
    }
}

fn overlap_status_label(status: &OverlapZ3Status) -> &'static str {
    match status {
        OverlapZ3Status::Disjoint => "disjoint",
        OverlapZ3Status::Overlapping => "overlapping",
        OverlapZ3Status::Unknown => "unknown",
    }
}

fn proof_cell(entry: &KayoFlowProgramEntry, report: &ProveReport) -> LegCell {
    let laws: BTreeMap<_, _> = report
        .laws
        .iter()
        .map(|l| (l.name.clone(), law_status_label(&l.status).to_owned()))
        .collect();
    let overlaps: BTreeMap<_, _> = report
        .overlaps
        .iter()
        .map(|o| {
            (
                format!("{}::{}:{}", o.machine, o.rule_a, o.rule_b),
                overlap_status_label(&o.status).to_owned(),
            )
        })
        .collect();
    let mut bounds: Vec<_> = report
        .bounds_warnings
        .iter()
        .map(|b| format!("{}:{}", b.location, b.op))
        .collect();
    bounds.sort();
    let mut failures = Vec::new();
    if entry
        .expected_laws
        .as_ref()
        .map_or(report.refuted > 0, |e| e != &laws)
    {
        failures.push(format!(
            "laws expected {:?}, got {laws:?}",
            entry.expected_laws
        ));
    }
    if entry
        .expected_overlaps
        .as_ref()
        .is_some_and(|e| e != &overlaps)
    {
        failures.push(format!(
            "overlaps expected {:?}, got {overlaps:?}",
            entry.expected_overlaps
        ));
    }
    if let Some(mut expected) = entry.expected_bounds.clone() {
        expected.sort();
        if expected != bounds {
            failures.push(format!("bounds expected {expected:?}, got {bounds:?}"));
        }
    }
    LegCell {
        status: if failures.is_empty() {
            LegCellStatus::Agree
        } else {
            LegCellStatus::Disagree
        },
        output: Some(report.render_text()),
        detail: (!failures.is_empty()).then(|| failures.join(", ")),
    }
}

struct Driver<'a> {
    legs: Vec<CompareLeg>,
    prove: bool,
    oracle_timeout_secs: Option<u64>,
    timeout: std::time::Duration,
    outcomes: &'a Outcomes<'a>,
}

impl Driver<'_> {
    fn run(
        &self,
        entry: &KayoFlowProgramEntry,
        case: &mut CaseAuditEntry,
    ) -> Result<(), LangError> {
        let core = elaborate_spec(&case.source);
        let expected = entry.expected_laws.is_some()
            || entry.expected_overlaps.is_some()
            || entry.expected_bounds.is_some();
        let timer = crate::lang::Profile::start("object.core-eval");
        let reference = match &core {
            Ok(c) => evaluate_core_leg(CompareLeg::CoreEval, c),
            Err(e) => {
                if let Some(code) = e.refusal_code() {
                    CanonicalOutcome::Refused {
                        code: code.into(),
                        phase: crate::lang::compare::RefusalPhase::Static,
                    }
                } else {
                    return Err(error(e.to_string()));
                }
            }
        };
        drop(timer);
        let is_static = matches!(
            reference,
            CanonicalOutcome::Refused {
                phase: crate::lang::compare::RefusalPhase::Static,
                ..
            }
        );
        for &leg in &self.legs {
            let label = format!("object.{}", leg.as_str());
            let timer = crate::lang::Profile::start(&label);
            let actual = if let Ok(c) = &core {
                let mut out = self.outcomes.batch(
                    OutcomeBatchKey::Object(ObjectOutcomeKey {
                        leg,
                        source: &case.source,
                        oracle_timeout_secs: self.oracle_timeout_secs,
                        timeout_secs: self.timeout.as_secs(),
                        budget: KORE_LEAN_BUDGET,
                    }),
                    1,
                    || {
                        vec![match leg {
                            CompareLeg::CoreEval => reference.clone(),
                            CompareLeg::KoreLean => evaluate_object_kore(
                                c,
                                self.oracle_timeout_secs.is_some(),
                                self.timeout,
                            ),
                            _ => evaluate_core_leg(leg, c),
                        }]
                    },
                )?;
                out.pop().ok_or_else(|| error("missing object outcome"))?
            } else {
                reference.clone()
            };
            drop(timer);
            let verdict = judge_leg(leg, &reference, &actual);
            let cell = LegCell::from_verdict(
                &verdict,
                Some(super::spec_flow::describe_canonical_outcome(&actual).1),
            );
            case.parity_ok &= matches!(verdict, LegVerdict::Agree | LegVerdict::StaticRefusalAgree);
            case.legs.insert(format!("object:{}", leg.as_str()), cell);
        }
        if self.prove && (!is_static || expected) {
            let proof = match &core {
                Ok(c) => {
                    let timer = crate::lang::Profile::start("object.z3");
                    let rep = if let Some(cache) = self.outcomes.cache {
                        let tc = crate::lang::cache::detect_external_tools();
                        prove_core_laws_with_z3_cached(c, cache, &tc)?
                    } else {
                        prove_core_laws_with_z3(c)?
                    };
                    drop(timer);
                    if !expected
                        && rep.total == 0
                        && rep.overlaps.is_empty()
                        && rep.bounds_safe == 0
                        && rep.bounds_warnings.is_empty()
                    {
                        return Ok(());
                    }
                    proof_cell(entry, &rep)
                }
                Err(e) => LegCell {
                    status: LegCellStatus::Error,
                    detail: Some(e.to_string()),
                    output: None,
                },
            };
            case.parity_ok &= !proof.failed();
            case.legs.insert("object:z3".into(), proof);
        }
        Ok(())
    }
}

/// Runs object comparisons over `legs`, both resolved once by the effective execution plan.
pub(super) fn compare(
    manifest: &KayoFlowManifest,
    cases: &mut [CaseAuditEntry],
    opts: &ObjectOptions<'_>,
    outcomes: &Outcomes<'_>,
    legs: &[CompareLeg],
    prove: bool,
) -> Result<(), LangError> {
    let oracle = &manifest.oracle;
    if manifest.spec.driver != "source" {
        return Ok(());
    }
    let driver = Driver {
        legs: legs.to_vec(),
        prove: prove
            && (oracle.prove
                || manifest.program.iter().any(|p| {
                    p.expected_laws.is_some()
                        || p.expected_overlaps.is_some()
                        || p.expected_bounds.is_some()
                })),
        oracle_timeout_secs: oracle.kore_lean_timeout_secs,
        timeout: kore_lean_timeout(
            oracle
                .kore_lean_timeout_secs
                .unwrap_or(KORE_LEAN_TIMEOUT_SECS),
        ),
        outcomes,
    };
    if driver.legs.is_empty() && !driver.prove {
        return Ok(());
    }
    let jobs = opts
        .jobs
        .or(oracle.jobs)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
        .min(cases.len());
    if jobs == 0 {
        return Err(error("object jobs must be positive"));
    }
    let tasks: Vec<_> = manifest
        .program
        .iter()
        .zip(cases.iter_mut())
        .filter(|(e, _)| !e.modules())
        .collect();
    let queue = std::sync::Mutex::new(tasks.into_iter());

    std::thread::scope(|s| {
        let mut threads = Vec::new();
        for _ in 0..jobs {
            threads.push(
                std::thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(s, || {
                        loop {
                            let task = queue
                                .lock()
                                .map_err(|_| error("object queue poisoned"))?
                                .next();
                            let Some((entry, case)) = task else { break };
                            driver.run(entry, case)?;
                        }
                        Ok::<_, LangError>(())
                    })
                    .map_err(|e| error(e.to_string()))?,
            );
        }
        for t in threads {
            t.join().map_err(|_| error("object worker panicked"))??;
        }
        Ok(())
    })
}

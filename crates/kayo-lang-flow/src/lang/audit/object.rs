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
    let unpinned = entry.expected_laws.is_none();
    let tool_errors: Vec<_> = report
        .laws
        .iter()
        .filter(|l| unpinned && matches!(l.status, LawProofStatus::ToolError))
        .map(|l| l.name.as_str())
        .collect();
    let unknown: Vec<_> = report
        .laws
        .iter()
        .filter(|l| unpinned && matches!(l.status, LawProofStatus::Unknown))
        .map(|l| l.name.as_str())
        .collect();
    let (status, detail) = if !failures.is_empty() {
        (LegCellStatus::Disagree, Some(failures.join(", ")))
    } else if !tool_errors.is_empty() {
        (
            LegCellStatus::Error,
            Some(format!("z3 tool error on laws {tool_errors:?}")),
        )
    } else if !unknown.is_empty() {
        (
            LegCellStatus::Incomplete,
            Some(format!("z3 returned unknown on laws {unknown:?}")),
        )
    } else {
        (LegCellStatus::Agree, None)
    };
    LegCell {
        status,
        output: Some(report.render_text()),
        detail,
    }
}

struct Driver<'a> {
    prove: bool,
    oracle_timeout_secs: Option<u64>,
    timeout: std::time::Duration,
    outcomes: &'a Outcomes<'a>,
    toolchain: Option<crate::lang::cache::ToolchainId>,
}

/// Object legs for one entry: the plan-wide legs followed by the entry's additional legs.
fn entry_object_legs(
    base: &[CompareLeg],
    entry: &KayoFlowProgramEntry,
    allow_entry_legs: bool,
) -> Result<Vec<CompareLeg>, LangError> {
    let mut legs = base.to_vec();
    if allow_entry_legs {
        for name in &entry.object_legs {
            let leg = CompareLeg::parse_name(name)
                .map_err(|e| error(format!("{} object_legs: {e}", entry.id)))?;
            if !legs.contains(&leg) {
                legs.push(leg);
            }
        }
    }
    Ok(legs)
}

impl Driver<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "coordinates object-leg comparison, Z3 proofs, and per-case leg overrides"
    )]
    fn run(
        &self,
        entry: &KayoFlowProgramEntry,
        legs: &[CompareLeg],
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
                if let Some(outcome) = crate::lang::flow::canonicalize_static_lang_error(e) {
                    outcome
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
        for &leg in legs {
            let Ok(c) = &core else {
                case.legs.insert(
                    format!("object:{}", leg.as_str()),
                    LegCell {
                        status: LegCellStatus::NotApplicable,
                        output: None,
                        detail: Some(format!(
                            "not applicable: elaboration refused statically ({})",
                            super::spec_flow::describe_canonical_outcome(&reference).1
                        )),
                    },
                );
                continue;
            };
            let label = format!("object.{}", leg.as_str());
            let timer = crate::lang::Profile::start(&label);
            let actual = {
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
            };
            drop(timer);
            if leg != CompareLeg::CoreEval
                && let CanonicalOutcome::Error { message } = &actual
                && (message.contains("requires Tier B/C runtime support unsupported by")
                    || message.contains("exceeds explicit DFA state limit"))
            {
                case.legs.insert(
                    format!("object:{}", leg.as_str()),
                    LegCell {
                        status: LegCellStatus::NotApplicable,
                        output: None,
                        detail: Some(format!("not applicable: {message}")),
                    },
                );
                continue;
            }
            let expected_incomplete = entry
                .expect
                .as_deref()
                .and_then(|e| e.strip_prefix("incomplete:"));
            let cell = if let Some(exp_reason) = expected_incomplete {
                let output = Some(super::spec_flow::describe_canonical_outcome(&actual).1);
                match &actual {
                    CanonicalOutcome::Incomplete { reason } if reason == exp_reason => {
                        LegCell::from_verdict(&LegVerdict::Agree, output)
                    }
                    CanonicalOutcome::Incomplete { reason }
                        if leg == CompareLeg::Lean && reason == "timeout" =>
                    {
                        LegCell::from_verdict(&LegVerdict::Agree, output)
                    }
                    CanonicalOutcome::Finished { .. }
                        if leg == CompareLeg::Lean
                            && exp_reason.starts_with("call-depth-limit:") =>
                    {
                        LegCell {
                            status: LegCellStatus::NotApplicable,
                            output: None,
                            detail: Some(format!(
                                "not applicable: Lean uses fuel-monotone defaultFuel (4096) rather than {exp_reason} ({})",
                                super::spec_flow::describe_canonical_outcome(&actual).1
                            )),
                        }
                    }
                    _ => LegCell::from_verdict(&judge_leg(leg, &reference, &actual), output),
                }
            } else {
                let verdict = judge_leg(leg, &reference, &actual);
                LegCell::from_verdict(
                    &verdict,
                    Some(super::spec_flow::describe_canonical_outcome(&actual).1),
                )
            };
            case.parity_ok &= !cell.failed();
            case.legs.insert(format!("object:{}", leg.as_str()), cell);
        }
        if self.prove && (!is_static || expected) {
            let proof = match &core {
                Ok(c) => {
                    let timer = crate::lang::Profile::start("object.z3");
                    let rep = if let (Some(cache), Some(tc)) =
                        (self.outcomes.cache, self.toolchain.as_ref())
                    {
                        prove_core_laws_with_z3_cached(c, cache, tc)?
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
    allow_entry_legs: bool,
    prove: bool,
) -> Result<(), LangError> {
    let oracle = &manifest.oracle;
    if manifest.spec.driver != "source" {
        return Ok(());
    }
    let prove = prove
        && (oracle.prove
            || manifest.program.iter().any(|p| {
                p.expected_laws.is_some()
                    || p.expected_overlaps.is_some()
                    || p.expected_bounds.is_some()
            }));
    let allow_entry_legs = allow_entry_legs && opts.legs.as_ref().is_none_or(|l| !l.is_empty());
    let entries: BTreeMap<&str, (&KayoFlowProgramEntry, Vec<CompareLeg>)> = manifest
        .program
        .iter()
        .filter(|e| !e.modules())
        .map(|e| entry_object_legs(legs, e, allow_entry_legs).map(|l| (e.id.as_str(), (e, l))))
        .collect::<Result<_, LangError>>()?;
    if !prove && entries.values().all(|(_, l)| l.is_empty()) {
        return Ok(());
    }
    let tasks: Vec<_> = cases
        .iter_mut()
        .filter_map(|case| {
            let (entry, entry_legs) = entries.get(case.id.as_str())?;
            Some((*entry, entry_legs.as_slice(), case))
        })
        .collect();
    if tasks.is_empty() {
        return Ok(());
    }
    let requested = opts
        .jobs
        .or(oracle.jobs)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
    if requested == 0 {
        return Err(error("object jobs must be positive"));
    }
    let jobs = requested.min(tasks.len()).max(1);
    let driver = Driver {
        prove,
        oracle_timeout_secs: oracle.kore_lean_timeout_secs,
        timeout: kore_lean_timeout(
            oracle
                .kore_lean_timeout_secs
                .unwrap_or(KORE_LEAN_TIMEOUT_SECS),
        ),
        outcomes,
        toolchain: (prove && outcomes.cache.is_some())
            .then(crate::lang::cache::detect_external_tools),
    };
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
                            let Some((entry, entry_legs, case)) = task else { break };
                            driver.run(entry, entry_legs, case)?;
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

#[cfg(test)]
mod tests {
    use super::{CompareLeg, KayoFlowProgramEntry, entry_object_legs};

    fn entry(toml_src: &str) -> KayoFlowProgramEntry {
        toml::from_str(toml_src).expect("entry")
    }

    #[test]
    fn entry_object_legs_union_plan_legs_and_reject_unknown_names() {
        let e = entry("id = \"c1\"\nfile = \"c1.kayo\"\nobject_legs = [\"native\", \"core-eval\"]\n");
        let legs = entry_object_legs(&[CompareLeg::CoreEval], &e, true).expect("legs");
        assert_eq!(legs, vec![CompareLeg::CoreEval, CompareLeg::Native]);
        assert!(entry_object_legs(&[], &e, false).expect("legs").is_empty());

        let bad = entry("id = \"c2\"\nfile = \"c2.kayo\"\nobject_legs = [\"no-such-leg\"]\n");
        assert!(entry_object_legs(&[], &bad, true).is_err());
    }
}

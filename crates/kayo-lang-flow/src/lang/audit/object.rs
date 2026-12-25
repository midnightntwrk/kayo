//! Object-language comparisons on independently elaborated corpus programs.
use super::{CaseAuditEntry, LegCell, LegCellStatus};
use crate::lang::cache::{ArtifactCache, ObjectOutcomeKey, OutcomeBatchKey};
use crate::lang::compare::{
    CanonicalOutcome, CompareLeg, KORE_LEAN_BUDGET, KORE_LEAN_TIMEOUT_SECS, LEG_SHARD_CASES,
    LegVerdict, evaluate_core_leg, evaluate_core_leg_shard, evaluate_object_kore, judge_leg,
    kore_lean_timeout, leg_is_sharded,
};
use crate::lang::core_ir::CoreProgram;
use crate::lang::flow::{KayoFlowManifest, KayoFlowCaseEntry, artifacts::Outcomes};
use crate::lang::prove::{
    LawProofStatus, OverlapZ3Status, ProveReport, prove_core_laws_with_z3,
    prove_core_laws_with_z3_cached,
};
use crate::lang::{LangError, elaborate_spec};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, atomic::Ordering};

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
        LawProofStatus::SoundnessFault => "soundnessfault",
    }
}

fn overlap_status_label(status: &OverlapZ3Status) -> &'static str {
    match status {
        OverlapZ3Status::Disjoint => "disjoint",
        OverlapZ3Status::Overlapping => "overlapping",
        OverlapZ3Status::Unknown => "unknown",
    }
}

/// `object_proof::*` obligations that each case pins, by case ID.
///
/// An empty pin asserts that the program has no such result, so it is an obligation as well.
pub(super) fn pinned_proofs(manifest: &KayoFlowManifest) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for entry in manifest.cases.iter().filter(|e| e.pins_proofs()) {
        let keys_of = |pins: &Option<BTreeMap<String, String>>| {
            pins.as_ref().map(|p| p.keys().cloned().collect::<Vec<_>>())
        };
        let tags = out.entry(entry.id.clone()).or_default();
        for (kind, names) in [
            ("law", keys_of(&entry.expected_laws)),
            ("overlap", keys_of(&entry.expected_overlaps)),
            ("bound", entry.expected_bounds.clone()),
        ] {
            match names {
                Some(names) if names.is_empty() => {
                    tags.insert(format!("object_proof::{kind}::<none>"));
                }
                Some(names) => {
                    tags.extend(names.iter().map(|n| format!("object_proof::{kind}::{n}")));
                }
                None => {}
            }
        }
    }
    out
}

fn proof_cell(entry: &KayoFlowCaseEntry, report: &ProveReport) -> LegCell {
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
    // No pin accepts a soundness fault, so this ignores `expected_laws`.
    failures.extend(
        (report.laws.iter())
            .filter(|l| l.status == LawProofStatus::SoundnessFault)
            .map(|l| format!("law `{}` has a soundness fault", l.name)),
    );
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

struct Task<'a> {
    entry: &'a KayoFlowCaseEntry,
    legs: &'a [CompareLeg],
    prove: bool,
    case: &'a mut CaseAuditEntry,
    core: Option<Result<CoreProgram, LangError>>,
    /// Outcomes of the sharded legs.
    ready: BTreeMap<CompareLeg, CanonicalOutcome>,
}

/// Runs `work` on every item with at most `jobs` threads, returning the results in item order.
/// The first error stops the remaining items.
fn parallel<T: Send, R: Send>(
    jobs: usize,
    items: Vec<T>,
    work: impl Fn(T) -> Result<R, LangError> + Sync,
) -> Result<Vec<R>, LangError> {
    let jobs = jobs.min(items.len());
    let queue = Mutex::new(items.into_iter().enumerate());
    let mut rows = std::thread::scope(|s| {
        let mut threads = Vec::new();
        for _ in 0..jobs {
            threads.push(
                std::thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(s, || {
                        let mut done = Vec::new();
                        loop {
                            let next = queue
                                .lock()
                                .map_err(|_| error("object queue poisoned"))?
                                .next();
                            let Some((index, item)) = next else {
                                break;
                            };
                            done.push((index, work(item)?));
                        }
                        Ok::<_, LangError>(done)
                    })
                    .map_err(|e| error(e.to_string()))?,
            );
        }
        let mut rows = Vec::new();
        for t in threads {
            rows.extend(t.join().map_err(|_| error("object worker panicked"))??);
        }
        Ok::<_, LangError>(rows)
    })?;
    rows.sort_unstable_by_key(|(index, _)| *index);
    Ok(rows.into_iter().map(|(_, row)| row).collect())
}

/// Number of cold programs per compiler run: every worker gets a shard when shards of the
/// smallest useful size suffice, and no shard exceeds the largest size.
fn shard_size(cold: usize, jobs: usize) -> usize {
    let (min, max) = LEG_SHARD_CASES;
    cold.div_ceil(jobs.max(1)).clamp(min, max)
}

struct Driver<'a> {
    oracle_timeout_secs: Option<u64>,
    timeout: std::time::Duration,
    outcomes: &'a Outcomes<'a>,
    toolchain: Option<crate::lang::cache::ToolchainId>,
}

impl Driver<'_> {
    fn outcome(
        &self,
        leg: CompareLeg,
        source: &str,
        run: impl FnOnce() -> CanonicalOutcome,
    ) -> Result<CanonicalOutcome, LangError> {
        self.batch(leg, source, || vec![run()])?
            .pop()
            .ok_or_else(|| error("missing object outcome"))
    }

    fn batch(
        &self,
        leg: CompareLeg,
        source: &str,
        run: impl FnOnce() -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        self.outcomes.batch(
            OutcomeBatchKey::Object(ObjectOutcomeKey {
                leg,
                source,
                oracle_timeout_secs: self.oracle_timeout_secs,
                timeout_secs: self.timeout.as_secs(),
                budget: KORE_LEAN_BUDGET,
            }),
            1,
            run,
        )
    }

    /// The stored outcome of `source` on `leg`. A miss is not counted, because the evaluation
    /// that follows it counts one.
    fn stored(&self, leg: CompareLeg, source: &str) -> Result<Option<CanonicalOutcome>, LangError> {
        if self.outcomes.cache.is_none() {
            return Ok(None);
        }
        let mut missed = false;
        let row = self.batch(leg, source, || {
            missed = true;
            Vec::new()
        });
        if missed {
            self.outcomes.misses.fetch_sub(1, Ordering::Relaxed);
            return Ok(None);
        }
        Ok(row?.pop())
    }

    /// Elaborates the program of `task` and reads its stored outcomes on the sharded legs.
    fn prepare(&self, task: &mut Task<'_>) -> Result<(), LangError> {
        let core = elaborate_spec(&task.case.source);
        if core.is_ok() {
            for &leg in task.legs.iter().filter(|&&leg| leg_is_sharded(leg)) {
                if let Some(outcome) = self.stored(leg, &task.case.source)? {
                    task.ready.insert(leg, outcome);
                }
            }
        }
        task.core = Some(core);
        Ok(())
    }

    /// Evaluates the cold programs of `tasks` on the sharded legs. Every program keeps its own
    /// cache record, which is stored as soon as its shard ends.
    fn run_shards(&self, tasks: &mut [Task<'_>], jobs: usize) -> Result<(), LangError> {
        let mut cold: BTreeMap<CompareLeg, BTreeMap<&str, (&CoreProgram, Vec<usize>)>> =
            BTreeMap::new();
        for (index, task) in tasks.iter().enumerate() {
            let Some(Ok(core)) = &task.core else {
                continue;
            };
            for &leg in task.legs {
                if leg_is_sharded(leg) && !task.ready.contains_key(&leg) {
                    cold.entry(leg)
                        .or_default()
                        .entry(&task.case.source)
                        .or_insert_with(|| (core, Vec::new()))
                        .1
                        .push(index);
                }
            }
        }
        let mut shards = Vec::new();
        for (leg, programs) in cold {
            let count = programs.len().div_ceil(shard_size(programs.len(), jobs));
            let mut programs: Vec<_> = programs.into_iter().collect();
            programs.sort_by_key(|(source, _)| std::cmp::Reverse(source.len()));
            let mut balanced = vec![Vec::new(); count];
            for (index, program) in programs.into_iter().enumerate() {
                balanced[index % count].push(program);
            }
            shards.extend(balanced.into_iter().map(|programs| (leg, programs)));
        }
        let rows = parallel(jobs, shards, |(leg, programs)| {
            let label = format!("object.{}.shard", leg.as_str());
            let timer = crate::lang::Profile::start(&label);
            let cores: Vec<_> = programs.iter().map(|(_, (core, _))| *core).collect();
            let outcomes = evaluate_core_leg_shard(leg, &cores);
            drop(timer);
            if outcomes.len() != programs.len() {
                return Err(error("shard outcome count mismatch"));
            }
            programs
                .into_iter()
                .zip(outcomes)
                .map(|((source, (_, indices)), outcome)| {
                    Ok((leg, indices, self.outcome(leg, source, || outcome)?))
                })
                .collect::<Result<Vec<_>, LangError>>()
        })?;
        for (leg, indices, outcome) in rows.into_iter().flatten() {
            for index in indices {
                tasks[index].ready.insert(leg, outcome.clone());
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "coordinates object-leg comparison and Z3 proofs"
    )]
    fn run(&self, task: Task<'_>) -> Result<(), LangError> {
        let Task {
            entry,
            legs,
            prove,
            case,
            core,
            mut ready,
        } = task;
        let core = core.unwrap_or_else(|| elaborate_spec(&case.source));
        let expected = entry.pins_proofs();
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
            let actual = match ready.remove(&leg) {
                Some(outcome) => outcome,
                None => self.outcome(leg, &case.source, || match leg {
                    CompareLeg::CoreEval => reference.clone(),
                    CompareLeg::KoreLean => {
                        evaluate_object_kore(c, self.oracle_timeout_secs.is_some(), self.timeout)
                    }
                    _ => evaluate_core_leg(leg, c),
                })?,
            };
            drop(timer);
            if reference.soundness_fault().is_none()
                && let Some(reason) =
                    crate::lang::compare::unsupported_capability_reason(leg, &actual)
            {
                case.legs.insert(
                    format!("object:{}", leg.as_str()),
                    LegCell {
                        status: LegCellStatus::NotApplicable,
                        output: None,
                        detail: Some(format!("not applicable: {reason}")),
                    },
                );
                continue;
            }
            let expected_incomplete = entry
                .expect
                .as_deref()
                .and_then(|e| e.strip_prefix("incomplete:"))
                .filter(|_| reference.soundness_fault().is_none());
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
        if prove && (!is_static || expected) {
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
    prove: bool,
) -> Result<(), LangError> {
    if manifest.spec.driver != "source" {
        return Ok(());
    }
    let mut entries: BTreeMap<&str, (&KayoFlowCaseEntry, Vec<CompareLeg>, bool)> =
        BTreeMap::new();
    for entry in manifest.cases.iter().filter(|e| !e.modules()) {
        let legs: Vec<CompareLeg> = legs
            .iter()
            .copied()
            .filter(|leg| manifest.object_leg_in_domain(entry, *leg))
            .collect();
        let prove = prove && manifest.proves_object(entry);
        if prove || !legs.is_empty() {
            entries.insert(&entry.id, (entry, legs, prove));
        }
    }
    let prove = entries.values().any(|(_, _, prove)| *prove);
    let mut tasks: Vec<_> = cases
        .iter_mut()
        .filter_map(|case| {
            let (entry, legs, prove) = entries.get(case.id.as_str())?;
            Some(Task {
                entry,
                legs,
                prove: *prove,
                case,
                core: None,
                ready: BTreeMap::new(),
            })
        })
        .collect();
    if tasks.is_empty() {
        return Ok(());
    }
    let requested = opts
        .jobs
        .or(manifest.worker_jobs())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
    if requested == 0 {
        return Err(error("object jobs must be positive"));
    }
    let jobs = requested.min(tasks.len()).max(1);
    let oracle_timeout_secs = manifest.object_kore_lean_timeout_secs();
    let driver = Driver {
        oracle_timeout_secs,
        timeout: kore_lean_timeout(oracle_timeout_secs.unwrap_or(KORE_LEAN_TIMEOUT_SECS)),
        outcomes,
        toolchain: (prove && outcomes.cache.is_some())
            .then(crate::lang::cache::detect_external_tools),
    };
    if tasks
        .iter()
        .any(|task| task.legs.iter().any(|&leg| leg_is_sharded(leg)))
    {
        parallel(jobs, tasks.iter_mut().collect(), |task| driver.prepare(task))?;
        driver.run_shards(&mut tasks, jobs)?;
    }
    parallel(jobs, tasks, |task| driver.run(task))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;
    use crate::lang::audit::CaseReviewInfo;
    use crate::lang::cache::MemoryCache;

    const SOURCES: [&str; 6] = [
        "fn add(x: Int) -> Int { x + 1 } test t { add(41) }",
        "fn half(a: U8, b: U8) -> U8 { a / b } test t { half(4, 0) }",
        "partial fn deep(n: Int) -> Int { 1 + deep(n + 1) } test t { deep(0) }",
        "test t { missing(1) }",
        "const K: U8 = 7; test t { K }",
        "fn add(x: Int) -> Int { x + 1 } test t { add(41) }",
    ];

    fn manifest(count: usize) -> KayoFlowManifest {
        let mut toml = "[spec]\nentry = \"spec.kayo\"\ndriver = \"source\"\n".to_owned();
        for id in 0..count {
            writeln!(toml, "[[case]]\nid = \"c{id}\"\nfile = \"c{id}.kayo\"").expect("write to a string");
        }
        KayoFlowManifest::parse_str(&toml, "object test").expect("manifest")
    }

    fn cases(sources: &[&str]) -> Vec<CaseAuditEntry> {
        sources
            .iter()
            .enumerate()
            .map(|(id, source)| CaseAuditEntry {
                id: format!("c{id}"),
                path: String::new(),
                group_key: String::new(),
                group_label: String::new(),
                description: String::new(),
                outcome_kind: String::new(),
                outcome_summary: String::new(),
                legs: BTreeMap::new(),
                parity_ok: true,
                mutants_killed: Vec::new(),
                mutants_survived: Vec::new(),
                rule_hits: BTreeMap::new(),
                review: CaseReviewInfo::not_tracked(),
                source: (*source).to_owned(),
            })
            .collect()
    }

    fn native_cells(sources: &[&str], outcomes: &Outcomes<'_>) -> Vec<LegCell> {
        let mut cases = cases(sources);
        compare(
            &manifest(sources.len()),
            &mut cases,
            &ObjectOptions {
                jobs: Some(2),
                ..ObjectOptions::default()
            },
            outcomes,
            &[CompareLeg::Native],
            false,
        )
        .expect("object comparison");
        cases
            .iter_mut()
            .map(|case| case.legs.remove("object:native").expect("native cell"))
            .collect()
    }

    fn counts(outcomes: &Outcomes<'_>) -> (usize, usize) {
        (
            outcomes.hits.load(Ordering::Relaxed),
            outcomes.misses.load(Ordering::Relaxed),
        )
    }

    #[test]
    fn sharded_object_cases_keep_their_own_cache_records() {
        let store = MemoryCache::new();
        let cold = Outcomes::new(Some(&store));
        let sharded = native_cells(&SOURCES, &cold);
        assert_eq!(counts(&cold), (0, 4));
        for (index, source) in SOURCES.iter().enumerate() {
            assert_eq!(
                native_cells(&[source], &Outcomes::new(None)),
                [sharded[index].clone()],
                "{source}"
            );
        }
        assert_eq!(sharded[0].status, LegCellStatus::Agree);
        assert_eq!(sharded[1].status, LegCellStatus::Agree);
        assert_eq!(sharded[2].status, LegCellStatus::Incomplete);
        assert_eq!(sharded[3].status, LegCellStatus::NotApplicable);

        let warm = Outcomes::new(Some(&store));
        assert_eq!(native_cells(&SOURCES, &warm), sharded);
        assert_eq!(counts(&warm), (4, 1), "only the incomplete outcome is not stored");

        let mut edited = SOURCES;
        edited[4] = "const K: U8 = 8; test t { K }";
        let one_edit = Outcomes::new(Some(&store));
        native_cells(&edited, &one_edit);
        assert_eq!(counts(&one_edit), (3, 2));
    }

    #[test]
    fn shard_size_feeds_every_worker_within_bounds() {
        for (cold, jobs, size) in [(1, 8, 8), (40, 8, 8), (96, 8, 12), (500, 8, 16)] {
            assert_eq!(shard_size(cold, jobs), size);
        }
    }

    #[test]
    fn symbolic_object_leg_classifies_declared_unsupported_grammar_op_as_not_applicable() {
        let src = r#"
tokens OptLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
enum OptWrap { Wrap(Option<Int>) }
grammar OptG : OptLex <-> OptWrap {
    OptWrap { "a" n:Num? <-> OptWrap::Wrap(n); }
}
test t {
    match OptG_parse_cst("a ") {
        Option::Some(cst) => cst.span.end,
        Option::None => 99,
    }
}
"#;
        let mut cases = cases(&[src]);
        compare(
            &manifest(1),
            &mut cases,
            &ObjectOptions {
                jobs: Some(1),
                ..ObjectOptions::default()
            },
            &Outcomes::new(None),
            &[CompareLeg::CoreEval, CompareLeg::Symbolic],
            false,
        )
        .expect("object comparison");
        assert!(cases[0].parity_ok);
        assert_eq!(cases[0].legs["object:core-eval"].status, LegCellStatus::Agree);
        assert_eq!(
            cases[0].legs["object:symbolic"].status,
            LegCellStatus::NotApplicable
        );
        assert_eq!(
            cases[0].legs["object:symbolic"].detail.as_deref(),
            Some(
                "not applicable: SymbolicBackend::emit failed: symbolic backend error: symbolic lowering failed: grammar operation `OptG_parse_cst` is unsupported by SymbolicBackend"
            )
        );
    }

    #[test]
    fn parallel_keeps_item_order_and_reports_errors() {
        let square = |n: usize| Ok(n * n);
        assert_eq!(
            parallel(3, (0..20).collect(), square).expect("rows"),
            (0..20).map(|n| n * n).collect::<Vec<_>>()
        );
        assert!(parallel(3, Vec::new(), square).expect("no rows").is_empty());
        assert!(parallel(2, vec![1, 2, 3], |n| if n == 2 { Err(error("two")) } else { Ok(n) }).is_err());
    }
}

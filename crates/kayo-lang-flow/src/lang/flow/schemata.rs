//! Native workers propose the first killer. `CoreEval` independently verifies it before
//! recording a kill or witness, and scans the cone if no proposed kill checks out.
use super::{
    BTreeMap, CanonicalOutcome, CaseDepSet, CompareLeg, CoreProgram, KayoFlowMutationInput,
    KayoFlowReport, LangError, LoadedFlowSpec, check_and_elaborate, curated_candidates,
    grade_vector_leg_outcomes, load_spec_and_hooks, resolve_vector_test,
};
use crate::lang::compare::ordered_workers;
use crate::lang::compare::{MutantSchemata, supports_native_request};

pub(crate) struct Campaign {
    runner: Option<MutantSchemata>,
    pub(super) curated: Vec<Result<CoreProgram, LangError>>,
    pub(super) auto: Vec<(String, CoreProgram)>,
    pub(super) killers: Vec<Option<(usize, usize)>>,
}

impl Campaign {
    pub(crate) fn prepare(
        base: Option<&CoreProgram>,
        loaded: &LoadedFlowSpec,
        edits: &[KayoFlowMutationInput],
        jobs: usize,
        auto: Vec<(String, CoreProgram)>,
    ) -> Self {
        let curated = ordered_workers(edits.len(), jobs, |i| {
            load_spec_and_hooks(&loaded.entry_path, &edits[i].overrides)
                .and_then(|(prog, _)| check_and_elaborate(&prog))
        });
        let count = curated.len() + auto.len();
        let mut campaign = Self {
            runner: None,
            curated,
            auto,
            killers: vec![None; count],
        };
        if let Some(core) = base {
            campaign.compile(core, loaded);
        }
        campaign
    }

    fn compile(&mut self, core: &CoreProgram, loaded: &LoadedFlowSpec) {
        if !self.killers.is_empty()
            && loaded.wasm_hooks.is_empty()
            && loaded.vectors.iter().flat_map(|(_, vs)| vs).any(|v| {
                resolve_vector_test(loaded, core, v)
                    .is_ok_and(|test| supports_native_request(core, &test))
            })
        {
            let _timer = crate::lang::Profile::start("mutation.compile");
            let programs: Vec<_> = self.programs().map(|(_, p)| p).collect();
            self.runner = match MutantSchemata::build(core, &programs) {
                Ok(result) => result,
                Err(e) => {
                    eprintln!("schemata compilation failed, falling back to CoreEval: {e}");
                    None
                }
            };
        }
    }

    fn programs(&self) -> impl Iterator<Item = (usize, &CoreProgram)> {
        self.curated
            .iter()
            .map(|c| c.as_ref().ok())
            .chain(self.auto.iter().map(|(_, c)| Some(c)))
            .enumerate()
            .filter_map(|(i, c)| Some((i, c?)))
    }

    // These dependency sets guide proposals only. The grading pass uses
    // authoritative coverage after the object-leg Holds filter.
    pub(crate) fn propose(
        &mut self,
        base: &CoreProgram,
        loaded: &LoadedFlowSpec,
        baseline: &KayoFlowReport,
        edits: &[KayoFlowMutationInput],
        native: &super::NativeBatch,
    ) {
        if native.cache_hit {
            return;
        }
        self.compile(base, loaded);
        if self.runner.is_none() || native.coverage.is_empty() {
            return;
        }
        let _timer = crate::lang::Profile::start("mutation.propose");
        let table = base.digest_table();
        let deps = loaded
            .vectors
            .iter()
            .flat_map(|(_, vs)| vs)
            .filter_map(|v| {
                let (_, coverage) = native.coverage.get(&v.id)?;
                let test = resolve_vector_test(loaded, base, v).ok()?;
                let deps = super::build_dep_set_from_rich(base, &test, &table, coverage);
                Some((v.id.clone(), deps))
            })
            .collect();
        self.hunt(base, loaded, baseline, edits, Some(&deps));
    }

    pub(crate) fn hunt(
        &mut self,
        base: &CoreProgram,
        loaded: &LoadedFlowSpec,
        baseline: &KayoFlowReport,
        edits: &[KayoFlowMutationInput],
        deps: Option<&BTreeMap<String, CaseDepSet>>,
    ) {
        let Some(runner) = &self.runner else { return };
        let _timer = crate::lang::Profile::start("mutation.native");
        let mut tests = BTreeMap::new();
        let rows: BTreeMap<_, _> = baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        for (si, (entry, vs)) in loaded.vectors.iter().enumerate() {
            for (vi, v) in vs.iter().enumerate() {
                if entry.waive.is_none()
                    && rows.get(v.id.as_str()).is_some_and(|r| r.holds)
                    && let Ok(test) = resolve_vector_test(loaded, base, v)
                    && supports_native_request(base, &test)
                {
                    tests.insert((si, vi), test);
                }
            }
        }
        if tests.is_empty() {
            return;
        }
        let programs: Vec<_> = self.programs().collect();
        let timer = crate::lang::Profile::start("mutation.candidates");
        let mut work: Vec<_> = ordered_workers(programs.len(), 8, |slot| {
            let (index, core) = programs[slot];
            let id = runner.id(slot)?;
            let table = deps.and_then(|_| core.digest_table_cached());
            let candidates: Vec<_> = if let Some(edit) = edits.get(index) {
                curated_candidates(edit, loaded, &rows, CompareLeg::CoreEval, deps, core, table)
                    .into_iter()
                    .map(|(_, vi, si)| (si, vi))
                    .collect()
            } else {
                tests
                    .keys()
                    .copied()
                    .filter(|&(si, vi)| {
                        let v = &loaded.vectors[si].1[vi];
                        match (deps.and_then(|d| d.get(&v.id)), table) {
                            (Some(set), Some(t)) => set.is_affected_by_world1(core, t),
                            _ => true,
                        }
                    })
                    .collect()
            };
            candidates
                .iter()
                .all(|k| tests.contains_key(k))
                .then(|| (index, id, candidates.into_iter()))
        })
        .into_iter()
        .flatten()
        .collect();
        drop(timer);
        while !work.is_empty() {
            let chunk = 32usize.div_ceil(work.len()).min(16);
            let active: Vec<_> = work
                .iter_mut()
                .flat_map(|(index, id, cases)| cases.take(chunk).map(move |key| (*index, *id, key)))
                .collect();
            if active.is_empty() {
                break;
            }
            let batch: Vec<_> = active.iter().map(|(_, id, k)| (*id, &tests[k])).collect();
            let results = match runner.batch(base, &batch) {
                Ok(results) => results,
                Err(err) => {
                    eprintln!("schemata batch failed, falling back to CoreEval: {err}");
                    return;
                }
            };
            for ((index, _, (si, vi)), outcome) in active.into_iter().zip(results) {
                if self.killers[index].is_some()
                    || !matches!(
                        outcome,
                        CanonicalOutcome::Finished { .. } | CanonicalOutcome::Refused { .. }
                    )
                {
                    continue;
                }
                let v = &loaded.vectors[si].1[vi];
                let leg = CompareLeg::CoreEval;
                let row = grade_vector_leg_outcomes(
                    v,
                    v.pinned_expect.as_deref(),
                    false,
                    &[leg],
                    &BTreeMap::from([(leg, vec![outcome])]),
                    0,
                );
                let reference = rows[v.id.as_str()];
                if super::mutation_changed(reference, &row, leg) == Ok(true) {
                    self.killers[index] = Some((si, vi));
                }
            }
            work.retain(|(index, _, cases)| self.killers[*index].is_none() && cases.len() > 0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Campaign;
    use crate::lang::flow::*;
    #[test]
    fn mutant_schemata_exact_kill_parity() {
        std::thread::Builder::new()
            .stack_size(128 * 1024 * 1024)
            .spawn(|| {
                for (spec, count, supported) in [("kayo-lang-ir", 31, 30), ("kayo-lang", 89, 89)] {
                    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                        .join("../../semantics")
                        .join(spec);
                    let path = dir.join("hillclimb.toml");
                    let (manifest, loaded, baseline) =
                        run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None)
                            .expect("baseline");
                    assert!(baseline.cases.iter().all(|c| c.holds));
                    let base = check_and_elaborate(&loaded.base_program).expect("base");
                    let coverage = collect_flow_spec_coverage(&base, &loaded);
                    let deps = Some(&coverage.case_dep_sets);
                    let edits = load_mutations_toml(
                        &dir.join("MUTATIONS.toml"),
                        &resolve_spec_root_dir(&path, &manifest),
                    )
                    .expect("catalog");
                    let auto = generate_auto(&base, &loaded, 8);
                    assert_eq!((edits.len(), auto.len()), (count, 8));
                    let mut campaign = Campaign::prepare(
                        Some(&base),
                        &loaded,
                        &edits,
                        manifest.oracle.jobs.unwrap_or(1),
                        auto,
                    );
                    let grade = |c: &Campaign, optimized: bool| {
                        (
                            grade_curated(
                                &manifest,
                                &loaded,
                                &baseline,
                                &edits,
                                CompareLeg::CoreEval,
                                false,
                                None,
                                if optimized { deps } else { None },
                                None,
                                None,
                                c,
                            )
                            .entries,
                            grade_auto(&loaded, &baseline, optimized.then_some(&coverage), c, None),
                        )
                    };
                    let expected = grade(&campaign, false);
                    assert_eq!(expected.0.len(), count);
                    assert!(expected.0.iter().all(|entry| entry.holds
                        && matches!(entry.status.as_str(), "killed" | "static_refused")));
                    assert_eq!((expected.1.killed, expected.1.total), (8, 8));
                    campaign.hunt(&base, &loaded, &baseline, &edits, deps);
                    let native_ids: Vec<_> = campaign
                        .killers
                        .iter()
                        .map(|k| k.map(|(s, v)| &loaded.vectors[s].1[v].id))
                        .collect();
                    assert_eq!(native_ids.iter().flatten().count(), supported + 8);
                    for (entry, native) in expected.0.iter().zip(&native_ids) {
                        assert_eq!(entry.killer_case.as_ref(), *native, "{spec} {}", entry.id);
                        assert_eq!(entry.status == "static_refused", native.is_none());
                    }
                    for ((tag, _), native) in campaign.auto.iter().zip(&native_ids[count..]) {
                        let pos = expected
                            .1
                            .killed_tags
                            .iter()
                            .position(|k| k.ends_with(&format!("::{tag}")))
                            .expect("killed mutant");
                        assert_eq!(expected.1.killed_by[pos].as_ref(), *native, "{spec} {tag}");
                    }
                    assert_eq!(expected, grade(&campaign, true));
                }
            })
            .expect("spawn")
            .join()
            .expect("parity");
    }
}

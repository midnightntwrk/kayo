//! Native workers propose the first killer. `CoreEval` independently verifies it before
//! recording a kill or witness, and scans the cone if no proposed kill checks out.
use super::{
    BTreeMap, CanonicalOutcome, CaseDepSet, CompareLeg, CoreProgram, KayoFlowMutationInput,
    KayoFlowReport, LangError, LoadedFlowSpec, check_and_elaborate, curated_candidates,
    grade_vector_leg_outcomes, load_spec_and_hooks, resolve_vector_test,
};
use crate::lang::compare::ordered_workers;
use crate::lang::compare::{MutantSchemata, supports_native_request};

const KILL_MATRIX_BUDGET: usize = 1024;

pub(crate) struct Campaign {
    runner: Option<MutantSchemata>,
    compile_attempted: bool,
    pub(crate) hunted: bool,
    pub(crate) hunt_succeeded: bool,
    pub(super) curated: Vec<Result<CoreProgram, LangError>>,
    pub(super) auto: Vec<(String, CoreProgram)>,
    pub(super) killers: Vec<Option<(usize, usize)>>,
    pub(super) all_killers: Vec<Vec<(usize, usize)>>,
    /// `true` iff every in-cone candidate for mutant `i` was evaluated during `hunt()`, making
    /// `all_killers[i]` the exact complete kill set `K(i)` across the corpus.
    pub(super) matrix_complete: Vec<bool>,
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
            compile_attempted: false,
            hunted: false,
            hunt_succeeded: false,
            curated,
            auto,
            killers: vec![None; count],
            all_killers: vec![Vec::new(); count],
            matrix_complete: vec![false; count],
        };
        if let Some(core) = base {
            campaign.compile(core, loaded);
        }
        campaign
    }

    pub(crate) fn compile_if_needed(&mut self, core: &CoreProgram, loaded: &LoadedFlowSpec) {
        if !self.compile_attempted && self.runner.is_none() {
            self.compile(core, loaded);
        }
    }

    fn campaign_digest(&self) -> kayo_cas_core::ContentDigest {
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-flow:schemata-campaign:v2\0");
        h.update(&(self.curated.len() as u64).to_le_bytes());
        for (idx, core) in self.programs() {
            h.update(&(idx as u64).to_le_bytes());
            h.update(core.digest_table().world1_digest.as_bytes());
            h.update(crate::lang::core_hash::canon_world2_digest(core).as_bytes());
        }
        kayo_cas_core::ContentDigest::from_bytes(*h.finalize().as_bytes())
    }

    fn hunt_receipt_key(
        &self,
        toolchain: &crate::lang::cache::ToolchainId,
        baseline_world1: kayo_cas_core::ContentDigest,
        corpus_digest: kayo_cas_core::ContentDigest,
    ) -> crate::lang::cache::CacheKey {
        crate::lang::cache::SchemataHuntReceiptKey {
            baseline_world1,
            corpus_digest,
            campaign_digest: self.campaign_digest(),
            matrix_budget: KILL_MATRIX_BUDGET as u64,
        }
        .to_cache_key(toolchain.clone())
    }

    /// Returns `true` when this `(baseline_world1, corpus_digest, campaign)` has not yet been
    /// hunted with `MutantSchemata` (e.g. first mutation run after a cached `--no-mutations`
    /// baseline or after an earlier non-schemata run). Once a hunt receipt is persisted in CAS,
    /// warm runs return `false` even for budget-capped, surviving, or non-native-cone mutants!
    pub(crate) fn needs_matrix_hunt(
        &self,
        cache: &dyn crate::lang::cache::ArtifactCache,
        toolchain: &crate::lang::cache::ToolchainId,
        baseline_world1: kayo_cas_core::ContentDigest,
        corpus_digest: kayo_cas_core::ContentDigest,
    ) -> bool {
        if self.killers.is_empty() {
            return false;
        }
        let key = self.hunt_receipt_key(toolchain, baseline_world1, corpus_digest);
        !matches!(
            cache.get_ref(crate::lang::cache::SchemataHuntReceiptKey::DOMAIN, &key),
            Ok(Some(digest)) if matches!(cache.get_blob(&digest), Ok(Some(_)))
        )
    }

    /// Persists a lightweight CAS hunt receipt after a successful `hunt()` so subsequent warm runs
    /// skip `compile_if_needed` + `hunt()` in O(1) without losing any persisted kill witnesses.
    pub(crate) fn record_hunt_receipt(
        &self,
        cache: &dyn crate::lang::cache::ArtifactCache,
        toolchain: &crate::lang::cache::ToolchainId,
        baseline_world1: kayo_cas_core::ContentDigest,
        corpus_digest: kayo_cas_core::ContentDigest,
    ) {
        if !self.hunt_succeeded || self.killers.is_empty() {
            return;
        }
        let key = self.hunt_receipt_key(toolchain, baseline_world1, corpus_digest);
        let ns = crate::lang::cache::SchemataHuntReceiptKey::DOMAIN;
        let Ok(lease) = cache.acquire_lease(ns) else {
            return;
        };
        if let Ok(digest) = cache.put_blob(
            kayo_cas_core::ArtifactKind::RunArtifact,
            crate::lang::cache::SchemataHuntReceiptKey::SCHEMA,
            &[],
            b"schemata-hunted-v1",
        ) {
            let _ = cache.put_ref(ns, &key, digest);
        }
        drop(lease);
    }

    fn compile(&mut self, core: &CoreProgram, loaded: &LoadedFlowSpec) {
        self.compile_attempted = true;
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
        if native.cache_hit || native.coverage.is_empty() {
            return;
        }
        let rows: BTreeMap<_, _> = baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        let all_holds_covered = loaded
            .vectors
            .iter()
            .filter(|(entry, _)| entry.waive.is_none())
            .flat_map(|(_, vs)| vs)
            .all(|v| {
                !rows.get(v.id.as_str()).is_some_and(|r| r.holds)
                    || native.coverage.contains_key(&v.id)
            });
        if !all_holds_covered {
            // Defer hunting until `spec_flow` has complete `CoreEval` + `Native` `case_dep_sets`
            // so inline/non-request tests outside a mutant's cone don't collapse `all_native`.
            return;
        }
        self.compile(base, loaded);
        if self.runner.is_none() {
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
                let mut deps = super::build_dep_set_from_rich(base, &test, &table, coverage);
                // Widen native-derived dependency sets with static reachability (same invariant as
                // `collect_with_native`) so missing native counters can never cause `hunt()` to
                // prune a CoreEval killer and falsely claim `matrix_complete = true`.
                super::retain_static_dependencies(base, &test, &table, &mut deps);
                Some((v.id.clone(), deps))
            })
            .collect();
        self.hunt(base, loaded, baseline, edits, Some(&deps));
    }

    #[expect(
        clippy::too_many_lines,
        reason = "runs primary schemata hunting loop followed by round-robin secondary kill-matrix pass"
    )]
    pub(crate) fn hunt(
        &mut self,
        base: &CoreProgram,
        loaded: &LoadedFlowSpec,
        baseline: &KayoFlowReport,
        edits: &[KayoFlowMutationInput],
        deps: Option<&BTreeMap<String, CaseDepSet>>,
    ) {
        type MutantWork = (usize, usize, bool, std::vec::IntoIter<(usize, usize)>);

        let Some(runner) = &self.runner else { return };
        self.hunted = true;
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
        let mut all_holds_keys: Vec<(usize, usize)> = Vec::new();
        for (si, (entry, vs)) in loaded.vectors.iter().enumerate() {
            if entry.waive.is_some() {
                continue;
            }
            for (vi, v) in vs.iter().enumerate() {
                if rows.get(v.id.as_str()).is_some_and(|r| r.holds) {
                    all_holds_keys.push((si, vi));
                }
            }
        }
        let timer = crate::lang::Profile::start("mutation.candidates");
        let mut work: Vec<MutantWork> = ordered_workers(programs.len(), 8, |slot| {
            let (index, core) = programs[slot];
            let id = runner.id(slot)?;
            let table = deps.and_then(|_| core.digest_table_cached());
            let candidates: Vec<_> = if let Some(edit) = edits.get(index) {
                curated_candidates(edit, loaded, &rows, CompareLeg::CoreEval, deps, core, table)
                    .into_iter()
                    .map(|(_, vi, si)| (si, vi))
                    .collect()
            } else {
                // Check ALL `Holds` non-waived vectors so `all_native` is `true` iff every in-cone
                // candidate can run natively (while still hunting primary killers on native ones!).
                all_holds_keys
                    .iter()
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
            let all_native = candidates.iter().all(|k| tests.contains_key(k));
            let native_candidates: Vec<_> = candidates
                .into_iter()
                .filter(|k| tests.contains_key(k))
                .collect();
            (!native_candidates.is_empty()).then_some((index, id, all_native, native_candidates))
        })
        .into_iter()
        .flatten()
        .map(|(idx, id, all_native, cs)| (idx, id, all_native, cs.into_iter()))
        .collect();
        let mut remaining_for_matrix: Vec<MutantWork> = Vec::new();
        let mut had_non_decisive = vec![false; self.killers.len()];
        drop(timer);
        while !work.is_empty() {
            let chunk = 32usize.div_ceil(work.len()).min(16);
            let active: Vec<_> = work
                .iter_mut()
                .flat_map(|(index, id, _, cases)| {
                    cases.take(chunk).map(move |key| (*index, *id, key))
                })
                .collect();
            if active.is_empty() {
                break;
            }
            let batch: Vec<_> = active
                .iter()
                .map(|(_, id, k)| (*id, &tests[k], loaded.vectors[k.0].1[k.1].limits))
                .collect();
            let results = match runner.batch(base, &batch) {
                Ok(results) => results,
                Err(err) => {
                    eprintln!("schemata batch failed, falling back to CoreEval: {err}");
                    return;
                }
            };
            for ((index, _, (si, vi)), outcome) in active.into_iter().zip(results) {
                if !matches!(
                    outcome,
                    CanonicalOutcome::Finished { .. } | CanonicalOutcome::Refused { .. }
                ) {
                    had_non_decisive[index] = true;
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
                match super::mutation_changed(reference, &row, leg) {
                    Ok(true) => {
                        if self.killers[index].is_none() {
                            self.killers[index] = Some((si, vi));
                        }
                        if !self.all_killers[index].contains(&(si, vi)) {
                            self.all_killers[index].push((si, vi));
                        }
                    }
                    Ok(false) => {}
                    Err(_) => {
                        had_non_decisive[index] = true;
                    }
                }
            }
            let mut still_alive = Vec::with_capacity(work.len());
            for (index, id, all_native, cases) in work {
                if self.killers[index].is_some() {
                    if cases.len() > 0 {
                        if all_native && !had_non_decisive[index] {
                            remaining_for_matrix.push((index, id, all_native, cases));
                        }
                    } else if all_native && !had_non_decisive[index] {
                        self.matrix_complete[index] = true;
                    }
                } else if cases.len() > 0 {
                    still_alive.push((index, id, all_native, cases));
                }
            }
            work = still_alive;
        }

        // Shortest-cone-first secondary kill-matrix pass over UNCONSUMED in-cone candidates of
        // killed mutants: prioritizes finishing small-cone mutants to exact `matrix_complete = true`
        // AFTER `runner.batch` succeeds with zero non-decisive outcomes.
        remaining_for_matrix.sort_by_key(|(index, _, _, cases)| (cases.len(), *index));
        let mut matrix_pairs: Vec<(usize, usize, (usize, usize))> = Vec::new();
        let mut exhausted_after_batch: Vec<usize> = Vec::new();
        for (index, id, all_native, cases) in &mut remaining_for_matrix {
            if matrix_pairs.len() >= KILL_MATRIX_BUDGET {
                break;
            }
            while matrix_pairs.len() < KILL_MATRIX_BUDGET {
                let Some(key) = cases.next() else {
                    break;
                };
                if !self.all_killers[*index].contains(&key) {
                    matrix_pairs.push((*index, *id, key));
                }
            }
            if *all_native && cases.len() == 0 {
                exhausted_after_batch.push(*index);
            }
        }
        if matrix_pairs.is_empty() {
            for index in exhausted_after_batch {
                if !had_non_decisive[index] {
                    self.matrix_complete[index] = true;
                }
            }
            self.hunt_succeeded = true;
        } else {
            let batch: Vec<_> = matrix_pairs
                .iter()
                .map(|(_, id, k)| (*id, &tests[k], loaded.vectors[k.0].1[k.1].limits))
                .collect();
            if let Ok(results) = runner.batch(base, &batch) {
                for ((index, _, (si, vi)), outcome) in matrix_pairs.into_iter().zip(results) {
                    if !matches!(
                        outcome,
                        CanonicalOutcome::Finished { .. } | CanonicalOutcome::Refused { .. }
                    ) {
                        had_non_decisive[index] = true;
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
                    match super::mutation_changed(reference, &row, leg) {
                        Ok(true) => {
                            if !self.all_killers[index].contains(&(si, vi)) {
                                self.all_killers[index].push((si, vi));
                            }
                        }
                        Ok(false) => {}
                        Err(_) => {
                            had_non_decisive[index] = true;
                        }
                    }
                }
                for index in exhausted_after_batch {
                    if !had_non_decisive[index] {
                        self.matrix_complete[index] = true;
                    }
                }
                self.hunt_succeeded = true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Campaign;
    use crate::lang::flow::*;
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies schemata kill parity across kayo-lang-ir and kayo-lang specs"
    )]
    fn mutant_schemata_exact_kill_parity() {
        std::thread::Builder::new()
            .stack_size(128 * 1024 * 1024)
            .spawn(|| {
                for (spec, count, supported) in [("kayo-lang-ir", 33, 33), ("kayo-lang", 118, 118)] {
                    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                        .join("../../semantics")
                        .join(spec);
                    let path = dir.join("hillclimb.toml");
                    let (manifest, loaded, baseline) =
                        run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None)
                            .expect("baseline");
                    let failing: Vec<_> = baseline
                        .cases
                        .iter()
                        .filter(|c| !c.holds)
                        .map(|c| (&c.id, &c.detail))
                        .collect();
                    assert!(failing.is_empty(), "{spec} baseline does not hold: {failing:?}");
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
                    let bad: Vec<_> = expected
                        .0
                        .iter()
                        .filter(|entry| {
                            !(entry.holds
                                && matches!(entry.status.as_str(), "killed" | "static_refused"))
                        })
                        .map(|e| (e.id.as_str(), e.status.as_str(), e.holds, e.detail.as_deref()))
                        .collect();
                    assert!(
                        bad.is_empty(),
                        "{spec} unexpected curated mutant statuses: {bad:?}"
                    );
                    assert_eq!(
                        (expected.1.killed, expected.1.total),
                        (8, 8),
                        "{spec} survived: {:?}",
                        expected.1.survived
                    );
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
                    let got = grade(&campaign, true);
                    assert_eq!(expected.0.len(), got.0.len());
                    for (exp, act) in expected.0.iter().zip(&got.0) {
                        assert_eq!(exp.id, act.id);
                        assert_eq!(exp.status, act.status);
                        assert_eq!(exp.holds, act.holds);
                        assert_eq!(exp.killer_case, act.killer_case);
                        assert_eq!(exp.detail, act.detail);
                        if let Some(k) = &exp.killer_case {
                            assert!(
                                act.killer_cases.contains(k),
                                "kill matrix for {} must include primary killer {k}",
                                exp.id
                            );
                        }
                    }
                    assert_eq!(expected.1.total, got.1.total);
                    assert_eq!(expected.1.killed, got.1.killed);
                    assert_eq!(expected.1.killed_tags, got.1.killed_tags);
                    assert_eq!(expected.1.killed_by, got.1.killed_by);
                    assert_eq!(expected.1.survived, got.1.survived);
                    assert_eq!(expected.1.inconclusive, got.1.inconclusive);
                    for (tag, k_opt) in expected.1.killed_tags.iter().zip(&expected.1.killed_by) {
                        if let Some(k) = k_opt {
                            assert!(
                                got.1
                                    .killed_by_all
                                    .get(tag)
                                    .is_some_and(|ks| ks.contains(k)),
                                "kill matrix for {tag} must include primary killer {k}"
                            );
                        }
                    }
                }
            })
            .expect("spawn")
            .join()
            .expect("parity");
    }
}

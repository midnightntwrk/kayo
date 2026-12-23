//! Native workers propose the first killer. `CoreEval` independently verifies it before
//! recording a kill or witness, and scans the cone if no proposed kill checks out.
//!
//! A campaign retains digests, changed declarations and edits, never a mutant's `CoreProgram`:
//! each worker elaborates one mutant, extracts what it needs, and drops the program.
use super::{
    BTreeMap, CandidateGuide, CanonicalOutcome, CasePins, CompareLeg, CoreProgram,
    KayoFlowMutationInput, KayoFlowReport, LangError, LoadedFlowSpec, curated_candidates,
    elaborate_mutant, generate_auto, grade_vector_leg_outcomes, kills_on, resolve_vector_test,
};
use crate::lang::cache::{ArtifactCache, CuratedMutantCacheKey, ToolchainId};
use crate::lang::compare::ordered_workers;
use crate::lang::compare::{
    LoweredMutant, MutantSchemata, SchemataBuilder, supports_native_request,
};
use crate::lang::depset::{CuratedMutantCacheEntry, CuratedMutantRecord, MutantFingerprint};
use crate::lang::hillclimb::MutantRecipe;
use kayo_cas_core::ContentDigest;
use std::sync::atomic::{AtomicUsize, Ordering};

const KILL_MATRIX_BUDGET: usize = 1024;

/// Upper bound on concurrently elaborated mutants, whatever `[[subject]] jobs` requests.
const MAX_LIVE_MUTANTS: usize = 8;

pub(super) fn mutant_jobs(jobs: usize) -> usize {
    jobs.clamp(1, MAX_LIVE_MUTANTS)
}

/// CAS context under which curated outcomes are reused and recorded.
#[derive(Clone, Copy)]
pub(crate) struct CuratedEntries<'a> {
    pub cache: &'a dyn ArtifactCache,
    pub toolchain: &'a ToolchainId,
    pub baseline: &'a KayoFlowReport,
    pub baseline_world1: ContentDigest,
    pub corpus_digest: ContentDigest,
    pub leg: CompareLeg,
    /// `false` under `--paranoid`: every mutant is re-verified on `CoreEval`.
    pub reuse: bool,
}

impl CuratedEntries<'_> {
    const fn key(&self, sources_digest: ContentDigest) -> CuratedMutantCacheKey<'static> {
        CuratedMutantCacheKey {
            sources_digest,
            baseline_world1: self.baseline_world1,
            corpus_digest: self.corpus_digest,
            leg: self.leg.as_str(),
        }
    }

    fn lookup(&self, sources_digest: ContentDigest) -> Option<CuratedMutantRecord> {
        if !self.reuse {
            return None;
        }
        CuratedMutantRecord::lookup(self.cache, self.toolchain, &self.key(sources_digest))
            .inspect_err(|err| eprintln!("curated mutant lookup failed, regrading: {err}"))
            .ok()?
            .filter(|record| self.is_reusable(record))
    }

    fn is_reusable(&self, record: &CuratedMutantRecord) -> bool {
        let CuratedMutantCacheEntry::Killed { witness, .. } = &record.entry else {
            return true;
        };
        // An incomplete matrix that was never hunted is regraded so that hunting can complete it.
        (record.hunt_settled || witness.kill_matrix_complete)
            && self
                .baseline
                .cases
                .iter()
                .any(|c| c.id == witness.killer_case_id && c.holds && !c.waived)
    }
}

pub(super) enum CuratedMutant {
    /// Graded by an earlier run; never elaborated by this one.
    Cached(Box<CuratedMutantRecord>),
    Unbuilt(LangError),
    Viable(MutantFingerprint),
}

enum AutoProgram {
    Recipe(MutantRecipe),
    #[cfg(test)]
    Sealed(Box<CoreProgram>),
}

pub(super) struct AutoMutant {
    pub(super) tag: String,
    pub(super) fingerprint: MutantFingerprint,
    program: AutoProgram,
}

enum Schemata<'a> {
    Unrequested,
    Building(Box<SchemataBuilder<'a>>),
    Ready(MutantSchemata),
    Unavailable,
}

impl<'a> Schemata<'a> {
    fn builder(&self) -> Option<&SchemataBuilder<'a>> {
        match self {
            Self::Building(builder) => Some(builder),
            Self::Unrequested | Self::Ready(_) | Self::Unavailable => None,
        }
    }
}

pub(crate) struct Campaign<'a> {
    base: &'a CoreProgram,
    entries: Option<CuratedEntries<'a>>,
    source_digests: Vec<Option<ContentDigest>>,
    schemata: Schemata<'a>,
    pub(crate) hunted: bool,
    pub(crate) hunt_succeeded: bool,
    /// Hunting this campaign again cannot improve any kill matrix.
    hunt_settled: bool,
    elaborations: AtomicUsize,
    pub(super) curated: Vec<CuratedMutant>,
    pub(super) auto: Vec<AutoMutant>,
    pub(super) killers: Vec<Option<(usize, usize)>>,
    pub(super) all_killers: Vec<Vec<(usize, usize)>>,
    /// `true` iff every in-cone candidate for mutant `i` was evaluated during `hunt()`, making
    /// `all_killers[i]` the exact complete kill set `K(i)` across the corpus.
    pub(super) matrix_complete: Vec<bool>,
}

fn lower(builder: Option<&SchemataBuilder<'_>>, program: &CoreProgram) -> Option<LoweredMutant> {
    builder?
        .lower(program)
        .inspect_err(|err| eprintln!("mutant has no native schema, using CoreEval: {err}"))
        .ok()
}

impl<'a> Campaign<'a> {
    /// Resolves each curated mutant from CAS by source digest, and elaborates only the misses.
    pub(crate) fn prepare(
        base: &'a CoreProgram,
        loaded: &LoadedFlowSpec,
        edits: &[KayoFlowMutationInput],
        jobs: usize,
        entries: Option<CuratedEntries<'a>>,
    ) -> Self {
        let sources = entries
            .filter(|_| !edits.is_empty())
            .and_then(|_| loaded.module_sources());
        let source_digests: Vec<_> = edits
            .iter()
            .map(|edit| sources.map(|s| s.digest(&edit.overrides)))
            .collect();
        let mut campaign = Self {
            base,
            entries,
            schemata: Schemata::Unrequested,
            hunted: false,
            hunt_succeeded: false,
            hunt_settled: false,
            elaborations: AtomicUsize::new(0),
            curated: Vec::with_capacity(edits.len()),
            auto: Vec::new(),
            killers: vec![None; edits.len()],
            all_killers: vec![Vec::new(); edits.len()],
            matrix_complete: vec![false; edits.len()],
            source_digests,
        };
        let cached: Vec<Option<CuratedMutantRecord>> = campaign
            .source_digests
            .iter()
            .map(|digest| entries?.lookup((*digest)?))
            .collect();
        if cached.iter().any(Option::is_none) {
            campaign.request_builder(loaded);
        }
        let resolved = ordered_workers(edits.len(), mutant_jobs(jobs), |i| {
            if let Some(record) = &cached[i] {
                return (CuratedMutant::Cached(Box::new(record.clone())), None);
            }
            match campaign.elaborate_curated(loaded, &edits[i]) {
                Ok(program) => (
                    CuratedMutant::Viable(MutantFingerprint::from_program(&program)),
                    lower(campaign.schemata.builder(), &program),
                ),
                Err(err) => (CuratedMutant::Unbuilt(err), None),
            }
        });
        for (index, (mutant, lowered)) in resolved.into_iter().enumerate() {
            campaign.curated.push(mutant);
            campaign.push_lowered(index, lowered);
        }
        campaign
    }

    /// Generates up to `cap` automatic mutants, retaining each as a re-applicable edit.
    pub(crate) fn add_auto(&mut self, loaded: &LoadedFlowSpec, cap: usize) {
        if cap == 0 {
            return;
        }
        self.request_builder(loaded);
        let builder = self.schemata.builder();
        let generated = generate_auto(self.base, loaded, cap, &|program| {
            (
                MutantFingerprint::from_program(&program),
                lower(builder, &program),
            )
        });
        for (tag, (recipe, (fingerprint, lowered))) in generated {
            self.push_auto(tag, AutoProgram::Recipe(recipe), fingerprint, lowered);
        }
    }

    #[cfg(test)]
    pub(super) fn add_sealed(&mut self, loaded: &LoadedFlowSpec, tag: &str, program: CoreProgram) {
        self.request_builder(loaded);
        let fingerprint = MutantFingerprint::from_program(&program);
        let lowered = lower(self.schemata.builder(), &program);
        let program = AutoProgram::Sealed(Box::new(program));
        self.push_auto(tag.to_owned(), program, fingerprint, lowered);
    }

    fn push_auto(
        &mut self,
        tag: String,
        program: AutoProgram,
        fingerprint: MutantFingerprint,
        lowered: Option<LoweredMutant>,
    ) {
        let index = self.killers.len();
        self.auto.push(AutoMutant {
            tag,
            fingerprint,
            program,
        });
        self.killers.push(None);
        self.all_killers.push(Vec::new());
        self.matrix_complete.push(false);
        self.push_lowered(index, lowered);
    }

    fn push_lowered(&mut self, index: usize, lowered: Option<LoweredMutant>) {
        if let (Schemata::Building(builder), Some(lowered)) = (&mut self.schemata, lowered) {
            builder.push_lowered(index, lowered);
        }
    }

    fn request_builder(&mut self, loaded: &LoadedFlowSpec) {
        if !matches!(self.schemata, Schemata::Unrequested) {
            return;
        }
        self.schemata = Schemata::Unavailable;
        let base = self.base;
        let applies = loaded.wasm_hooks.is_empty()
            && loaded.vectors.iter().flat_map(|(_, vs)| vs).any(|v| {
                resolve_vector_test(loaded, base, v)
                    .is_ok_and(|test| supports_native_request(base, &test))
            });
        if !applies {
            self.hunt_settled = true;
            return;
        }
        match SchemataBuilder::new(base) {
            Ok(builder) => self.schemata = Schemata::Building(Box::new(builder)),
            Err(err) => eprintln!("schemata lowering failed, falling back to CoreEval: {err}"),
        }
    }

    /// Elaborates curated mutant `edit`; the caller drops the program before taking another.
    pub(super) fn elaborate_curated(
        &self,
        loaded: &LoadedFlowSpec,
        edit: &KayoFlowMutationInput,
    ) -> Result<CoreProgram, LangError> {
        self.elaborations.fetch_add(1, Ordering::Relaxed);
        elaborate_mutant(loaded, &edit.overrides)
    }

    pub(super) fn elaborate_auto(&self, index: usize) -> Result<CoreProgram, LangError> {
        match &self.auto[index].program {
            AutoProgram::Recipe(recipe) => recipe.apply(self.base),
            #[cfg(test)]
            AutoProgram::Sealed(program) => Ok((**program).clone()),
        }
    }

    #[cfg(test)]
    pub(super) fn curated_elaborations(&self) -> usize {
        self.elaborations.load(Ordering::Relaxed)
    }

    /// Persists the outcome of curated mutant `index` for reuse by source digest.
    pub(super) fn record_curated(
        &self,
        index: usize,
        loaded: &LoadedFlowSpec,
        edit: &KayoFlowMutationInput,
        mutant_worlds: Option<(ContentDigest, ContentDigest)>,
        entry: CuratedMutantCacheEntry,
    ) {
        let (Some(entries), Some(digest)) = (self.entries, self.source_digests[index]) else {
            return;
        };
        // A live hook can exhaust limits shared with concurrent calls, and a tool error can be
        // transient. Neither is a function of the key.
        let reproducible = match &entry {
            CuratedMutantCacheEntry::BudgetExceeded { .. } => loaded.wasm_hooks.is_empty(),
            CuratedMutantCacheEntry::Inconclusive { status, .. } => {
                status == "incomplete" && loaded.wasm_hooks.is_empty()
            }
            _ => true,
        };
        if !reproducible
            || !loaded
                .module_sources()
                .is_some_and(|sources| sources.covers(&edit.overrides))
        {
            return;
        }
        let record = CuratedMutantRecord {
            mutant_worlds,
            hunt_settled: self.hunt_settled,
            entry,
        };
        if let Err(err) = record.store(entries.cache, entries.toolchain, &entries.key(digest)) {
            eprintln!("curated mutant cache write failed: {err}");
        }
    }

    fn campaign_digest(&self) -> ContentDigest {
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-flow:schemata-campaign:v2\0");
        h.update(&(self.curated.len() as u64).to_le_bytes());
        let of = |fp: &MutantFingerprint| (fp.world1_digest, fp.world2_digest);
        let digests = self
            .curated
            .iter()
            .map(|mutant| match mutant {
                CuratedMutant::Cached(record) => record.mutant_worlds,
                CuratedMutant::Unbuilt(_) => None,
                CuratedMutant::Viable(fp) => Some(of(fp)),
            })
            .chain(self.auto.iter().map(|auto| Some(of(&auto.fingerprint))));
        for (idx, worlds) in digests.enumerate() {
            let Some((first, second)) = worlds else {
                continue;
            };
            h.update(&(idx as u64).to_le_bytes());
            h.update(first.as_bytes());
            h.update(second.as_bytes());
        }
        ContentDigest::from_bytes(*h.finalize().as_bytes())
    }

    fn hunt_receipt_key(
        &self,
        toolchain: &ToolchainId,
        baseline_world1: ContentDigest,
        corpus_digest: ContentDigest,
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
        &mut self,
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        baseline_world1: ContentDigest,
        corpus_digest: ContentDigest,
    ) -> bool {
        if self.hunt_targets().next().is_none() {
            return false;
        }
        let key = self.hunt_receipt_key(toolchain, baseline_world1, corpus_digest);
        let hunted = matches!(
            cache.get_ref(crate::lang::cache::SchemataHuntReceiptKey::DOMAIN, &key),
            Ok(Some(digest)) if matches!(cache.get_blob(&digest), Ok(Some(_)))
        );
        self.hunt_settled |= hunted;
        !hunted
    }

    /// Persists a lightweight CAS hunt receipt after a successful `hunt()` so subsequent warm runs
    /// skip `compile_if_needed` + `hunt()` in O(1) without losing any persisted kill witnesses.
    pub(crate) fn record_hunt_receipt(
        &self,
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        baseline_world1: ContentDigest,
        corpus_digest: ContentDigest,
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

    /// Compiles the lowered mutants once; the runner stays absent when none can run natively.
    fn compile(&mut self) {
        let builder = match std::mem::replace(&mut self.schemata, Schemata::Unavailable) {
            Schemata::Building(builder) => builder,
            other => {
                self.schemata = other;
                return;
            }
        };
        let _timer = crate::lang::Profile::start("mutation.compile");
        match builder.finish() {
            Ok(Some(runner)) => self.schemata = Schemata::Ready(runner),
            Ok(None) => self.hunt_settled = true,
            Err(e) => eprintln!("schemata compilation failed, falling back to CoreEval: {e}"),
        }
    }

    /// Mutants without a reused outcome, by campaign index.
    fn hunt_targets(&self) -> impl Iterator<Item = (usize, &MutantFingerprint)> {
        self.curated
            .iter()
            .map(|mutant| match mutant {
                CuratedMutant::Viable(fp) => Some(fp),
                CuratedMutant::Cached(_) | CuratedMutant::Unbuilt(_) => None,
            })
            .chain(self.auto.iter().map(|auto| Some(&auto.fingerprint)))
            .enumerate()
            .filter_map(|(i, fp)| Some((i, fp?)))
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
            .filter(|(entry, _)| entry.grades_mutants())
            .flat_map(|(_, vs)| vs)
            .all(|v| {
                !rows.get(v.id.as_str()).is_some_and(|r| kills_on(r, CompareLeg::CoreEval))
                    || native.coverage.contains_key(&v.id)
            });
        if !all_holds_covered {
            // Defer hunting until `spec_flow` has complete `CoreEval` + `Native` `case_dep_sets`
            // so inline/non-request tests outside a mutant's cone don't collapse `all_native`.
            return;
        }
        self.compile();
        if !matches!(self.schemata, Schemata::Ready(_)) {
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
        let guide = CandidateGuide::new(loaded, Some(&deps));
        self.hunt(base, loaded, baseline, edits, &guide);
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
        guide: &CandidateGuide<'_>,
    ) {
        type MutantWork = (usize, usize, bool, std::vec::IntoIter<(usize, usize)>);

        self.compile();
        let Schemata::Ready(runner) = &self.schemata else {
            return;
        };
        self.hunted = true;
        let _timer = crate::lang::Profile::start("mutation.native");
        let mut tests = BTreeMap::new();
        let rows: BTreeMap<_, _> = baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        for (si, (entry, vs)) in loaded.vectors.iter().enumerate() {
            for (vi, v) in vs.iter().enumerate() {
                if entry.grades_mutants()
                    && rows
                        .get(v.id.as_str())
                        .is_some_and(|r| kills_on(r, CompareLeg::CoreEval))
                    && let Ok(test) = resolve_vector_test(loaded, base, v)
                    && supports_native_request(base, &test)
                {
                    tests.insert((si, vi), test);
                }
            }
        }
        if tests.is_empty() {
            self.hunt_settled = true;
            return;
        }
        let targets: Vec<_> = self.hunt_targets().collect();
        let mut all_holds_keys: Vec<(usize, usize)> = Vec::new();
        for (si, (entry, vs)) in loaded.vectors.iter().enumerate() {
            if !entry.grades_mutants() {
                continue;
            }
            for (vi, v) in vs.iter().enumerate() {
                if rows
                    .get(v.id.as_str())
                    .is_some_and(|r| kills_on(r, CompareLeg::CoreEval))
                {
                    all_holds_keys.push((si, vi));
                }
            }
        }
        let timer = crate::lang::Profile::start("mutation.candidates");
        let mut work: Vec<MutantWork> = ordered_workers(targets.len(), 8, |slot| {
            let (index, fingerprint) = targets[slot];
            let id = runner.id(index)?;
            let candidates: Vec<_> = if let Some(edit) = edits.get(index) {
                curated_candidates(edit, loaded, &rows, CompareLeg::CoreEval, guide, fingerprint)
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
                        guide.deps.and_then(|d| d.get(&v.id))
                            .is_none_or(|set| set.is_affected_by_fingerprint(fingerprint))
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
                    CasePins::default(),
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
            self.hunt_settled = true;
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
                        CasePins::default(),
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
                self.hunt_settled = true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AutoMutant, Campaign};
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
                for (spec, count, supported) in [("kayo-lang-ir", 33, 33), ("kayo-lang", 118, 118)]
                {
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
                    let guide = CandidateGuide::new(&loaded, Some(&coverage.case_dep_sets));
                    let unpruned = CandidateGuide {
                        deps: None,
                        spanning: guide.spanning.clone(),
                    };
                    let edits = load_mutations_toml(
                        &dir.join("MUTATIONS.toml"),
                        &resolve_spec_root_dir(&path, &manifest),
                    )
                    .expect("catalog");
                    let mut campaign = Campaign::prepare(
                        &base,
                        &loaded,
                        &edits,
                        manifest.worker_jobs().unwrap_or(1),
                        None,
                    );
                    campaign.add_auto(&loaded, 8);
                    assert_eq!((edits.len(), campaign.auto.len()), (count, 8));
                    let grade = |c: &Campaign<'_>, optimized: bool| {
                        (
                            grade_curated(
                                &manifest,
                                &loaded,
                                &baseline,
                                &edits,
                                CompareLeg::CoreEval,
                                false,
                                None,
                                if optimized { &guide } else { &unpruned },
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
                    campaign.hunt(&base, &loaded, &baseline, &edits, &guide);
                    let native_ids: Vec<_> = campaign
                        .killers
                        .iter()
                        .map(|k| k.map(|(s, v)| &loaded.vectors[s].1[v].id))
                        .collect();
                    assert_eq!(
                        native_ids.iter().flatten().count(),
                        supported + expected.1.killed
                    );
                    for (entry, native) in expected.0.iter().zip(&native_ids) {
                        assert_eq!(entry.killer_case.as_ref(), *native, "{spec} {}", entry.id);
                        assert_eq!(entry.status == "static_refused", native.is_none());
                    }
                    for (AutoMutant { tag, .. }, native) in
                        campaign.auto.iter().zip(&native_ids[count..])
                    {
                        let killer = expected
                            .1
                            .killed_tags
                            .iter()
                            .position(|k| k.ends_with(&format!("::{tag}")))
                            .and_then(|pos| expected.1.killed_by[pos].as_ref());
                        assert_eq!(killer, *native, "{spec} {tag}");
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
                    assert_eq!(
                        (expected.1.killed, expected.1.total),
                        (8, 8),
                        "{spec} survived: {:?}",
                        expected.1.survived
                    );
                }
            })
            .expect("spawn")
            .join()
            .expect("parity");
    }
}

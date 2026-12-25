//! Native workers propose the first killer. `CoreEval` independently verifies it before
//! recording a kill or witness, and scans the cone if no proposed kill checks out.
//!
//! A campaign retains digests, changed declarations and edits, never a mutant's `CoreProgram`:
//! each worker elaborates one mutant, extracts what it needs, and drops the program.
use super::{
    BTreeMap, CandidateGuide, CanonicalOutcome, CasePins, CompareLeg, CoreProgram,
    KayoFlowMutationInput, KayoFlowReport, LangError, LoadedFlowSpec, Unjudged, curated_candidates,
    elaborate_mutant, generate_auto, grade_vector_leg_outcomes, kills_on, resolve_vector_test,
};
use crate::lang::cache::{ArtifactCache, CuratedMutantCacheKey, ToolchainId};
use crate::lang::compare::ordered_workers;
use crate::lang::compare::{
    LoweredMutant, MutantSchemata, SchemataBuilder, supports_native_request,
};
use crate::lang::depset::{CuratedMutantCacheEntry, CuratedMutantRecord, MutantFingerprint};
use crate::lang::hillclimb::{MutantCheck, MutantRecipe};
use kayo_cas_core::ContentDigest;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

const KILL_MATRIX_BUDGET: usize = 1024;

/// Upper bound on concurrent native probes; the runner keeps one worker process per probe.
const MAX_PROBES: usize = 8;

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
    pub(super) base: &'a CoreProgram,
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

/// Verdict of one native `(mutant, case)` probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Probe {
    Kills,
    Agrees,
    /// The probe did not complete, so it neither kills nor completes a kill matrix.
    Undecided,
}

/// Unprobed cases of a campaign, handed out round-robin over the mutants that no case has killed.
struct ProbeQueue<'a> {
    cases: &'a [usize],
    live: VecDeque<usize>,
    issued: Vec<usize>,
    killed: Vec<bool>,
}

impl<'a> ProbeQueue<'a> {
    fn new(cases: &'a [usize]) -> Self {
        Self {
            cases,
            live: (0..cases.len()).filter(|&slot| cases[slot] > 0).collect(),
            issued: vec![0; cases.len()],
            killed: vec![false; cases.len()],
        }
    }

    fn take(&mut self) -> Option<(usize, usize)> {
        while let Some(slot) = self.live.pop_front() {
            if self.killed[slot] {
                continue;
            }
            let case = self.issued[slot];
            self.issued[slot] += 1;
            if self.issued[slot] < self.cases[slot] {
                self.live.push_back(slot);
            }
            return Some((slot, case));
        }
        None
    }
}

/// Probes the cases of each mutant in order until one kills it; `cases[slot]` counts the cases of
/// mutant `slot`.
///
/// A free worker takes the next probe at once, so a slow case delays no other probe. Each row is
/// the contiguous prefix of verdicts that ran. It always reaches the first killing case in case
/// order, and only the length of its tail after that case depends on timing.
///
/// # Errors
/// Returns the first probe error in worker order; the remaining probes are abandoned.
fn steal_probes(
    jobs: usize,
    cases: &[usize],
    probe: impl Fn(usize, usize) -> Result<Probe, String> + Sync,
) -> Result<Vec<Vec<Probe>>, String> {
    let queue = Mutex::new(ProbeQueue::new(cases));
    let lock = || queue.lock().unwrap_or_else(PoisonError::into_inner);
    let jobs = jobs.min(cases.iter().sum());
    let done = ordered_workers(jobs, jobs, |_| {
        let mut done = Vec::new();
        loop {
            let Some((slot, case)) = lock().take() else {
                return Ok(done);
            };
            match probe(slot, case) {
                Ok(verdict) => {
                    if verdict == Probe::Kills {
                        lock().killed[slot] = true;
                    }
                    done.push((slot, case, verdict));
                }
                Err(err) => {
                    lock().live.clear();
                    return Err(err);
                }
            }
        }
    });
    let mut done: Vec<_> = done
        .into_iter()
        .collect::<Result<Vec<_>, String>>()?
        .into_iter()
        .flatten()
        .collect();
    done.sort_unstable_by_key(|&(slot, case, _)| (slot, case));
    let mut rows = vec![Vec::new(); cases.len()];
    for (slot, _, verdict) in done {
        rows[slot].push(verdict);
    }
    Ok(rows)
}

/// Native candidates of one mutant, in canonical killer order.
struct MutantWork {
    /// Campaign index.
    index: usize,
    /// Dispatch ID in the compiled runner.
    id: usize,
    /// Whether every in-cone case is a native candidate, so probing them all decides `K(i)`.
    all_native: bool,
    cases: Vec<(usize, usize)>,
}

/// Cases of a killed mutant after its first killer, still to be probed for its kill matrix.
struct MatrixRow {
    slot: usize,
    next: usize,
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

    /// What [`Self::elaborate_auto`] checks about mutant `index`.
    pub(super) fn auto_check(&self, index: usize) -> MutantCheck {
        match &self.auto[index].program {
            AutoProgram::Recipe(recipe) => recipe.check(),
            #[cfg(test)]
            AutoProgram::Sealed(_) => MutantCheck::Elaborated,
        }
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
        // transient. Neither is a function of the key. A soundness fault is a defect of Kayo.
        let reproducible = match &entry {
            CuratedMutantCacheEntry::BudgetExceeded { .. } => loaded.wasm_hooks.is_empty(),
            CuratedMutantCacheEntry::Inconclusive { status, .. } => {
                status == "incomplete" && loaded.wasm_hooks.is_empty()
            }
            CuratedMutantCacheEntry::SoundnessFault(_) => false,
            CuratedMutantCacheEntry::Killed { .. }
            | CuratedMutantCacheEntry::StaticRefused { .. }
            | CuratedMutantCacheEntry::NonViable { .. }
            | CuratedMutantCacheEntry::Survived => true,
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

    /// Whether outcomes of earlier runs may stand in for a search; `false` under `--paranoid`.
    pub(super) fn reuses_entries(&self) -> bool {
        self.entries.is_none_or(|entries| entries.reuse)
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

    pub(crate) fn hunt(
        &mut self,
        base: &CoreProgram,
        loaded: &LoadedFlowSpec,
        baseline: &KayoFlowReport,
        edits: &[KayoFlowMutationInput],
        guide: &CandidateGuide<'_>,
    ) {
        let jobs = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(MAX_PROBES);
        self.hunt_with_jobs(base, loaded, baseline, edits, guide, jobs);
    }

    /// Finds the first native killer of each mutant in candidate order, then completes the kill
    /// matrices of the killed mutants within [`KILL_MATRIX_BUDGET`]. The result does not depend on
    /// `jobs` or on the order in which probes finish.
    #[expect(
        clippy::too_many_lines,
        reason = "first-killer search followed by the kill matrix pass over the same probes"
    )]
    fn hunt_with_jobs(
        &mut self,
        base: &CoreProgram,
        loaded: &LoadedFlowSpec,
        baseline: &KayoFlowReport,
        edits: &[KayoFlowMutationInput],
        guide: &CandidateGuide<'_>,
        jobs: usize,
    ) {
        self.compile();
        let Schemata::Ready(runner) = &self.schemata else {
            return;
        };
        self.hunted = true;
        let _timer = crate::lang::Profile::start("mutation.native");
        let rows: BTreeMap<_, _> = baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        let mut tests = BTreeMap::new();
        let mut holds: Vec<(usize, usize)> = Vec::new();
        for (si, (entry, vs)) in loaded.vectors.iter().enumerate() {
            if !entry.grades_mutants() {
                continue;
            }
            for (vi, v) in vs.iter().enumerate() {
                if !rows
                    .get(v.id.as_str())
                    .is_some_and(|r| kills_on(r, CompareLeg::CoreEval))
                {
                    continue;
                }
                holds.push((si, vi));
                if let Ok(test) = resolve_vector_test(loaded, base, v)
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
        let timer = crate::lang::Profile::start("mutation.candidates");
        let work = self.hunt_work(runner, loaded, &rows, edits, guide, &holds, &tests);
        drop(timer);
        let call = |work: &MutantWork, key: (usize, usize)| {
            (work.id, &tests[&key], loaded.vectors[key.0].1[key.1].limits)
        };
        let judge = |(si, vi): (usize, usize), outcome: CanonicalOutcome| {
            if !matches!(
                outcome,
                CanonicalOutcome::Finished { .. } | CanonicalOutcome::Refused { .. }
            ) {
                return Probe::Undecided;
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
            match super::mutation_changed(rows[v.id.as_str()], &row, leg, MutantCheck::Elaborated) {
                Ok(true) => Probe::Kills,
                Ok(false) => Probe::Agrees,
                Err(Unjudged::Undecided(_) | Unjudged::Fault(_)) => Probe::Undecided,
            }
        };

        let counts: Vec<usize> = work.iter().map(|w| w.cases.len()).collect();
        let probed = steal_probes(jobs, &counts, |slot, case| {
            let key = work[slot].cases[case];
            let mut outcomes = runner.batch(base, &[call(&work[slot], key)])?;
            let outcome = outcomes.pop().ok_or("schemata probe has no outcome")?;
            Ok(judge(key, outcome))
        });
        let probed = match probed {
            Ok(probed) => probed,
            Err(err) => {
                eprintln!("schemata probe failed, falling back to CoreEval: {err}");
                return;
            }
        };
        let mut matrix = Vec::new();
        for (slot, (work, verdicts)) in work.iter().zip(&probed).enumerate() {
            let Some(first) = verdicts.iter().position(|&v| v == Probe::Kills) else {
                continue;
            };
            self.killers[work.index] = Some(work.cases[first]);
            self.all_killers[work.index] = vec![work.cases[first]];
            if work.all_native && !verdicts[..first].contains(&Probe::Undecided) {
                let next = first + 1;
                matrix.push(MatrixRow { slot, next });
            }
        }

        // Small cones first, so the budget completes as many kill matrices as possible. Verdicts
        // that ran ahead of the first killer still count, so the selection ignores timing.
        matrix.sort_by_key(|row| (work[row.slot].cases.len() - row.next, work[row.slot].index));
        let mut budget = KILL_MATRIX_BUDGET;
        let mut selected = Vec::new();
        for MatrixRow { slot, next } in matrix {
            let len = work[slot].cases.len();
            let end = len.min(next + budget);
            budget -= end - next;
            selected.push((slot, next..end, end == len));
        }
        let pending: Vec<_> = selected
            .iter()
            .flat_map(|(slot, range, _)| {
                let known = probed[*slot].len();
                (range.start.max(known)..range.end).map(|case| (*slot, case))
            })
            .collect();
        let batch: Vec<_> = pending
            .iter()
            .map(|&(slot, case)| call(&work[slot], work[slot].cases[case]))
            .collect();
        let outcomes = match runner.batch(base, &batch) {
            Ok(outcomes) => outcomes,
            Err(err) => {
                eprintln!("schemata kill matrix failed, keeping first killers: {err}");
                return;
            }
        };
        let mut verdicts = probed;
        for ((slot, case), outcome) in pending.into_iter().zip(outcomes) {
            verdicts[slot].push(judge(work[slot].cases[case], outcome));
        }
        for (slot, range, exhausted) in selected {
            let work = &work[slot];
            let verdicts = &verdicts[slot][range.clone()];
            let killers = range.zip(verdicts).filter(|(_, v)| **v == Probe::Kills);
            self.all_killers[work.index].extend(killers.map(|(case, _)| work.cases[case]));
            self.matrix_complete[work.index] = exhausted && !verdicts.contains(&Probe::Undecided);
        }
        self.hunt_succeeded = true;
        self.hunt_settled = true;
    }

    /// Native candidates of every hunted mutant that has one. `holds` lists all cases that can
    /// kill, and `tests` those that run natively.
    #[expect(
        clippy::too_many_arguments,
        reason = "shares the baseline and corpus context of one hunt"
    )]
    fn hunt_work(
        &self,
        runner: &MutantSchemata,
        loaded: &LoadedFlowSpec,
        rows: &BTreeMap<&str, &super::KayoFlowCaseReport>,
        edits: &[KayoFlowMutationInput],
        guide: &CandidateGuide<'_>,
        holds: &[(usize, usize)],
        tests: &BTreeMap<(usize, usize), crate::lang::core_ir::TestDecl>,
    ) -> Vec<MutantWork> {
        let targets: Vec<_> = self.hunt_targets().collect();
        ordered_workers(targets.len(), 8, |slot| {
            let (index, fingerprint) = targets[slot];
            let id = runner.id(index)?;
            let mut cases: Vec<_> = if let Some(edit) = edits.get(index) {
                curated_candidates(edit, loaded, rows, CompareLeg::CoreEval, guide, fingerprint)
                    .into_iter()
                    .map(|(_, vi, si)| (si, vi))
                    .collect()
            } else {
                holds
                    .iter()
                    .copied()
                    .filter(|&(si, vi)| {
                        let v = &loaded.vectors[si].1[vi];
                        guide.deps.and_then(|d| d.get(&v.id))
                            .is_none_or(|set| set.is_affected_by_fingerprint(fingerprint))
                    })
                    .collect()
            };
            let in_cone = cases.len();
            cases.retain(|key| tests.contains_key(key));
            (!cases.is_empty()).then_some(MutantWork {
                index,
                id,
                all_native: cases.len() == in_cone,
                cases,
            })
        })
        .into_iter()
        .flatten()
        .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{AutoMutant, Campaign, Probe, steal_probes};
    use crate::lang::flow::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    /// Verdict prefix of each mutant up to its first killer.
    fn decided(rows: Vec<Vec<Probe>>) -> Vec<Vec<Probe>> {
        rows.into_iter()
            .map(|mut row| {
                if let Some(first) = row.iter().position(|&v| v == Probe::Kills) {
                    row.truncate(first + 1);
                }
                row
            })
            .collect()
    }

    #[test]
    fn stolen_probes_select_the_sequential_first_killer() {
        let mix = |slot: usize, case: usize| (slot * 31 + case * 17) % 23;
        let verdict = |slot, case| match mix(slot, case) {
            0 | 1 => Probe::Kills,
            2 => Probe::Undecided,
            _ => Probe::Agrees,
        };
        let cases: Vec<usize> = (0..40).map(|slot| slot % 13).collect();
        let sequential =
            decided(steal_probes(1, &cases, |s, c| Ok(verdict(s, c))).expect("sequential"));
        for (row, &count) in sequential.iter().zip(&cases) {
            assert!(row.len() == count || row.last() == Some(&Probe::Kills));
        }
        for round in 0..4 {
            let stolen = steal_probes(8, &cases, |slot, case| {
                let jitter = (mix(case, slot) + round * 5) % 7;
                std::thread::sleep(Duration::from_micros(jitter as u64 * 150));
                Ok(verdict(slot, case))
            });
            assert_eq!(decided(stolen.expect("stolen")), sequential);
        }
    }

    #[test]
    fn an_earlier_straggler_beats_a_faster_later_killer() {
        let killed = AtomicUsize::new(0);
        let rows = steal_probes(2, &[3], |_, case| {
            if case == 0 {
                while killed.load(Ordering::SeqCst) == 0 {
                    std::thread::yield_now();
                }
            } else {
                killed.fetch_add(1, Ordering::SeqCst);
            }
            Ok(Probe::Kills)
        });
        assert_eq!(rows.expect("probes")[0][0], Probe::Kills);
        assert_eq!(killed.load(Ordering::SeqCst), 1, "a kill stops further probes");
    }

    #[test]
    fn a_straggler_delays_no_other_mutant() {
        let finished = AtomicUsize::new(0);
        let rows = steal_probes(2, &[1, 20, 20], |slot, _| {
            if slot == 0 {
                let start = Instant::now();
                while finished.load(Ordering::SeqCst) < 40 {
                    if start.elapsed() > Duration::from_secs(20) {
                        return Err("other mutants wait for the straggler".to_owned());
                    }
                    std::thread::yield_now();
                }
            } else {
                finished.fetch_add(1, Ordering::SeqCst);
            }
            Ok(Probe::Agrees)
        });
        assert_eq!(rows.expect("no barrier").iter().map(Vec::len).sum::<usize>(), 41);
        assert!(steal_probes(2, &[4, 4], |_, _| Err("broken".to_owned())).is_err());
        assert!(steal_probes(2, &[], |_, _| Ok(Probe::Kills)).expect("empty").is_empty());
    }

    #[test]
    fn hunt_matrices_do_not_depend_on_the_worker_count() {
        let dir = tempfile::tempdir().expect("tempdir");
        let src = "fn f(x: Int) -> Int { if x > 5 { x + 1 } else { x } }
            fn g(x: Int) -> Int { f(x) * 2 }
            test a { f(1) } test b { f(6) } test c { g(7) } test d { g(0) } test e { f(9) }";
        let names = ["a", "b", "c", "d", "e"];
        let path = native_coverage_tests::named_flow(dir.path(), src, &names);
        let (_, loaded, baseline) =
            run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
        let core = check_and_elaborate(&loaded.base_program).expect("core");
        let edits: Vec<_> = [("x + 1", "x + 2"), ("* 2", "* 3"), ("x > 5", "x > 8"), ("x > 5", "x >= 6")]
            .iter()
            .enumerate()
            .map(|(i, (find, replace))| KayoFlowMutationInput {
                id: format!("m{i}"),
                misunderstanding: String::new(),
                expect_survive: false,
                overrides: BTreeMap::from([(
                    loaded.entry_path.clone(),
                    src.replace(find, replace),
                )]),
            })
            .collect();
        let guide = CandidateGuide::new(&loaded, None);
        let hunt = |jobs| {
            let mut campaign = Campaign::prepare(&core, &loaded, &edits, 1, None);
            campaign.add_auto(&loaded, 8);
            campaign.hunt_with_jobs(&core, &loaded, &baseline, &edits, &guide, jobs);
            assert!(campaign.hunt_succeeded);
            (campaign.killers, campaign.all_killers, campaign.matrix_complete)
        };
        let sequential = hunt(1);
        assert_eq!(sequential.0[..4], [Some((1, 0)), Some((2, 0)), Some((1, 0)), None]);
        assert_eq!(sequential.1[0], [(1, 0), (2, 0), (4, 0)]);
        assert_eq!(sequential.2[..4], [true, true, true, false]);
        for _ in 0..3 {
            assert_eq!(hunt(8), sequential);
        }
    }

    /// Named tests graded without native hunting, so only stored kills shorten the search.
    struct Corpus {
        loaded: LoadedFlowSpec,
        manifest: KayoFlowManifest,
        baseline: KayoFlowReport,
        core: CoreProgram,
        src: String,
        _dir: tempfile::TempDir,
    }

    const FIXED: &str = "fn f(x: Int) -> Int { x + 1 }";

    impl Corpus {
        fn new(cases: [&str; 3]) -> Self {
            let [a, b, c] = cases;
            let src = format!("{FIXED} test a {{ {a} }} test b {{ {b} }} test c {{ {c} }}");
            let dir = tempfile::tempdir().expect("tempdir");
            let path = native_coverage_tests::named_flow(dir.path(), &src, &["a", "b", "c"]);
            let (manifest, loaded, baseline) =
                run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
            let core = check_and_elaborate(&loaded.base_program).expect("core");
            Self {
                loaded,
                manifest,
                baseline,
                core,
                src,
                _dir: dir,
            }
        }

        fn curated(&self, cache: &crate::lang::cache::MemoryCache, to: &str) -> KayoFlowMutationEntry {
            let edit = KayoFlowMutationInput {
                id: "m".into(),
                misunderstanding: String::new(),
                expect_survive: false,
                overrides: BTreeMap::from([(
                    self.loaded.entry_path.clone(),
                    self.src.replace("x + 1", to),
                )]),
            };
            let campaign =
                Campaign::prepare(&self.core, &self.loaded, std::slice::from_ref(&edit), 1, None);
            grade_curated(
                &self.manifest,
                &self.loaded,
                &self.baseline,
                &[edit],
                CompareLeg::CoreEval,
                false,
                Some(&self.core.digest_table()),
                &CandidateGuide::new(&self.loaded, None),
                Some(cache),
                Some(&ToolchainId::ephemeral()),
                &campaign,
            )
            .entries
            .remove(0)
        }

        fn auto(
            &self,
            cache: &crate::lang::cache::MemoryCache,
            to: &str,
            reuse: bool,
        ) -> MutationKillReport {
            let mutant =
                crate::lang::elaborate_spec(&self.src.replace("x + 1", to)).expect("mutant");
            let mut campaign = Campaign::prepare(&self.core, &self.loaded, &[], 1, None);
            campaign.add_sealed(&self.loaded, "m", mutant);
            grade_auto(
                &self.loaded,
                &self.baseline,
                None,
                &campaign,
                Some(&AutoWitnesses {
                    cache,
                    toolchain: &ToolchainId::ephemeral(),
                    base: &self.core.digest_table(),
                    manifest: None,
                    reuse,
                }),
            )
        }
    }

    /// `x * 2` differs from `x + 1` except at 1, so the constant cases below never kill it.
    const TIMES: &str = "x * 2";

    #[test]
    fn kill_witness_survives_an_unrelated_case_edit_only() {
        let cache = crate::lang::cache::MemoryCache::new();
        let detail = |entry: &KayoFlowMutationEntry| {
            entry.detail.as_deref().is_some_and(|d| d.starts_with("witness-reverified"))
        };
        let v1 = Corpus::new(["f(1)", "7", "f(5)"]);
        let cold = v1.curated(&cache, TIMES);
        assert_eq!(cold.killer_case.as_deref(), Some("c"));
        assert!(!detail(&cold));

        let unrelated = Corpus::new(["f(1)", "8", "f(5)"]);
        let warm = unrelated.curated(&cache, TIMES);
        assert_eq!((warm.status.as_str(), warm.killer_case.as_deref()), ("killed", Some("c")));
        assert!(detail(&warm), "reused through the kill index: {:?}", warm.detail);
        assert!(!warm.kill_matrix_complete, "completeness stays bound to the corpus");

        let moved = Corpus::new(["f(1)", "f(6)", "f(1)"]).curated(&cache, TIMES);
        assert_eq!(moved.killer_case.as_deref(), Some("b"));
        assert!(!detail(&moved), "the edited killer is not a witness");
        let gone = Corpus::new(["f(1)", "7", "f(1)"]).curated(&cache, TIMES);
        assert_eq!((gone.status.as_str(), gone.killer_case), ("survived", None));
    }

    #[test]
    fn auto_kills_use_the_index_and_paranoid_ignores_it() {
        let cache = crate::lang::cache::MemoryCache::new();
        let killer = |report: &MutationKillReport| report.killed_by.first().cloned().flatten();
        let v1 = Corpus::new(["f(1)", "7", "f(5)"]);
        assert_eq!(killer(&v1.auto(&cache, TIMES, true)).as_deref(), Some("c"));
        // `b` now also kills and comes first, so only the index can still answer `c`.
        let v2 = Corpus::new(["f(1)", "f(6)", "f(5)"]);
        assert_eq!(killer(&v2.auto(&cache, TIMES, false)).as_deref(), Some("b"));
        let fresh = crate::lang::cache::MemoryCache::new();
        v1.auto(&fresh, TIMES, true);
        assert_eq!(killer(&v2.auto(&fresh, TIMES, true)).as_deref(), Some("c"));
        let v3 = Corpus::new(["f(1)", "f(7)", "f(1)"]);
        assert_eq!(killer(&v3.auto(&fresh, TIMES, true)).as_deref(), Some("b"));
    }

    #[test]
    fn survivors_are_regraded_after_any_corpus_edit() {
        let cache = crate::lang::cache::MemoryCache::new();
        let v1 = Corpus::new(["f(1)", "7", "8"]);
        assert_eq!(v1.auto(&cache, TIMES, true).survived.len(), 1);
        let blobs = cache.blob_count();
        assert_eq!(v1.auto(&cache, TIMES, true).survived.len(), 1);
        assert_eq!(cache.blob_count(), blobs);
        let digest = |corpus: &Corpus| {
            let rows: BTreeMap<_, _> =
                corpus.baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
            baseline_corpus_digest(&corpus.loaded, None, None, &rows, CompareLeg::CoreEval)
        };
        let still = Corpus::new(["f(1)", "9", "8"]);
        assert_ne!(digest(&v1), digest(&still));
        assert_eq!(still.auto(&cache, TIMES, true).survived.len(), 1);
        let killed = Corpus::new(["f(1)", "f(4)", "8"]).auto(&cache, TIMES, true);
        assert_eq!((killed.killed, killed.survived.len()), (1, 0));
    }

    #[test]
    fn one_edited_case_is_the_only_one_that_misses_in_a_flow() {
        let store = crate::lang::cache::MemoryCache::new();
        let outcomes = artifacts::Outcomes::new(Some(&store));
        let dir = tempfile::tempdir().expect("tempdir");
        let run = |b: &str, coverage: &mut NativeBatch| {
            let src = format!("{FIXED} test a {{ f(1) }} test b {{ {b} }} test c {{ f(3) }}");
            let path = native_coverage_tests::named_flow(dir.path(), &src, &["a", "b", "c"]);
            let legs = [CompareLeg::CoreEval, CompareLeg::Native];
            let (.., report) =
                run_cached(&path, Some(&legs), None, &outcomes, Some(coverage)).expect("flow");
            report.cases.iter().map(|c| c.legs["native"].clone()).collect::<Vec<_>>()
        };
        let mut native = NativeBatch::default();
        assert_eq!(run("f(2)", &mut native), ["finished:int(2)", "finished:int(3)", "finished:int(4)"]);
        assert_eq!(native.coverage.len(), 3);
        assert_eq!(run("f(8)", &mut native), ["finished:int(2)", "finished:int(9)", "finished:int(4)"]);
        assert_eq!(native.coverage.keys().collect::<Vec<_>>(), ["b"]);
        assert_eq!(outcomes.case_hits.load(Ordering::Relaxed), 4, "two cases on two legs");
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies schemata kill parity across kayo-lang-ir and kayo-lang specs"
    )]
    fn mutant_schemata_exact_kill_parity() {
        for (spec, count, supported) in [("kayo-lang-ir", 36, 36), ("kayo-lang", 184, 182)] {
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
                .filter(|c| !(c.holds || c.gap))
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
            assert_eq!(expected.1.total, 8, "{spec} auto mutant count");
            assert!(
                expected.1.survived.is_empty(),
                "{spec} survived: {:?}",
                expected.1.survived
            );
            assert!(
                expected.1.killed >= 7,
                "{spec} killed too few auto mutants ({}/8); inconclusive: {:?}",
                expected.1.killed,
                expected.1.inconclusive
            );
        }
    }
}

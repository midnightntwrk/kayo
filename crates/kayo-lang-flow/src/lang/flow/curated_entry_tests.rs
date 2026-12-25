//! Source-addressed reuse of curated mutant outcomes and its trust boundary.
use super::*;
use crate::lang::cache::{CuratedMutantCacheKey, MemoryCache};
use crate::lang::depset::CuratedMutantRecord;
use std::collections::BTreeSet;

const SPEC: &str = "fn f(x: Int) -> Int { x + 1 } fn dead() -> Int { 5 } \
    test a { f(1) } test b { f(2) }";

struct Fixture {
    _dir: tempfile::TempDir,
    manifest: KayoFlowManifest,
    loaded: LoadedFlowSpec,
    baseline: KayoFlowReport,
    core: CoreProgram,
    cache: MemoryCache,
    toolchain: ToolchainId,
}

struct Run {
    entries: Vec<KayoFlowMutationEntry>,
    elaborations: usize,
}

impl Fixture {
    fn new(source: &str, tests: &[&str]) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = native_coverage_tests::named_flow(dir.path(), source, tests);
        let (manifest, loaded, baseline) =
            run_kayo_flow(&path, Some(&[CompareLeg::CoreEval]), None).expect("flow");
        let core = check_and_elaborate(&loaded.base_program).expect("core");
        Self {
            _dir: dir,
            manifest,
            loaded,
            baseline,
            core,
            cache: MemoryCache::new(),
            toolchain: ToolchainId::ephemeral(),
        }
    }

    fn edit(&self, id: &str, source: &str) -> KayoFlowMutationInput {
        KayoFlowMutationInput {
            id: id.into(),
            misunderstanding: String::new(),
            expect_survive: false,
            overrides: BTreeMap::from([(self.loaded.entry_path.clone(), source.to_owned())]),
        }
    }

    fn corpus_digest(&self) -> ContentDigest {
        let rows: BTreeMap<_, _> = self
            .baseline
            .cases
            .iter()
            .map(|c| (c.id.as_str(), c))
            .collect();
        baseline_corpus_digest(
            &self.loaded,
            Some(&self.core),
            Some(&self.manifest),
            &rows,
            CompareLeg::CoreEval,
        )
    }

    fn entries(&self, reuse: bool) -> schemata::CuratedEntries<'_> {
        schemata::CuratedEntries {
            cache: &self.cache,
            toolchain: &self.toolchain,
            baseline: &self.baseline,
            baseline_world1: self.core.digest_table().world1_digest,
            corpus_digest: self.corpus_digest(),
            leg: CompareLeg::CoreEval,
            reuse,
        }
    }

    fn grade(
        &self,
        edits: &[KayoFlowMutationInput],
        entries: Option<schemata::CuratedEntries<'_>>,
        hunt: bool,
    ) -> Run {
        let table = self.core.digest_table();
        let mut campaign = schemata::Campaign::prepare(&self.core, &self.loaded, edits, 2, entries);
        let guide = CandidateGuide::new(&self.loaded, None);
        if hunt {
            campaign.hunt(&self.core, &self.loaded, &self.baseline, edits, &guide);
        }
        let cache = entries.map(|e| e.cache);
        let report = grade_curated(
            &self.manifest,
            &self.loaded,
            &self.baseline,
            edits,
            CompareLeg::CoreEval,
            false,
            Some(&table),
            &guide,
            cache,
            cache.map(|_| &self.toolchain),
            &campaign,
        );
        Run {
            entries: report.entries,
            elaborations: campaign.curated_elaborations(),
        }
    }

    fn mixed_edits(&self) -> Vec<KayoFlowMutationInput> {
        vec![
            self.edit("killed", &SPEC.replace("x + 1", "x + 9")),
            self.edit("survived", &SPEC.replace("{ 5 }", "{ 6 }")),
            self.edit("refused", &SPEC.replace("{ 5 }", "{ missing() }")),
            self.edit("unparsed", &SPEC.replace("{ 5 }", "{ (( }")),
        ]
    }
}

fn statuses(run: &Run) -> Vec<(&str, bool)> {
    run.entries
        .iter()
        .map(|e| (e.status.as_str(), e.holds))
        .collect()
}

const MIXED: [(&str, bool); 4] = [
    ("killed", true),
    ("survived", false),
    ("static_refused_unpinned", false),
    ("non_viable", false),
];

#[test]
fn warm_run_reuses_every_outcome_without_elaborating() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let edits = fx.mixed_edits();
    let cold = fx.grade(&edits, Some(fx.entries(true)), true);
    assert_eq!(statuses(&cold), MIXED);
    assert!(cold.elaborations >= edits.len());
    assert_eq!(cold.entries[0].killer_cases, ["a", "b"]);
    assert!(cold.entries[0].kill_matrix_complete);

    let warm = fx.grade(&edits, Some(fx.entries(true)), true);
    assert_eq!(warm.elaborations, 0);
    assert_eq!(warm.entries, cold.entries);
}

#[test]
fn paranoid_and_uncached_runs_ignore_a_forged_entry() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let edits = fx.mixed_edits();
    fx.grade(&edits, Some(fx.entries(true)), true);
    let entries = fx.entries(true);
    let sources = fx.loaded.module_sources().expect("snapshot");
    let key = CuratedMutantCacheKey {
        sources_digest: sources.digest(&edits[0].overrides),
        baseline_world1: entries.baseline_world1,
        corpus_digest: entries.corpus_digest,
        leg: "core-eval",
    };
    let forged = CuratedMutantRecord {
        mutant_worlds: None,
        hunt_settled: true,
        entry: CuratedMutantCacheEntry::Survived,
    };
    forged.store(&fx.cache, &fx.toolchain, &key).expect("forge");
    let trusted = fx.grade(&edits, Some(fx.entries(true)), false);
    assert_eq!(trusted.entries[0].status, "survived");

    let uncached = fx.grade(&edits, None, false);
    assert_eq!(statuses(&uncached), MIXED);
    assert!(uncached.elaborations >= edits.len());

    let paranoid = fx.grade(&edits, Some(fx.entries(false)), false);
    assert_eq!(statuses(&paranoid), MIXED);
    assert!(paranoid.elaborations >= edits.len());
    let detail = paranoid.entries[0].detail.as_deref().expect("detail");
    assert!(detail.starts_with("witness-reverified"), "{detail}");
}

#[test]
fn stored_outcomes_are_regraded_against_current_expectations_and_pins() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let witness = MutantKillWitness {
        mutant_id: "m".into(),
        baseline_world1_digest: ContentDigest::from_bytes([1; 32]),
        mutant_world1_digest: ContentDigest::from_bytes([2; 32]),
        mutant_world2_digest: Some(ContentDigest::from_bytes([3; 32])),
        killer_case_id: "b".into(),
        extra_killer_case_ids: vec!["a".into()],
        extra_killers_corpus_digest: Some(ContentDigest::from_bytes([4; 32])),
        kill_matrix_complete: true,
        leg: "core-eval".into(),
        baseline_outcome: "finished:int(1)".into(),
        mutant_outcome: "finished:int(2)".into(),
        killer_dep_set_digest: None,
    };
    let killed = CuratedMutantCacheEntry::Killed {
        witness: Box::new(witness),
        detail: "d".into(),
    };
    let refused = CuratedMutantCacheEntry::StaticRefused {
        code: "unknown-callee".into(),
        detail: "d".into(),
    };
    let unpinned = BTreeSet::new();
    let pinned = BTreeSet::from(["unknown-callee".to_owned()]);
    let grade = |entry: &CuratedMutantCacheEntry, pins: &BTreeSet<String>, expect_survive| {
        let mut m = fx.edit("m", SPEC);
        m.expect_survive = expect_survive;
        let graded = grade_outcome(&m, entry, pins);
        (graded.status, graded.holds)
    };
    let is = |status: &str, holds| (status.to_owned(), holds);
    assert_eq!(grade(&killed, &unpinned, false), is("killed", true));
    assert_eq!(grade(&killed, &unpinned, true), is("killed", false));
    let survived = CuratedMutantCacheEntry::Survived;
    assert_eq!(grade(&survived, &unpinned, false), is("survived", false));
    assert_eq!(grade(&survived, &unpinned, true), is("survived", true));
    assert_eq!(grade(&refused, &pinned, false), is("static_refused", true));
    assert_eq!(grade(&refused, &pinned, true), is("static_refused", false));
    assert_eq!(
        grade(&refused, &unpinned, false),
        is("static_refused_unpinned", false)
    );
    let budget = CuratedMutantCacheEntry::BudgetExceeded {
        reason: "call-fuel-exhausted".into(),
        detail: "d".into(),
    };
    assert_eq!(
        grade(&budget, &unpinned, true),
        is("budget_exceeded", false)
    );
}

#[test]
fn spec_override_and_corpus_edits_invalidate_entries() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let edits = [fx.edit("killed", &SPEC.replace("x + 1", "x + 9"))];
    fx.grade(&edits, Some(fx.entries(true)), true);
    let elaborations =
        |fx: &Fixture, edits: &[_], entries| fx.grade(edits, Some(entries), false).elaborations;
    assert_eq!(elaborations(&fx, &edits, fx.entries(true)), 0);

    let other = [fx.edit("killed", &SPEC.replace("x + 1", "x + 8"))];
    assert!(
        elaborations(&fx, &other, fx.entries(true)) > 0,
        "override edit"
    );
    let corpus = schemata::CuratedEntries {
        corpus_digest: ContentDigest::from_bytes([9; 32]),
        ..fx.entries(true)
    };
    assert!(elaborations(&fx, &edits, corpus) > 0, "corpus edit");
    let spec = schemata::CuratedEntries {
        baseline_world1: ContentDigest::from_bytes([9; 32]),
        ..fx.entries(true)
    };
    assert!(elaborations(&fx, &edits, spec) > 0, "baseline edit");

    let mut failing = Fixture::new(SPEC, &["a", "b"]);
    failing.grade(&edits_for(&failing), Some(failing.entries(true)), true);
    let before = failing.corpus_digest();
    failing.baseline.cases[0].holds = false;
    assert_ne!(before, failing.corpus_digest());
    let run = failing.grade(&edits_for(&failing), Some(failing.entries(true)), false);
    assert!(run.elaborations > 0);
    assert_eq!(run.entries[0].killer_case.as_deref(), Some("b"));
}

fn edits_for(fx: &Fixture) -> [KayoFlowMutationInput; 1] {
    [fx.edit("killed", &SPEC.replace("x + 1", "x + 9"))]
}

#[test]
fn unhunted_kill_is_regraded_until_its_matrix_is_settled() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let edits = edits_for(&fx);
    let first = fx.grade(&edits, Some(fx.entries(true)), false);
    assert!(!first.entries[0].kill_matrix_complete);
    let hunted = fx.grade(&edits, Some(fx.entries(true)), true);
    assert!(hunted.elaborations > 0, "an unhunted kill is not final");
    assert!(hunted.entries[0].kill_matrix_complete);
    assert_eq!(hunted.entries[0].killer_cases, ["a", "b"]);
    assert_eq!(
        fx.grade(&edits, Some(fx.entries(true)), true).elaborations,
        0
    );
}

#[test]
fn reused_mutants_keep_the_campaign_hunt_receipt() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let edits = fx.mixed_edits();
    let e = fx.entries(true);
    let campaign = || {
        let mut c = schemata::Campaign::prepare(&fx.core, &fx.loaded, &edits, 2, Some(e));
        c.add_auto(&fx.loaded, 2);
        c
    };
    let mut cold = campaign();
    assert!(cold.needs_matrix_hunt(e.cache, e.toolchain, e.baseline_world1, e.corpus_digest));
    let guide = CandidateGuide::new(&fx.loaded, None);
    cold.hunt(&fx.core, &fx.loaded, &fx.baseline, &edits, &guide);
    let table = fx.core.digest_table();
    grade_curated(
        &fx.manifest,
        &fx.loaded,
        &fx.baseline,
        &edits,
        CompareLeg::CoreEval,
        false,
        Some(&table),
        &guide,
        Some(e.cache),
        Some(e.toolchain),
        &cold,
    );
    cold.record_hunt_receipt(e.cache, e.toolchain, e.baseline_world1, e.corpus_digest);
    let mut warm = campaign();
    assert_eq!(warm.curated_elaborations(), 0);
    assert!(!warm.needs_matrix_hunt(e.cache, e.toolchain, e.baseline_world1, e.corpus_digest));
}

#[test]
fn recipes_rebuild_the_inspected_automatic_mutants() {
    let fx = Fixture::new(SPEC, &["a", "b"]);
    let mut campaign = schemata::Campaign::prepare(&fx.core, &fx.loaded, &[], 1, None);
    campaign.add_auto(&fx.loaded, 8);
    assert!(!campaign.auto.is_empty());
    for (index, auto) in campaign.auto.iter().enumerate() {
        let rebuilt = campaign.elaborate_auto(index).expect("rebuild");
        assert_eq!(
            MutantFingerprint::from_program(&rebuilt),
            auto.fingerprint,
            "{}",
            auto.tag
        );
    }
}

#[test]
fn digest_tracks_every_module_and_override_but_not_the_checkout() {
    let checkout = |helper: &str| {
        let dir = tempfile::tempdir().expect("tempdir");
        let main = "import helper::{h}; test t { h() }";
        std::fs::write(dir.path().join("main.kayo"), main).expect("main");
        std::fs::write(dir.path().join("helper.kayo"), helper).expect("helper");
        std::fs::write(dir.path().join("late.kayo"), "pub fn l() -> Int { 1 }").expect("late");
        dir
    };
    let one = "pub fn h() -> Int { 1 }";
    let two = "pub fn h() -> Int { 2 }";
    let (a, b, c) = (checkout(one), checkout(one), checkout(two));
    let load = |dir: &tempfile::TempDir| {
        ModuleSources::load(&dir.path().join("main.kayo"))
            .expect("load")
            .1
    };
    let none = BTreeMap::new();
    let base = load(&a);
    assert_eq!(base.digest(&none), load(&b).digest(&none));
    assert_ne!(base.digest(&none), load(&c).digest(&none));

    let by_path = BTreeMap::from([(a.path().join("helper.kayo"), two.to_owned())]);
    let by_name = BTreeMap::from([(PathBuf::from("helper.kayo"), two.to_owned())]);
    assert_eq!(base.digest(&by_path), load(&c).digest(&none));
    assert_eq!(base.digest(&by_name), base.digest(&by_path));
    assert_eq!(base.pinned(&by_name)[&a.path().join("helper.kayo")], two);
    assert!(base.covers(&by_path));

    let widened = "import late::{l}; pub fn h() -> Int { l() }";
    let widened = BTreeMap::from([(a.path().join("helper.kayo"), widened.to_owned())]);
    assert!(!base.covers(&widened), "a new import escapes the snapshot");
}

/// Case `a` runs only `f`, and case `b` passes a machine to `port`.
const HOLDER: &str = "machine Conn { tapes { n: U8 } states { Closed, Open } \
    rule open(): Closed -> Open { n: x => x } } \
    fn port(c: Conn) -> Int { 5 } \
    fn f(x: Int) -> Int { x + 1 } \
    test a { f(1) } test b { port(Conn::init({ n: 1 })) }";

#[test]
fn a_fault_of_a_curated_mutant_is_reported_on_every_path_and_never_stored() {
    use crate::lang::core_ir::TypeExpr;
    let fx = Fixture::new(HOLDER, &["a", "b"]);
    let faulty = |source: &str| {
        let core = crate::lang::elaborate_spec(source).expect("mutant");
        core.try_reseal(|d| {
            let port = d.fns.iter_mut().find(|f| f.name == "port").expect("port");
            let conn = Box::new(port.params[0].ty.clone());
            let open = std::iter::once("Open".to_owned()).collect();
            port.params[0].ty = TypeExpr::MachineStates(conn, open);
        })
        .expect("a state set is not checked again when a program is sealed")
    };
    let rows: BTreeMap<&str, &KayoFlowCaseReport> =
        fx.baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
    let leg = CompareLeg::CoreEval;
    let corpus = BaselineCorpus::new(&fx.loaded, None, Some(&fx.manifest), &rows, leg);
    let baseline_world1 = fx.core.digest_table().world1_digest;
    let kills = KillIndex {
        cache: &fx.cache,
        toolchain: &fx.toolchain,
        baseline_world1,
        base_world2: World2Digests::from_program(&fx.core),
        corpus: &corpus,
        baseline_by_id: &rows,
        leg,
        reuse: true,
    };
    let edit = fx.edit("m", HOLDER);
    let guide = CandidateGuide::new(&fx.loaded, None);
    let grade = |core: &CoreProgram, kills: Option<&KillIndex<'_>>, killers: &[(usize, usize)]| {
        eval_single_mutation(
            &edit,
            &fx.loaded,
            &rows,
            corpus.digest,
            leg,
            false,
            &guide,
            kills,
            core,
            &MutantFingerprint::from_program(core),
            None,
            killers,
            false,
            &BTreeSet::new(),
        )
    };
    let position = |id: &str| {
        let vectors = fx.loaded.vectors.iter().enumerate();
        let mut found = vectors.filter_map(|(si, (_, vs))| {
            vs.iter().position(|v| v.id == id).map(|vi| (si, vi))
        });
        found.next().expect("vector")
    };
    // `a` cannot kill `scan`, and it kills `extra` before `b` is verified.
    let scan = faulty(HOLDER);
    let extra = faulty(&HOLDER.replace("x + 1", "x + 9"));
    let known = faulty(&HOLDER.replace("{ 5 }", "{ 6 }"));
    let fingerprint = MutantFingerprint::from_program(&known);
    MutantKillWitness {
        mutant_id: "m".into(),
        baseline_world1_digest: baseline_world1,
        mutant_world1_digest: fingerprint.world1_digest,
        mutant_world2_digest: Some(fingerprint.world2_digest),
        killer_case_id: "b".into(),
        extra_killer_case_ids: Vec::new(),
        extra_killers_corpus_digest: Some(corpus.digest),
        kill_matrix_complete: false,
        leg: leg.as_str().into(),
        baseline_outcome: "finished:int(5)".into(),
        mutant_outcome: "finished:int(6)".into(),
        killer_dep_set_digest: None,
    }
    .store(&fx.cache, &fx.toolchain)
    .expect("witness");
    let killers = [position("a"), position("b")];
    for (path, (graded, outcome)) in [
        ("scan", grade(&scan, None, &[])),
        ("extra", grade(&extra, None, &killers)),
        ("witness", grade(&known, Some(&kills), &[])),
    ] {
        assert_eq!((graded.status.as_str(), graded.holds), (SOUNDNESS_FAULT, false), "{path}");
        assert!(graded.killer_cases.is_empty(), "{path}");
        let Some(CuratedMutantCacheEntry::SoundnessFault(reason)) = outcome else {
            panic!("{path}: {outcome:?}")
        };
        assert!(reason.starts_with("b: parameter `c` of `port`"), "{path}: {reason}");
        assert_eq!(graded.detail.as_ref(), Some(&reason), "{path}");
        let entries = fx.entries(true);
        let edits = std::slice::from_ref(&edit);
        let campaign = schemata::Campaign::prepare(&fx.core, &fx.loaded, edits, 1, Some(entries));
        let fault = CuratedMutantCacheEntry::SoundnessFault(reason);
        campaign.record_curated(0, &fx.loaded, &edit, None, fault);
        let again = schemata::Campaign::prepare(&fx.core, &fx.loaded, edits, 1, Some(entries));
        assert!(!matches!(again.curated[0], schemata::CuratedMutant::Cached(_)), "{path}");
    }
}

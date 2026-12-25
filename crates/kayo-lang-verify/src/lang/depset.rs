#![forbid(unsafe_code)]
//! Per-case dynamic + negative dependency sets, witness-backed content-addressed
//! evaluation caching, and Spec-EMI dead-branch verification.
//!
//! A [`CaseDepSet`] records the exact set of declarations whose semantics can influence a test
//! case's evaluation:
//! - The executed [`TestDecl`] digest (`test_digest`) and any reachable World-2 [`QueryDecl`]
//!   digests (`query_digests`).
//! - All World-1 `const` declarations (`consts_digest`), since `core_eval` eagerly evaluates
//!   every top-level constant before entering a test body.
//! - Every dynamically executed function (`fn_hits`), recorded by its **local**
//!   [`DefDigest::semantic`](crate::lang::core_hash::DefDigest::semantic) so dead-branch callees
//!   that never executed on this case do not spuriously invalidate the witness (Spec-EMI).
//! - Every statically or dynamically touched `machine`, `grammar`, and `law`, recorded by its
//!   full [`DefDigest::semantic`](crate::lang::core_hash::DefDigest::semantic) — providing sound
//!   **negative dependencies** on rule priority order and non-firing rules.
//! - Every transitively referenced `struct`, `enum`, `extern hook`, and `mapping` declaration
//!   recorded by its [`DefDigest::transitive`](crate::lang::core_hash::DefDigest::transitive).

use std::collections::{BTreeMap, BTreeSet};

use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};

use kayo_cas_core::update_len_prefixed;

use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheBlob, CacheError, CacheKey, CaseOutcomeWitnessKey,
    CaseRichCoverageKey, CuratedMutantCacheKey, Fmt2dCoverageKey, MutantCaseKillKey,
    MutantKillIndexKey, MutantKillWitnessKey, ToolchainId,
};

/// Unified CAS read policy: integrity and decode failures are cache misses, so the caller
/// recomputes and overwrites the entry; I/O and lock failures still propagate.
fn miss_on_corruption<T>(read: Result<Option<T>, CacheError>) -> Result<Option<T>, CacheError> {
    match read {
        Err(CacheError::Integrity(_) | CacheError::Serialization(_)) => Ok(None),
        other => other,
    }
}

fn read_ref(
    cache: &dyn ArtifactCache,
    namespace: &str,
    key: &CacheKey,
) -> Result<Option<ContentDigest>, CacheError> {
    miss_on_corruption(cache.get_ref(namespace, key))
}

fn read_blob(
    cache: &dyn ArtifactCache,
    digest: &ContentDigest,
) -> Result<Option<CacheBlob>, CacheError> {
    miss_on_corruption(cache.get_blob(digest))
}
use crate::lang::core_eval::{
    EvalOutcome, NormativeLimits, eval_all_tests_with_coverage_and_limits,
};
use crate::lang::core_hash::{
    CANON_CORE_VERSION, CoreDigestTable, canon_core_query, canon_core_test, canon_world2_digest,
    collect_observer_refs,
};
use crate::lang::core_ir::{CoreProgram, DeclKey, DeclNamespace};
use crate::lang::hash::{CanonEncode as _, CanonSink};

/// Named ref-table namespace storing [`CaseOutcomeWitness`] pointers.
pub const CASE_WITNESS_REF_NAMESPACE: &str = CaseOutcomeWitnessKey::DOMAIN;

/// Named ref-table namespace storing [`CaseRichCoverageWitness`] pointers (`CaseDepSet`-validated).
pub const CASE_COVERAGE_REF_NAMESPACE: &str = CaseRichCoverageKey::DOMAIN;

/// Named ref-table namespace storing [`Fmt2dCacheEntry`] pointers (`fmt_policy_blake3`-keyed).
pub const FMT_2D_REF_NAMESPACE: &str = Fmt2dCoverageKey::DOMAIN;

/// Named ref-table namespace storing [`MutantKillWitness`] pointers.
pub const MUTANT_KILL_REF_NAMESPACE: &str = MutantKillWitnessKey::DOMAIN;

/// Blob schema version for serialized [`CaseDepSet`] blobs (`CacheArtifactKind::DepSet`).
pub const CASE_DEPSET_SCHEMA: u16 = 4;

/// Blob schema version for serialized [`CaseOutcomeWitness`] blobs
/// (`CacheArtifactKind::OutcomeRecord`).
pub const CASE_WITNESS_SCHEMA: u16 = CaseOutcomeWitnessKey::SCHEMA;

/// Blob schema version for serialized [`CaseRichCoverageWitness`] blobs
/// (`CacheArtifactKind::CaseCoverage`): postcard with dense per-schema counters.
pub const CASE_COVERAGE_SCHEMA: u16 = CaseRichCoverageKey::SCHEMA;

/// Blob schema version for serialized [`Fmt2dCacheEntry`] blobs (`CacheArtifactKind::CaseCoverage`).
pub const FMT_2D_CACHE_SCHEMA: u16 = Fmt2dCoverageKey::SCHEMA;

/// Blob schema version for serialized [`MutantKillWitness`] blobs
/// (`CacheArtifactKind::MutantKillWitness`).
pub const MUTANT_KILL_SCHEMA: u16 = MutantKillWitnessKey::SCHEMA;

const DOMAIN_CONSTS_SNAPSHOT: &[u8] = b"kayo-dsl:v1:consts-snapshot\0";

/// Exact dynamic + negative dependency witness for a single evaluated test case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseDepSet {
    /// Canonical digests of all executed World-2 `test` blocks (empty when program has no tests).
    pub test_digests: Vec<(String, ContentDigest)>,
    /// Canonical digests of all World-2 `query` declarations reachable from the tests.
    pub query_digests: BTreeMap<String, ContentDigest>,
    /// Canonical digest over all eagerly-evaluated World-1 `const` declarations.
    pub consts_digest: ContentDigest,
    /// Local semantic digests of dynamically executed functions (`Value`), plus statically or
    /// dynamically touched `Machine`, `Grammar`, and `Law` declarations (capturing negative
    /// rule-order dependencies).
    #[serde(with = "decl_digest_map")]
    pub semantic_deps: BTreeMap<DeclKey, ContentDigest>,
    /// Transitive closure digests of referenced structural declarations (`Type`, `Effect`,
    /// `Mapping`) and synthesized helpers omitted by source coverage.
    #[serde(with = "decl_digest_map")]
    pub transitive_deps: BTreeMap<DeclKey, ContentDigest>,
}

mod decl_digest_map {
    use std::collections::BTreeMap;

    use kayo_kore::ContentDigest;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    use crate::lang::core_ir::DeclKey;

    pub(super) fn serialize<S>(
        map: &BTreeMap<DeclKey, ContentDigest>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let entries: Vec<(&DeclKey, &ContentDigest)> = map.iter().collect();
        entries.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D>(
        deserializer: D,
    ) -> Result<BTreeMap<DeclKey, ContentDigest>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let entries = Vec::<(DeclKey, ContentDigest)>::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}

impl CaseDepSet {
    /// Builds a sound [`CaseDepSet`] from a [`CoreProgram`], its [`CoreDigestTable`], and the
    /// dynamic hit maps returned by [`eval_program_with_grammar_coverage`].
    #[must_use]
    pub fn from_eval(
        program: &CoreProgram,
        table: &CoreDigestTable,
        rule_hits: &BTreeMap<String, usize>,
        fn_hits: &BTreeMap<String, usize>,
        grammar_hits: &BTreeMap<String, usize>,
    ) -> Self {
        Self::from_eval_tests(program, &program.tests, table, rule_hits, fn_hits, grammar_hits)
    }

    /// Builds a sound [`CaseDepSet`] for a single borrowed [`crate::lang::core_ir::TestDecl`]
    /// against `base_program` without cloning `base_program`.
    #[must_use]
    pub fn from_eval_for_test(
        base_program: &CoreProgram,
        test: &crate::lang::core_ir::TestDecl,
        table: &CoreDigestTable,
        rule_hits: &BTreeMap<String, usize>,
        fn_hits: &BTreeMap<String, usize>,
        grammar_hits: &BTreeMap<String, usize>,
    ) -> Self {
        Self::from_eval_tests(
            base_program,
            std::slice::from_ref(test),
            table,
            rule_hits,
            fn_hits,
            grammar_hits,
        )
    }

    fn from_eval_tests(
        program: &CoreProgram,
        tests: &[crate::lang::core_ir::TestDecl],
        table: &CoreDigestTable,
        rule_hits: &BTreeMap<String, usize>,
        fn_hits: &BTreeMap<String, usize>,
        grammar_hits: &BTreeMap<String, usize>,
    ) -> Self {
        let mut known_keys: BTreeSet<DeclKey> = table.defs.keys().cloned().collect();
        for q in &program.queries {
            known_keys.insert((DeclNamespace::Query, q.name.clone()));
        }

        let mut semantic_deps: BTreeMap<DeclKey, ContentDigest> = BTreeMap::new();
        let mut transitive_deps: BTreeMap<DeclKey, ContentDigest> = BTreeMap::new();
        let mut query_digests: BTreeMap<String, ContentDigest> = BTreeMap::new();

        let mut non_fn_queue: Vec<DeclKey> = Vec::new();
        let mut transitive_queue: Vec<DeclKey> = Vec::new();
        let test_digests = tests
            .iter()
            .map(|test| (test.name.clone(), canon_core_test(test)))
            .collect();
        let refs = collect_observer_refs(program, tests, &known_keys);
        classify_dep_refs(table, &refs, &mut non_fn_queue, &mut transitive_queue);
        for q in &program.queries {
            if refs.contains(&(DeclNamespace::Query, q.name.clone())) {
                query_digests.insert(q.name.clone(), canon_core_query(q));
            }
        }

        // 3. All eagerly evaluated World-1 constants.
        let consts_digest = compute_consts_digest(program, table);
        for c in &program.consts {
            let key = (DeclNamespace::Constant, c.name.clone());
            if let Some(deps) = table.direct_deps.get(&key) {
                classify_dep_refs(table, deps, &mut non_fn_queue, &mut transitive_queue);
            }
        }

        // 4. Dynamically executed functions (`fn_hits`).
        for fn_name in fn_hits.keys() {
            let key = (DeclNamespace::Value, fn_name.clone());
            if let Some(def) = table.defs.get(&key) {
                semantic_deps.insert(key.clone(), def.semantic);
                if let Some(deps) = table.direct_deps.get(&key) {
                    classify_dep_refs(table, deps, &mut non_fn_queue, &mut transitive_queue);
                }
            }
        }

        // 5. Dynamically fired machines (`rule_hits` keys are `"Machine::rule"`).
        for rule_key in rule_hits.keys() {
            if let Some((machine_name, _)) = rule_key.split_once("::") {
                non_fn_queue.push((DeclNamespace::Machine, machine_name.to_owned()));
            }
        }

        // 6. Dynamically hit grammars (`"grammar::G::..."` OR `"G::..."`).
        for gram_key in grammar_hits.keys() {
            let stripped = gram_key.strip_prefix("grammar::").unwrap_or(gram_key.as_str());
            if let Some((gram_name, _)) = stripped.split_once("::") {
                non_fn_queue.push((DeclNamespace::Grammar, gram_name.to_owned()));
            }
        }

        // 7. Close over non-fn semantic declarations (`Machine`, `Grammar`, `Law`) — captures
        //    machine refinements, Tier B scanner machines, and negative rule dependencies.
        while let Some(key) = non_fn_queue.pop() {
            if semantic_deps.contains_key(&key) {
                continue;
            }
            if let Some(def) = table.defs.get(&key) {
                semantic_deps.insert(key.clone(), def.semantic);
                if let Some(deps) = table.direct_deps.get(&key) {
                    classify_dep_refs(table, deps, &mut non_fn_queue, &mut transitive_queue);
                }
            }
        }

        // 8. Record transitive digests for all referenced structural declarations (`Type`,
        //    `Effect`, `Mapping`) and synthesized helpers.
        for key in transitive_queue {
            if let Some(def) = table.defs.get(&key) {
                transitive_deps.insert(key, def.transitive);
            }
        }

        Self {
            test_digests,
            query_digests,
            consts_digest,
            semantic_deps,
            transitive_deps,
        }
    }

    /// Returns `true` iff every dependency recorded in this witness still matches `program` and
    /// its [`CoreDigestTable`].
    #[must_use]
    pub fn is_valid_against(&self, program: &CoreProgram, table: &CoreDigestTable) -> bool {
        self.is_valid_against_tests(program, &program.tests, table)
    }

    /// Returns `true` iff every dependency recorded in this witness still matches `base_program`
    /// with a single borrowed `test` (without cloning `base_program`).
    #[must_use]
    pub fn is_valid_against_test(
        &self,
        base_program: &CoreProgram,
        test: &crate::lang::core_ir::TestDecl,
        table: &CoreDigestTable,
    ) -> bool {
        self.is_valid_against_tests(base_program, std::slice::from_ref(test), table)
    }

    fn is_valid_against_tests(
        &self,
        program: &CoreProgram,
        tests: &[crate::lang::core_ir::TestDecl],
        table: &CoreDigestTable,
    ) -> bool {
        if self.test_digests.len() != tests.len()
            || self
                .test_digests
                .iter()
                .zip(tests)
                .any(|((name, digest), test)| {
                    name != &test.name || *digest != canon_core_test(test)
                })
        {
            return false;
        }
        if self.consts_digest != compute_consts_digest(program, table) {
            return false;
        }
        for (qname, expected_digest) in &self.query_digests {
            let Some(q) = program.queries.iter().find(|q| q.name == *qname) else {
                return false;
            };
            if canon_core_query(q) != *expected_digest {
                return false;
            }
        }
        for (key, expected_semantic) in &self.semantic_deps {
            let Some(def) = table.defs.get(key) else {
                return false;
            };
            if def.semantic != *expected_semantic {
                return false;
            }
        }
        for (key, expected_transitive) in &self.transitive_deps {
            let Some(def) = table.defs.get(key) else {
                return false;
            };
            if def.transitive != *expected_transitive {
                return false;
            }
        }
        true
    }

    /// Returns `true` iff any World-1 declaration or reachable World-2 query/test recorded in this
    /// [`CaseDepSet`] changed between baseline and `mutant_program` / `mutant_table` (conic
    /// mutation filter).
    ///
    /// When this returns `false`, the case is strictly outside the mutant's reverse dependency
    /// cone and cannot distinguish `mutant_program` from baseline.
    #[must_use]
    pub fn is_affected_by_world1(
        &self,
        mutant_program: &CoreProgram,
        mutant_table: &CoreDigestTable,
    ) -> bool {
        if self.consts_digest != compute_consts_digest(mutant_program, mutant_table) {
            return true;
        }
        for (qname, expected_digest) in &self.query_digests {
            let Some(q) = mutant_program.queries.iter().find(|q| q.name == *qname) else {
                return true;
            };
            if canon_core_query(q) != *expected_digest {
                return true;
            }
        }
        for (tname, expected_digest) in &self.test_digests {
            if let Some(t) = mutant_program.tests.iter().find(|t| t.name == *tname)
                && canon_core_test(t) != *expected_digest
            {
                return true;
            }
        }
        for (key, expected_semantic) in &self.semantic_deps {
            let Some(def) = mutant_table.defs.get(key) else {
                return true;
            };
            if def.semantic != *expected_semantic {
                return true;
            }
        }
        for (key, expected_transitive) in &self.transitive_deps {
            let Some(def) = mutant_table.defs.get(key) else {
                return true;
            };
            if def.transitive != *expected_transitive {
                return true;
            }
        }
        false
    }

    /// Exactly [`Self::is_affected_by_world1`], decided from a [`MutantFingerprint`] so the mutant's
    /// [`CoreProgram`] can already have been dropped.
    #[must_use]
    pub fn is_affected_by_fingerprint(&self, fp: &MutantFingerprint) -> bool {
        self.consts_digest != fp.consts_digest
            || self
                .query_digests
                .iter()
                .any(|(name, digest)| fp.query_digests.get(name) != Some(digest))
            || self
                .test_digests
                .iter()
                .any(|(name, digest)| fp.test_digests.get(name).is_some_and(|d| d != digest))
            || self
                .semantic_deps
                .iter()
                .any(|(key, digest)| fp.semantic_digest(key) != Some(*digest))
            || self
                .transitive_deps
                .iter()
                .any(|(key, digest)| fp.defs.get(key).map(|d| d.transitive) != Some(*digest))
    }
}

/// Digests of a mutated [`CoreProgram`] that campaign identity, witness lookup, and conic
/// filtering read, retained in place of the program itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutantFingerprint {
    /// World-1 digest of the mutant.
    pub world1_digest: ContentDigest,
    /// Canonical digest of the mutant's World-2 (`query`/`test`) declarations.
    pub world2_digest: ContentDigest,
    consts_digest: ContentDigest,
    query_digests: BTreeMap<String, ContentDigest>,
    test_digests: BTreeMap<String, ContentDigest>,
    defs: BTreeMap<DeclKey, FingerprintDef>,
}

/// Canonical digests of the named World-2 (`query`/`test`) declarations of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct World2Digests {
    queries: BTreeMap<String, ContentDigest>,
    tests: BTreeMap<String, ContentDigest>,
}

impl World2Digests {
    /// Digests every query and test of `program`; the first declaration of a name wins.
    #[must_use]
    pub fn from_program(program: &CoreProgram) -> Self {
        let mut queries = BTreeMap::new();
        for q in &program.queries {
            queries
                .entry(q.name.clone())
                .or_insert_with(|| canon_core_query(q));
        }
        let mut tests = BTreeMap::new();
        for t in &program.tests {
            tests
                .entry(t.name.clone())
                .or_insert_with(|| canon_core_test(t));
        }
        Self { queries, tests }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FingerprintDef {
    semantic: ContentDigest,
    transitive: ContentDigest,
}

impl MutantFingerprint {
    /// Extracts the fingerprint of `program`.
    #[must_use]
    pub fn from_program(program: &CoreProgram) -> Self {
        let computed;
        let table = if let Some(table) = program.digest_table_cached() {
            table
        } else {
            computed = program.digest_table();
            &computed
        };
        let World2Digests {
            queries: query_digests,
            tests: test_digests,
        } = World2Digests::from_program(program);
        Self {
            world1_digest: table.world1_digest,
            world2_digest: canon_world2_digest(program),
            consts_digest: compute_consts_digest(program, table),
            query_digests,
            test_digests,
            defs: table
                .defs
                .iter()
                .map(|(key, def)| {
                    let def = FingerprintDef {
                        semantic: def.semantic,
                        transitive: def.transitive,
                    };
                    (key.clone(), def)
                })
                .collect(),
        }
    }

    /// Digest of the World-2 declarations that differ from `base`.
    ///
    /// An edit to a declaration that the mutant inherits from `base` leaves the digest unchanged.
    #[must_use]
    pub fn world2_delta(&self, base: &World2Digests) -> ContentDigest {
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-dsl:v1:mutant-world2-delta\0");
        for (kind, before, after) in [
            (b"q", &base.queries, &self.query_digests),
            (b"t", &base.tests, &self.test_digests),
        ] {
            let names: BTreeSet<&String> = before.keys().chain(after.keys()).collect();
            for name in names {
                let digest = after.get(name);
                if before.get(name) == digest {
                    continue;
                }
                h.update(kind);
                update_len_prefixed(&mut h, name.as_bytes());
                h.update(&[u8::from(digest.is_some())]);
                if let Some(digest) = digest {
                    h.update(digest.as_bytes());
                }
            }
        }
        ContentDigest::from_bytes(*h.finalize().as_bytes())
    }

    /// Local semantic digest of declaration `key`, if the mutant declares it.
    #[must_use]
    pub fn semantic_digest(&self, key: &DeclKey) -> Option<ContentDigest> {
        self.defs.get(key).map(|def| def.semantic)
    }
}

/// Result of conic mutation filtering over a set of baseline cases with [`CaseDepSet`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConicFilterResult {
    /// Case IDs whose [`CaseDepSet`] intersects the mutant's changed declarations (must run).
    pub in_cone: Vec<String>,
    /// Case IDs strictly outside the mutant's changed cone (provably unaffected).
    pub out_of_cone: Vec<String>,
}

/// Partition `ordered_case_ids` into in-cone and out-of-cone candidates for `mutant_program`
///. Any case without a recorded [`CaseDepSet`] is conservatively placed in `in_cone`.
#[must_use]
pub fn filter_cases_in_cone(
    ordered_case_ids: &[String],
    case_dep_sets: &BTreeMap<String, CaseDepSet>,
    mutant_program: &CoreProgram,
    mutant_table: &CoreDigestTable,
) -> ConicFilterResult {
    let mut in_cone = Vec::new();
    let mut out_of_cone = Vec::new();
    for id in ordered_case_ids {
        match case_dep_sets.get(id) {
            Some(dep_set) if !dep_set.is_affected_by_world1(mutant_program, mutant_table) => {
                out_of_cone.push(id.clone());
            }
            _ => in_cone.push(id.clone()),
        }
    }
    ConicFilterResult {
        in_cone,
        out_of_cone,
    }
}

/// Persisted witness proving a mutant was killed by a specific case under two same-path outcomes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantKillWitness {
    /// Human-readable mutant identifier (informational; lookup key uses content digests).
    pub mutant_id: String,
    /// Baseline World-1 [`CoreDigestTable::world1_digest`].
    pub baseline_world1_digest: ContentDigest,
    /// Mutant World-1 [`CoreDigestTable::world1_digest`].
    pub mutant_world1_digest: ContentDigest,
    /// Canonical digest of the mutant's World-2 (`query`/`test`) declarations.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mutant_world2_digest: Option<ContentDigest>,
    /// Stable identifier of the killing corpus case.
    pub killer_case_id: String,
    /// Additional CoreEval-verified killing corpus case IDs (for deterministic warm-cache
    /// kill-matrix & Ammann/Kurtz dynamic dominator stability).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_killer_case_ids: Vec<String>,
    /// Content digest of the `Holds` baseline corpus for which `extra_killer_case_ids` and
    /// `kill_matrix_complete` were verified on `leg` (prevents stale secondary killers after edits).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extra_killers_corpus_digest: Option<ContentDigest>,
    /// `true` iff every in-cone `Holds` corpus vector was evaluated on `leg` without non-decisive
    /// outcomes (sound completeness flag for dynamic mutant dominators).
    #[serde(default)]
    pub kill_matrix_complete: bool,
    /// Evaluation leg on which both outcomes were observed (e.g. `"core-eval"`).
    pub leg: String,
    /// Canonical baseline outcome for `killer_case_id` on `leg`.
    pub baseline_outcome: String,
    /// Canonical mutant outcome for `killer_case_id` on `leg` (must differ from baseline).
    pub mutant_outcome: String,
    /// Optional content digest of the killer case's [`CaseDepSet`] blob.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub killer_dep_set_digest: Option<ContentDigest>,
}

impl MutantKillWitness {
    /// Constructs the content-addressed [`CacheKey`] for a mutant kill witness keyed strictly by
    /// `(toolchain, baseline_world1, mutant_world1, mutant_world2, leg, corpus_digest)`.
    #[must_use]
    pub fn cache_key(
        toolchain: ToolchainId,
        baseline_world1: ContentDigest,
        mutant_world1: ContentDigest,
        mutant_world2: ContentDigest,
        leg: &str,
        corpus_digest: ContentDigest,
    ) -> CacheKey {
        MutantKillWitnessKey {
            baseline_world1,
            mutant_world1,
            mutant_world2,
            leg,
            corpus_digest,
        }
        .to_cache_key(toolchain)
    }

    /// Persists this kill witness to `cache` under an RAII GC lease.
    ///
    /// # Errors
    /// Returns [`CacheError`] if serialization or storage fails, or if `baseline_outcome ==
    /// mutant_outcome` (not a valid kill witness).
    pub fn store(
        &self,
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
    ) -> Result<ContentDigest, CacheError> {
        if self.baseline_outcome == self.mutant_outcome {
            return Err(CacheError::Integrity(format!(
                "invalid kill witness for `{}`: baseline and mutant outcomes are identical",
                self.mutant_id
            )));
        }
        let payload =
            serde_json::to_vec(self).map_err(|e| CacheError::Serialization(e.to_string()))?;
        let refs: Vec<ContentDigest> = self.killer_dep_set_digest.into_iter().collect();
        let corpus_digest = self
            .extra_killers_corpus_digest
            .unwrap_or_else(|| ContentDigest::from_bytes([0u8; 32]));
        let mutant_world2 = self
            .mutant_world2_digest
            .unwrap_or_else(|| ContentDigest::from_bytes([0u8; 32]));
        let key = Self::cache_key(
            toolchain.clone(),
            self.baseline_world1_digest,
            self.mutant_world1_digest,
            mutant_world2,
            &self.leg,
            corpus_digest,
        );
        let lease = cache.acquire_lease(MUTANT_KILL_REF_NAMESPACE)?;
        let digest = cache.put_blob(
            CacheArtifactKind::MutantKillWitness,
            MUTANT_KILL_SCHEMA,
            &refs,
            &payload,
        )?;
        cache.put_ref(MUTANT_KILL_REF_NAMESPACE, &key, digest)?;
        drop(lease);
        Ok(digest)
    }

    /// Looks up a previously stored [`MutantKillWitness`] for `(baseline_world1, mutant_world1,
    /// mutant_world2, leg, corpus_digest)`.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage or integrity failure.
    pub fn lookup(
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        baseline_world1: ContentDigest,
        mutant_world1: ContentDigest,
        mutant_world2: ContentDigest,
        leg: &str,
        corpus_digest: ContentDigest,
    ) -> Result<Option<Self>, CacheError> {
        let key = Self::cache_key(
            toolchain.clone(),
            baseline_world1,
            mutant_world1,
            mutant_world2,
            leg,
            corpus_digest,
        );
        let Some(digest) = read_ref(cache, MUTANT_KILL_REF_NAMESPACE, &key)? else {
            return Ok(None);
        };
        let Some(blob) = read_blob(cache, &digest)? else {
            return Ok(None);
        };
        if blob.kind != CacheArtifactKind::MutantKillWitness || blob.schema != MUTANT_KILL_SCHEMA {
            return Ok(None);
        }
        let Ok(witness) = serde_json::from_slice::<Self>(&blob.payload) else {
            return Ok(None);
        };
        let payload_corpus = witness
            .extra_killers_corpus_digest
            .unwrap_or_else(|| ContentDigest::from_bytes([0u8; 32]));
        let payload_w2 = witness
            .mutant_world2_digest
            .unwrap_or_else(|| ContentDigest::from_bytes([0u8; 32]));
        if witness.baseline_world1_digest == baseline_world1
            && witness.mutant_world1_digest == mutant_world1
            && payload_w2 == mutant_world2
            && witness.leg == leg
            && payload_corpus == corpus_digest
            && witness.baseline_outcome != witness.mutant_outcome
        {
            Ok(Some(witness))
        } else {
            Ok(None)
        }
    }
}

/// Upper bound on the cases that one kill index entry names.
pub const MAX_INDEXED_KILLERS: usize = 8;

/// Corpus case at the content under which it killed a mutant.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KillerCase {
    /// Stable identifier of the case.
    pub id: String,
    /// Digest of the case and its baseline outcome.
    pub digest: ContentDigest,
}

/// Kill of one mutant by one case, valid for every corpus that contains the case unchanged.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantCaseKill {
    /// Killing case.
    pub killer: KillerCase,
    /// Canonical baseline outcome of the case.
    pub baseline_outcome: String,
    /// Canonical mutant outcome of the case (must differ from the baseline).
    pub mutant_outcome: String,
}

fn put_kill_record<T: Serialize>(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
    value: &T,
) -> Result<(), CacheError> {
    let payload =
        serde_json::to_vec(value).map_err(|e| CacheError::Serialization(e.to_string()))?;
    let digest = cache.put_blob(
        CacheArtifactKind::MutantKillWitness,
        key.schema_version,
        &[],
        &payload,
    )?;
    cache.put_ref(key.domain, key, digest)
}

fn read_kill_record<T: serde::de::DeserializeOwned>(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
) -> Result<Option<T>, CacheError> {
    let Some(digest) = read_ref(cache, key.domain, key)? else {
        return Ok(None);
    };
    Ok(read_blob(cache, &digest)?
        .filter(|blob| {
            blob.kind == CacheArtifactKind::MutantKillWitness && blob.schema == key.schema_version
        })
        .and_then(|blob| serde_json::from_slice(&blob.payload).ok()))
}

impl MutantCaseKill {
    fn key<'a>(mutant: &MutantKillIndexKey<'a>, killer: &KillerCase) -> MutantCaseKillKey<'a> {
        MutantCaseKillKey {
            mutant: *mutant,
            case_digest: killer.digest,
        }
    }

    /// Persists `kills` of `mutant` and puts their cases first in its killer index, which keeps
    /// at most [`MAX_INDEXED_KILLERS`] distinct cases.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage failure, or if a kill has identical outcomes.
    pub fn record(
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        mutant: &MutantKillIndexKey<'_>,
        kills: &[Self],
    ) -> Result<(), CacheError> {
        if let Some(kill) = kills
            .iter()
            .find(|kill| kill.baseline_outcome == kill.mutant_outcome)
        {
            return Err(CacheError::Integrity(format!(
                "invalid kill by `{}`: baseline and mutant outcomes are identical",
                kill.killer.id
            )));
        }
        let index_key = mutant.to_cache_key(toolchain.clone());
        let known: Vec<KillerCase> = read_kill_record(cache, &index_key)?.unwrap_or_default();
        let mut index: Vec<KillerCase> = Vec::with_capacity(MAX_INDEXED_KILLERS);
        for killer in kills.iter().map(|kill| &kill.killer).chain(&known) {
            if index.len() < MAX_INDEXED_KILLERS && !index.contains(killer) {
                index.push(killer.clone());
            }
        }
        let lease = cache.acquire_lease(MutantKillIndexKey::DOMAIN)?;
        for kill in kills.iter().filter(|kill| index.contains(&kill.killer)) {
            let key = Self::key(mutant, &kill.killer).to_cache_key(toolchain.clone());
            if read_ref(cache, key.domain, &key)?.is_none() || !known.contains(&kill.killer) {
                put_kill_record(cache, &key, kill)?;
            }
        }
        if index != known {
            put_kill_record(cache, &index_key, &index)?;
        }
        drop(lease);
        Ok(())
    }

    /// Loads the indexed kills of `mutant` whose case satisfies `is_current`, in index order.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage failure.
    pub fn current(
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        mutant: &MutantKillIndexKey<'_>,
        is_current: impl Fn(&KillerCase) -> bool,
    ) -> Result<Vec<Self>, CacheError> {
        let index: Vec<KillerCase> =
            read_kill_record(cache, &mutant.to_cache_key(toolchain.clone()))?.unwrap_or_default();
        let mut kills = Vec::new();
        for killer in index.iter().filter(|killer| is_current(killer)) {
            let key = Self::key(mutant, killer).to_cache_key(toolchain.clone());
            kills.extend(read_kill_record::<Self>(cache, &key)?.filter(|kill| {
                kill.killer == *killer && kill.baseline_outcome != kill.mutant_outcome
            }));
        }
        Ok(kills)
    }
}

/// Typed outcome of one curated mutant. Expectation-dependent grading (`expect_survive`, pinned
/// refusal codes) is never stored, so a reader must recompute it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CuratedMutantCacheEntry {
    /// A corpus case distinguished the mutant.
    Killed {
        /// Both same-path outcomes and the verified kill matrix.
        witness: Box<MutantKillWitness>,
        /// Diagnostic detail.
        detail: String,
    },
    /// The checker refused the mutant.
    StaticRefused {
        /// Canonical refusal code.
        code: String,
        /// Diagnostic detail.
        detail: String,
    },
    /// The mutant does not parse.
    NonViable {
        /// Diagnostic detail.
        detail: String,
    },
    /// No corpus case distinguished the mutant.
    Survived,
    /// The first undecided case exhausted an evaluation budget.
    BudgetExceeded {
        /// Exhausted budget.
        reason: String,
        /// Diagnostic detail.
        detail: String,
    },
    /// The first undecided case had no comparable outcome.
    Inconclusive {
        /// Graded status.
        status: String,
        /// Diagnostic detail.
        detail: String,
    },
    /// A case of the checked mutant ended in [`EvalOutcome::SoundnessFault`], given by the case and
    /// the reason. A defect of Kayo is no outcome of the mutant, so this one has no encoding and
    /// [`CuratedMutantRecord::store`] fails on it.
    #[serde(skip)]
    SoundnessFault(String),
}

/// Stored [`CuratedMutantCacheEntry`] with the campaign state a later run needs to reuse it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CuratedMutantRecord {
    /// World-1 and World-2 digests of the elaborated mutant; absent when it never elaborated.
    pub mutant_worlds: Option<(ContentDigest, ContentDigest)>,
    /// Whether native kill-matrix hunting already ran, or cannot apply, for this mutant.
    pub hunt_settled: bool,
    /// Typed outcome.
    pub entry: CuratedMutantCacheEntry,
}

impl CuratedMutantRecord {
    fn matches(&self, key: &CuratedMutantCacheKey<'_>) -> bool {
        let CuratedMutantCacheEntry::Killed { witness, .. } = &self.entry else {
            return true;
        };
        witness.baseline_world1_digest == key.baseline_world1
            && witness.extra_killers_corpus_digest == Some(key.corpus_digest)
            && witness.leg == key.leg
            && witness.baseline_outcome != witness.mutant_outcome
            && self.mutant_worlds
                == witness
                    .mutant_world2_digest
                    .map(|world2| (witness.mutant_world1_digest, world2))
    }

    /// Persists this record under `key`.
    ///
    /// # Errors
    /// Returns [`CacheError`] if serialization or storage fails, or if a kill witness contradicts
    /// `key`.
    pub fn store(
        &self,
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        key: &CuratedMutantCacheKey<'_>,
    ) -> Result<ContentDigest, CacheError> {
        if !self.matches(key) {
            return Err(CacheError::Integrity(
                "curated mutant kill witness does not match its cache key".to_owned(),
            ));
        }
        let payload =
            serde_json::to_vec(self).map_err(|e| CacheError::Serialization(e.to_string()))?;
        let lease = cache.acquire_lease(CuratedMutantCacheKey::DOMAIN)?;
        let digest = cache.put_blob(
            CacheArtifactKind::OutcomeRecord,
            CuratedMutantCacheKey::SCHEMA,
            &[],
            &payload,
        )?;
        cache.put_ref(
            CuratedMutantCacheKey::DOMAIN,
            &key.to_cache_key(toolchain.clone()),
            digest,
        )?;
        drop(lease);
        Ok(digest)
    }

    /// Looks up the record stored under `key`; a corrupt or contradictory record is a miss.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage failure.
    pub fn lookup(
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        key: &CuratedMutantCacheKey<'_>,
    ) -> Result<Option<Self>, CacheError> {
        let cache_key = key.to_cache_key(toolchain.clone());
        let Some(digest) = read_ref(cache, CuratedMutantCacheKey::DOMAIN, &cache_key)? else {
            return Ok(None);
        };
        let Some(blob) = read_blob(cache, &digest)? else {
            return Ok(None);
        };
        if blob.kind != CacheArtifactKind::OutcomeRecord
            || blob.schema != CuratedMutantCacheKey::SCHEMA
        {
            return Ok(None);
        }
        Ok(serde_json::from_slice::<Self>(&blob.payload)
            .ok()
            .filter(|record| record.matches(key)))
    }
}

/// Reproducible outcome of an automatic mutant that no replayed corpus case killed, stored as an
/// outcome record under [`AutoNonKillKey`](crate::lang::cache::AutoNonKillKey).
///
/// Reachability (`unreached`, `coverage_lies`) is never stored, so a reader must recompute it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AutoNonKill {
    /// Every replayed case completed with its baseline outcome.
    Survived,
    /// Every undecided case exhausted a normative evaluation limit.
    Incomplete {
        /// Diagnostic detail of the first undecided case.
        detail: String,
    },
}

/// Persisted evaluation outcome witness linked to its [`CaseDepSet`] blob via CAS `refs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseOutcomeWitness {
    /// Deterministic formatted summary of the [`EvalOutcome`].
    pub outcome_summary: String,
    /// `true` when evaluation ended in [`EvalOutcome::Refused`].
    pub is_refused: bool,
    /// Refusal reason string when `is_refused` is `true`.
    pub refusal_reason: Option<String>,
    /// Content digest of the companion [`CaseDepSet`] blob (also recorded in CAS `refs`).
    pub dep_set_digest: ContentDigest,
    /// Dynamic machine rule hit counts (`"Machine::rule"` -> count).
    pub rule_hits: BTreeMap<String, usize>,
    /// Dynamic function call hit counts (`"fn_name"` -> count).
    pub fn_hits: BTreeMap<String, usize>,
    /// Dynamic grammar production hit counts.
    pub grammar_hits: BTreeMap<String, usize>,
}

impl CaseOutcomeWitness {
    /// Builds the content-addressed [`CacheKey`] for looking up a witness by `case_id` under
    /// `toolchain` and `limits`.
    #[must_use]
    pub fn cache_key(toolchain: ToolchainId, case_id: &str, limits: NormativeLimits) -> CacheKey {
        CaseOutcomeWitnessKey { case_id, limits }.to_cache_key(toolchain)
    }
}

/// Result returned by [`eval_program_cached`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CachedCaseOutcome {
    /// Cached or freshly evaluated outcome witness.
    pub witness: CaseOutcomeWitness,
    /// Dependency set backing `witness`.
    pub dep_set: CaseDepSet,
    /// `true` when served directly from `ArtifactCache` without re-evaluating `program`.
    pub cache_hit: bool,
    /// Content digest of the stored [`CaseDepSet`] blob.
    pub dep_set_digest: ContentDigest,
    /// Content digest of the stored [`CaseOutcomeWitness`] blob.
    pub outcome_digest: ContentDigest,
}

/// Deterministic summary string for an [`EvalOutcome`] (canonical value encoding, zero `Debug`).
#[must_use]
pub fn format_outcome_summary(outcome: &EvalOutcome) -> String {
    match outcome {
        EvalOutcome::Finished(val) => {
            format!("Finished({})", crate::lang::compare::canonicalize_val_typed(val))
        }
        EvalOutcome::Refused(reason) => format!("Refused({reason})"),
        EvalOutcome::Incomplete { reason } => format!("Incomplete({reason})"),
        EvalOutcome::SoundnessFault { reason } => format!("SoundnessFault({reason})"),
    }
}

/// Evaluates `program` against `cache`, reusing a previously stored [`CaseOutcomeWitness`]
/// whenever its [`CaseDepSet`] remains valid against `program.digest_table()` — even if the
/// global `program.semantic_digest` changed due to an out-of-cone or dead-branch edit!
///
/// # Errors
/// Returns [`CacheError`] on storage, integrity, or serialization failure.
pub fn eval_program_cached(
    program: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
) -> Result<CachedCaseOutcome, CacheError> {
    eval_program_cached_with_limits(program, cache, toolchain, case_id, NormativeLimits::DEFAULT)
}

/// Like [`eval_program_cached`], evaluating and keying under explicit normative `limits`.
///
/// # Errors
/// Returns [`CacheError`] on storage, integrity, or serialization failure.
pub fn eval_program_cached_with_limits(
    program: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<CachedCaseOutcome, CacheError> {
    let table = program.digest_table();
    let key = CaseOutcomeWitness::cache_key(toolchain.clone(), case_id, limits);

    if let Some(outcome_digest) = read_ref(cache, CASE_WITNESS_REF_NAMESPACE, &key)?
        && let Some(outcome_blob) = read_blob(cache, &outcome_digest)?
        && outcome_blob.kind == CacheArtifactKind::OutcomeRecord
        && outcome_blob.schema == CASE_WITNESS_SCHEMA
        && let Ok(witness) = serde_json::from_slice::<CaseOutcomeWitness>(&outcome_blob.payload)
        && let Some(dep_blob) = read_blob(cache, &witness.dep_set_digest)?
        && dep_blob.kind == CacheArtifactKind::DepSet
        && dep_blob.schema == CASE_DEPSET_SCHEMA
        && let Ok(dep_set) = serde_json::from_slice::<CaseDepSet>(&dep_blob.payload)
        && dep_set.is_valid_against(program, &table)
    {
        let dep_set_digest = witness.dep_set_digest;
        return Ok(CachedCaseOutcome {
            witness,
            dep_set,
            cache_hit: true,
            dep_set_digest,
            outcome_digest,
        });
    }

    let (outcomes, rule_hits, fn_hits, grammar_hits) =
        eval_all_tests_with_coverage_and_limits(program, &BTreeMap::new(), limits);
    let dep_set = CaseDepSet::from_eval(program, &table, &rule_hits, &fn_hits, &grammar_hits);

    let cache = outcomes
        .iter()
        .fold(cache, |cache, (_, outcome)| coverage_cache(cache, outcome));
    let first_refusal = outcomes.iter().find_map(|(_, o)| match o {
        EvalOutcome::Refused(reason) => Some(reason.clone()),
        EvalOutcome::Finished(_)
        | EvalOutcome::Incomplete { .. }
        | EvalOutcome::SoundnessFault { .. } => None,
    });
    let (is_refused, refusal_reason) = match first_refusal {
        Some(reason) => (true, Some(reason)),
        None => (false, None),
    };
    let outcome_summary = if outcomes.len() <= 1 {
        outcomes
            .first()
            .map_or_else(|| "Finished(Unit)".to_owned(), |(_, o)| format_outcome_summary(o))
    } else {
        let parts: Vec<String> = outcomes
            .iter()
            .map(|(name, o)| format!("{name}={}", format_outcome_summary(o)))
            .collect();
        format!("Tests([{}])", parts.join(", "))
    };

    let dep_bytes =
        serde_json::to_vec(&dep_set).map_err(|e| CacheError::Serialization(e.to_string()))?;

    let lease = cache.acquire_lease(CASE_WITNESS_REF_NAMESPACE)?;
    let dep_set_digest = cache.put_blob(
        CacheArtifactKind::DepSet,
        CASE_DEPSET_SCHEMA,
        &[],
        &dep_bytes,
    )?;

    let witness = CaseOutcomeWitness {
        outcome_summary,
        is_refused,
        refusal_reason,
        dep_set_digest,
        rule_hits,
        fn_hits,
        grammar_hits,
    };
    let witness_bytes =
        serde_json::to_vec(&witness).map_err(|e| CacheError::Serialization(e.to_string()))?;
    let outcome_digest = cache.put_blob(
        CacheArtifactKind::OutcomeRecord,
        CASE_WITNESS_SCHEMA,
        &[dep_set_digest],
        &witness_bytes,
    )?;
    cache.put_ref(CASE_WITNESS_REF_NAMESPACE, &key, outcome_digest)?;
    drop(lease);

    Ok(CachedCaseOutcome {
        witness,
        dep_set,
        cache_hit: false,
        dep_set_digest,
        outcome_digest,
    })
}

/// Persisted per-case dense semantic coverage witness linked to its [`CaseDepSet`] via CAS `refs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseRichCoverageWitness {
    /// Content digest of the companion [`CaseDepSet`] blob.
    pub dep_set_digest: ContentDigest,
    /// Deterministic formatted summary of the [`EvalOutcome`].
    pub outcome_summary: String,
    /// Rich depth-1 + depth-2 semantic coverage summary.
    pub coverage: crate::lang::coverage::RichCaseCoverage,
}

/// On-disk form of [`CaseRichCoverageWitness`]: coverage as dense counters over a schema universe.
#[derive(Serialize, Deserialize)]
struct PersistedCoverageWitness {
    dep_set_digest: ContentDigest,
    outcome_summary: String,
    coverage: crate::lang::coverage::DenseCaseCoverage,
}

impl CaseRichCoverageWitness {
    /// Builds the content-addressed [`CacheKey`] for a rich coverage witness of `case_id`
    /// written against the dense universe of `schema` under `limits`.
    #[must_use]
    pub fn cache_key(
        toolchain: ToolchainId,
        case_id: &str,
        schema: &crate::lang::coverage::CoverageSchema,
        limits: NormativeLimits,
    ) -> CacheKey {
        CaseRichCoverageKey {
            case_id,
            schema_dense_digest: schema.dense_digest(),
            limits,
        }
        .to_cache_key(toolchain)
    }

    /// Encodes this witness as postcard with dense counters over `schema`.
    ///
    /// # Errors
    /// Returns [`CacheError::Serialization`] if postcard encoding fails.
    pub fn to_postcard(
        &self,
        schema: &crate::lang::coverage::CoverageSchema,
    ) -> Result<Vec<u8>, CacheError> {
        postcard::to_stdvec(&PersistedCoverageWitness {
            dep_set_digest: self.dep_set_digest,
            outcome_summary: self.outcome_summary.clone(),
            coverage: self.coverage.to_dense(schema),
        })
        .map_err(|e| CacheError::Serialization(e.to_string()))
    }

    /// Decodes a postcard witness written against `schema`;
    /// `None` when the bytes are invalid or were written against another universe.
    #[must_use]
    pub fn from_postcard(
        bytes: &[u8],
        schema: &crate::lang::coverage::CoverageSchema,
    ) -> Option<Self> {
        let p: PersistedCoverageWitness = postcard::from_bytes(bytes).ok()?;
        Some(Self {
            dep_set_digest: p.dep_set_digest,
            outcome_summary: p.outcome_summary,
            coverage: crate::lang::coverage::RichCaseCoverage::from_dense(&p.coverage, schema)?,
        })
    }
}

/// Looks up a cached [`CaseRichCoverageWitness`] + [`CaseDepSet`] for a single borrowed
/// [`crate::lang::core_ir::TestDecl`] against `base_program` without evaluating on miss.
///
/// `schema` must be the coverage schema of `base_program`;
/// a witness written against another universe is a miss.
///
/// # Errors
/// Returns [`CacheError`] on storage or integrity failure.
#[expect(
    clippy::too_many_arguments,
    reason = "every argument is part of the witness identity or its validation"
)]
pub fn lookup_test_rich_coverage_cached(
    base_program: &CoreProgram,
    table: &CoreDigestTable,
    test: &crate::lang::core_ir::TestDecl,
    schema: &crate::lang::coverage::CoverageSchema,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<Option<(CaseRichCoverageWitness, CaseDepSet)>, CacheError> {
    let key = CaseRichCoverageWitness::cache_key(toolchain.clone(), case_id, schema, limits);
    if let Some(cov_digest) = read_ref(cache, CASE_COVERAGE_REF_NAMESPACE, &key)?
        && let Some(cov_blob) = read_blob(cache, &cov_digest)?
        && cov_blob.kind == CacheArtifactKind::CaseCoverage
        && cov_blob.schema == CASE_COVERAGE_SCHEMA
        && let Some(witness) = CaseRichCoverageWitness::from_postcard(&cov_blob.payload, schema)
        && let Some(dep_blob) = read_blob(cache, &witness.dep_set_digest)?
        && dep_blob.kind == CacheArtifactKind::DepSet
        && dep_blob.schema == CASE_DEPSET_SCHEMA
        && let Ok(dep_set) = serde_json::from_slice::<CaseDepSet>(&dep_blob.payload)
        && dep_set.is_valid_against_test(base_program, test, table)
    {
        return Ok(Some((witness, dep_set)));
    }
    Ok(None)
}

/// Persists a freshly evaluated `(outcome, coverage)` pair for a single borrowed `test` into CAS
/// as a [`CaseRichCoverageWitness`] linked to its [`CaseDepSet`].
///
/// # Errors
/// Returns [`CacheError`] on storage or serialization failure.
#[expect(clippy::too_many_arguments, reason = "persists pinned test evaluation witness and depset into CAS")]
pub fn store_test_rich_coverage_cached(
    base_program: &CoreProgram,
    table: &CoreDigestTable,
    test: &crate::lang::core_ir::TestDecl,
    outcome: &crate::lang::core_eval::EvalOutcome,
    coverage: crate::lang::coverage::RichCaseCoverage,
    schema: &crate::lang::coverage::CoverageSchema,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<(CaseRichCoverageWitness, CaseDepSet), CacheError> {
    let cache = coverage_cache(cache, outcome);
    store_coverage_summary(
        base_program,
        table,
        test,
        format_outcome_summary(outcome),
        coverage,
        schema,
        cache,
        toolchain,
        case_id,
        limits,
    )
}

/// The cache for a result of `outcome`. Only a value or a refusal is stored.
fn coverage_cache<'a>(
    cache: &'a dyn ArtifactCache,
    outcome: &EvalOutcome,
) -> &'a dyn ArtifactCache {
    match outcome {
        EvalOutcome::Incomplete { .. } | EvalOutcome::SoundnessFault { .. } => {
            &crate::lang::cache::NoopCache
        }
        EvalOutcome::Finished(_) | EvalOutcome::Refused(_) => cache,
    }
}

/// Stores a rich witness together with the evaluator's formatted outcome.
///
/// # Errors
/// Returns storage or serialization errors from the artifact cache.
#[expect(
    clippy::too_many_arguments,
    reason = "same inputs as store_test_rich_coverage_cached"
)]
pub fn store_coverage_summary(
    base_program: &CoreProgram,
    table: &CoreDigestTable,
    test: &crate::lang::core_ir::TestDecl,
    outcome_summary: String,
    coverage: crate::lang::coverage::RichCaseCoverage,
    schema: &crate::lang::coverage::CoverageSchema,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<(CaseRichCoverageWitness, CaseDepSet), CacheError> {
    let rule_hits_usize: BTreeMap<String, usize> = coverage
        .rule_fired
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    let fn_hits_usize: BTreeMap<String, usize> = coverage
        .fn_hits
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    let mut grammar_hits_usize: BTreeMap<String, usize> = coverage
        .grammar_label_hits
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    for (k, &v) in &coverage.grammar_parse_hits {
        grammar_hits_usize.entry(k.clone()).or_insert(v as usize);
    }
    let dep_set = CaseDepSet::from_eval_for_test(
        base_program,
        test,
        table,
        &rule_hits_usize,
        &fn_hits_usize,
        &grammar_hits_usize,
    );
    store_coverage_witness(
        dep_set,
        outcome_summary,
        coverage,
        schema,
        cache,
        toolchain,
        case_id,
        limits,
    )
}

/// Store a coverage witness with dependencies chosen for the producing evaluator.
///
/// The coverage is persisted as dense counters over `schema`,
/// which must be the coverage schema of the program the witness belongs to.
///
/// # Errors
/// Returns storage or serialization errors from the artifact cache.
#[expect(
    clippy::too_many_arguments,
    reason = "every argument is part of the witness or its identity"
)]
pub fn store_coverage_witness(
    dep_set: CaseDepSet,
    outcome_summary: String,
    coverage: crate::lang::coverage::RichCaseCoverage,
    schema: &crate::lang::coverage::CoverageSchema,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<(CaseRichCoverageWitness, CaseDepSet), CacheError> {
    let key = CaseRichCoverageWitness::cache_key(toolchain.clone(), case_id, schema, limits);
    let dep_bytes =
        serde_json::to_vec(&dep_set).map_err(|e| CacheError::Serialization(e.to_string()))?;

    let lease = cache.acquire_lease(CASE_COVERAGE_REF_NAMESPACE)?;
    let dep_set_digest = cache.put_blob(
        CacheArtifactKind::DepSet,
        CASE_DEPSET_SCHEMA,
        &[],
        &dep_bytes,
    )?;
    let witness = CaseRichCoverageWitness {
        dep_set_digest,
        outcome_summary,
        coverage,
    };
    let witness_bytes = witness.to_postcard(schema)?;
    let cov_digest = cache.put_blob(
        CacheArtifactKind::CaseCoverage,
        CASE_COVERAGE_SCHEMA,
        &[dep_set_digest],
        &witness_bytes,
    )?;
    cache.put_ref(CASE_COVERAGE_REF_NAMESPACE, &key, cov_digest)?;
    drop(lease);
    Ok((witness, dep_set))
}

/// Evaluates a single borrowed [`crate::lang::core_ir::TestDecl`] against a pinned
/// `base_program` using a prebuilt `Arc<CoverageSchema>` and `table` (ZERO World-1 cloning and
/// ZERO per-case `CoverageSchema` rebuilds!), reusing a cached [`CaseRichCoverageWitness`] +
/// [`CaseDepSet`] whenever its [`CaseDepSet`] remains valid (early cutoff!).
///
/// # Errors
/// Returns [`CacheError`] on storage, integrity, or serialization failure.
#[expect(clippy::too_many_arguments, reason = "takes pinned program, table, test, shared schema, hooks, cache, toolchain, and case_id")]
pub fn eval_test_rich_coverage_cached(
    base_program: &CoreProgram,
    table: &CoreDigestTable,
    test: &crate::lang::core_ir::TestDecl,
    schema: &std::sync::Arc<crate::lang::coverage::CoverageSchema>,
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
) -> Result<(CaseRichCoverageWitness, CaseDepSet, bool), CacheError> {
    eval_test_rich_coverage_cached_with_limits(
        base_program,
        table,
        test,
        schema,
        wasm_hooks,
        cache,
        toolchain,
        case_id,
        NormativeLimits::DEFAULT,
    )
}

/// Like [`eval_test_rich_coverage_cached`], evaluating and keying under explicit normative
/// `limits`.
///
/// # Errors
/// Returns [`CacheError`] on storage, integrity, or serialization failure.
#[expect(
    clippy::too_many_arguments,
    reason = "same inputs as eval_test_rich_coverage_cached plus the normative limits"
)]
pub fn eval_test_rich_coverage_cached_with_limits(
    base_program: &CoreProgram,
    table: &CoreDigestTable,
    test: &crate::lang::core_ir::TestDecl,
    schema: &std::sync::Arc<crate::lang::coverage::CoverageSchema>,
    wasm_hooks: &BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
    limits: NormativeLimits,
) -> Result<(CaseRichCoverageWitness, CaseDepSet, bool), CacheError> {
    let hooks = crate::lang::cache::compute_hooks_digest(wasm_hooks);
    let case_id = &format!("{hooks}::{case_id}");
    let schema = if schema.matches_program(base_program) {
        std::sync::Arc::clone(schema)
    } else {
        std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(base_program))
    };
    if let Some((witness, dep_set)) = lookup_test_rich_coverage_cached(
        base_program,
        table,
        test,
        &schema,
        cache,
        toolchain,
        case_id,
        limits,
    )? {
        return Ok((witness, dep_set, true));
    }

    let (outcome, coverage) = crate::lang::core_eval::eval_test_with_schema_and_limits(
        base_program,
        test,
        &schema,
        wasm_hooks,
        limits,
    );
    let (witness, dep_set) = store_test_rich_coverage_cached(
        base_program,
        table,
        test,
        &outcome,
        coverage,
        &schema,
        cache,
        toolchain,
        case_id,
        limits,
    )?;
    Ok((witness, dep_set, false))
}

/// Evaluates `program` with dense [`crate::lang::coverage::RichCaseCoverage`], reusing a cached
/// [`CaseRichCoverageWitness`] whenever its [`CaseDepSet`] remains valid against `program`
/// (preserving early cutoff when unrelated World-1 functions or World-2 `format` policies change!).
///
/// # Errors
/// Returns [`CacheError`] on storage, integrity, or serialization failure.
pub fn eval_program_rich_coverage_cached(
    program: &CoreProgram,
    cache: &dyn ArtifactCache,
    toolchain: &ToolchainId,
    case_id: &str,
) -> Result<(CaseRichCoverageWitness, bool), CacheError> {
    let table = program.digest_table();
    let schema = crate::lang::coverage::CoverageSchema::from_program(program);
    let key = CaseRichCoverageWitness::cache_key(
        toolchain.clone(),
        case_id,
        &schema,
        NormativeLimits::DEFAULT,
    );

    if let Some(cov_digest) = read_ref(cache, CASE_COVERAGE_REF_NAMESPACE, &key)?
        && let Some(cov_blob) = read_blob(cache, &cov_digest)?
        && cov_blob.kind == CacheArtifactKind::CaseCoverage
        && cov_blob.schema == CASE_COVERAGE_SCHEMA
        && let Some(witness) = CaseRichCoverageWitness::from_postcard(&cov_blob.payload, &schema)
        && let Some(dep_blob) = read_blob(cache, &witness.dep_set_digest)?
        && dep_blob.kind == CacheArtifactKind::DepSet
        && dep_blob.schema == CASE_DEPSET_SCHEMA
        && let Ok(dep_set) = serde_json::from_slice::<CaseDepSet>(&dep_blob.payload)
        && dep_set.is_valid_against(program, &table)
    {
        return Ok((witness, true));
    }

    let (outcome, coverage) =
        crate::lang::core_eval::eval_program_with_rich_coverage(program, &BTreeMap::new());
    let rule_hits_usize: BTreeMap<String, usize> = coverage
        .rule_fired
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    let fn_hits_usize: BTreeMap<String, usize> = coverage
        .fn_hits
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    let mut grammar_hits_usize: BTreeMap<String, usize> = coverage
        .grammar_label_hits
        .iter()
        .map(|(k, &v)| (k.clone(), v as usize))
        .collect();
    for (k, &v) in &coverage.grammar_parse_hits {
        grammar_hits_usize.entry(k.clone()).or_insert(v as usize);
    }
    let dep_set = CaseDepSet::from_eval(
        program,
        &table,
        &rule_hits_usize,
        &fn_hits_usize,
        &grammar_hits_usize,
    );
    let (witness, _) = store_coverage_witness(
        dep_set,
        format_outcome_summary(&outcome),
        coverage,
        &schema,
        coverage_cache(cache, &outcome),
        toolchain,
        case_id,
        NormativeLimits::DEFAULT,
    )?;
    Ok((witness, false))
}

/// Type-safe combined `(grammar_digest, fmt_policy_blake3)` fingerprint for [`Fmt2dCacheEntry`].
///
/// Constructible only from `kayo-lang`'s compiled static tables or a `&CoreGrammar`, making it
/// impossible to forget the grammar/LR-table digest when caching formatter 2D coverage!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FmtCacheFingerprint(String);

impl FmtCacheFingerprint {
    /// Fingerprint for the built-in `kayo-lang` formatter (combines `kayo_lang_tables_digest`
    /// with `fmt_policy_blake3`).
    #[must_use]
    pub fn for_kayo_lang() -> Self {
        use std::fmt::Write as _;
        let mut hex = String::with_capacity(64);
        for b in crate::lang::fmt::kayo_lang_tables_digest() {
            let _ = write!(hex, "{b:02x}");
        }
        Self(format!("{hex}:{}", crate::lang::fmt::fmt_policy_blake3()))
    }

    /// Fingerprint for any user-defined [`crate::lang::core_ir::CoreGrammar`] (combines
    /// `canon_core_grammar` with `grammar.fmt_policy_blake3()`).
    #[must_use]
    pub fn for_grammar(grammar: &crate::lang::core_ir::CoreGrammar) -> Self {
        Self(format!(
            "{}:{}",
            crate::lang::core_hash::canon_core_grammar(grammar),
            grammar.fmt_policy_blake3()
        ))
    }

    /// Underlying deterministic digest string.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Formatter 2D coverage CAS entry keyed explicitly by `(toolchain, case_id, source_blake3,
/// FmtCacheFingerprint)` — strictly stratified from World-1 `world1_digest` (Invariant I-7).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fmt2dCacheEntry {
    /// Policy digest of the active `format { ... }` specification.
    pub fmt_policy_blake3: String,
    /// BLAKE3 hex digest of the formatted output.
    pub formatted_blake3: String,
    /// `true` if the input was already canonical.
    pub unchanged: bool,
    /// Production labels hit.
    pub prods_hit: BTreeSet<String>,
    /// Directive keys hit.
    pub directives_hit: BTreeSet<String>,
    /// Trivia shape names hit.
    pub trivia_shapes_hit: BTreeSet<String>,
    /// `fmt_2d::<dir>::<shape>` keys hit.
    pub directive_trivia_hits: BTreeSet<String>,
    /// Positive resolved LR(1) conflict keys hit.
    pub lr_conflicts_hit: BTreeSet<String>,
    /// Merge hazard tokens hit.
    pub merge_hazards_hit: BTreeSet<String>,
    /// Observed adjacent terminal-ID pairs for spacing boundary completeness.
    #[serde(default)]
    pub token_term_pairs_hit: Vec<(u16, u16)>,
    /// `true` if formatter lint diagnostics were emitted.
    #[serde(default)]
    pub has_lints: bool,
    /// `true` if no lints fired despite a long line (`> 140` chars, negative exemption).
    #[serde(default)]
    pub has_long_line_no_lint: bool,
}

impl Fmt2dCacheEntry {
    /// Builds the stratified [`CacheKey`] incorporating `fmt_policy_blake3` and `source_blake3`.
    #[must_use]
    pub fn cache_key(
        toolchain: ToolchainId,
        case_id: &str,
        source_blake3: &str,
        fmt_policy_blake3: &str,
    ) -> CacheKey {
        Fmt2dCoverageKey {
            case_id,
            source_blake3,
            fingerprint: fmt_policy_blake3,
        }
        .to_cache_key(toolchain)
    }

    /// Looks up a cached [`Fmt2dCacheEntry`] for `(case_id, source_blake3, fmt_policy_blake3)`.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage or serialization failure.
    pub fn lookup(
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        case_id: &str,
        source_blake3: &str,
        fmt_policy_blake3: &str,
    ) -> Result<Option<Self>, CacheError> {
        let key = Self::cache_key(
            toolchain.clone(),
            case_id,
            source_blake3,
            fmt_policy_blake3,
        );
        let Some(digest) = read_ref(cache, FMT_2D_REF_NAMESPACE, &key)? else {
            return Ok(None);
        };
        let Some(blob) = read_blob(cache, &digest)? else {
            return Ok(None);
        };
        if blob.kind != CacheArtifactKind::CaseCoverage || blob.schema != FMT_2D_CACHE_SCHEMA {
            return Ok(None);
        }
        let Ok(entry) = serde_json::from_slice::<Self>(&blob.payload) else {
            return Ok(None);
        };
        if entry.fmt_policy_blake3 == fmt_policy_blake3 {
            Ok(Some(entry))
        } else {
            Ok(None)
        }
    }

    /// Persists this [`Fmt2dCacheEntry`] in `cache` keyed by `fmt_policy_blake3`.
    ///
    /// # Errors
    /// Returns [`CacheError`] on storage or serialization failure.
    pub fn store(
        &self,
        cache: &dyn ArtifactCache,
        toolchain: &ToolchainId,
        case_id: &str,
        source_blake3: &str,
    ) -> Result<ContentDigest, CacheError> {
        let key = Self::cache_key(
            toolchain.clone(),
            case_id,
            source_blake3,
            &self.fmt_policy_blake3,
        );
        let bytes =
            serde_json::to_vec(self).map_err(|e| CacheError::Serialization(e.to_string()))?;
        let lease = cache.acquire_lease(FMT_2D_REF_NAMESPACE)?;
        let digest = cache.put_blob(
            CacheArtifactKind::CaseCoverage,
            FMT_2D_CACHE_SCHEMA,
            &[],
            &bytes,
        )?;
        cache.put_ref(FMT_2D_REF_NAMESPACE, &key, digest)?;
        drop(lease);
        Ok(digest)
    }
}

fn classify_dep_refs(
    table: &CoreDigestTable,
    refs: &BTreeSet<DeclKey>,
    non_fn_q: &mut Vec<DeclKey>,
    transitive_q: &mut Vec<DeclKey>,
) {
    for dep in refs {
        match dep.0 {
            DeclNamespace::Machine
            | DeclNamespace::Grammar
            | DeclNamespace::Law
            | DeclNamespace::Tapes
            | DeclNamespace::Tokens => {
                non_fn_q.push(dep.clone());
            }
            DeclNamespace::Type
            | DeclNamespace::Effect
            | DeclNamespace::Mapping
            | DeclNamespace::Abi
            | DeclNamespace::Refinement
            | DeclNamespace::LawGroup
            | DeclNamespace::Relation => {
                transitive_q.push(dep.clone());
            }
            DeclNamespace::Value if table.synthesized_fns.contains(&dep.1) => {
                transitive_q.push(dep.clone());
            }
            // Source functions are added only when dynamically executed, enabling
            // Spec-EMI cache hits across dead-branch mutations. Constants are covered in
            // full by `consts_digest`.
            DeclNamespace::Value | DeclNamespace::Constant | DeclNamespace::Query => {}
        }
    }
}

fn compute_consts_digest(program: &CoreProgram, table: &CoreDigestTable) -> ContentDigest {
    let mut entries: Vec<(&str, ContentDigest)> = program
        .consts
        .iter()
        .filter_map(|c| {
            let key = (DeclNamespace::Constant, c.name.clone());
            table.defs.get(&key).map(|def| (c.name.as_str(), def.semantic))
        })
        .collect();
    entries.sort_by(|a, b| a.0.cmp(b.0));

    let mut sink = CanonSink::with_version(DOMAIN_CONSTS_SNAPSHOT, CANON_CORE_VERSION);
    sink.write_usize(entries.len());
    for (name, digest) in entries {
        name.to_owned().canon_encode(&mut sink);
        sink.write_digest(&digest);
    }
    sink.finish()
}

#[cfg(test)]
mod tests {
    use crate::lang::cache::MemoryCache;
    use crate::lang::core_eval::{
        eval_program, eval_program_all_tests_with_grammar_coverage,
        eval_program_with_grammar_coverage,
    };
    use crate::lang::elaborate_spec;
    use crate::lang::transform::{alpha_rename_fn_locals, append_independent_fn};

    use super::*;

    const EMI_BASE_SPEC: &str = r"
fn hot(x: Int) -> Int { x + 1 }
fn cold(x: Int) -> Int { x + 100 }
fn unused(x: Int) -> Int { x * 9 }

fn dispatch(x: Int) -> Int {
    if (x > 0) { hot(x) } else { cold(x) }
}

test run_positive {
    dispatch(5)
}
";

    #[test]
    fn witnesses_are_isolated_by_normative_limits() {
        let core = elaborate_spec(
            "partial fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }
             test t { count(150000) }",
        )
        .expect("spec");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let raised = NormativeLimits {
            call_fuel: 500_000,
            ..NormativeLimits::DEFAULT
        };
        let table = core.digest_table();
        let schema =
            std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
        let outcome = |limits| {
            let r = eval_program_cached_with_limits(&core, &cache, &tc, "c", limits)
                .expect("outcome");
            (r.witness.outcome_summary, r.cache_hit)
        };
        let coverage = |limits| {
            let (w, _, hit) = eval_test_rich_coverage_cached_with_limits(
                &core,
                &table,
                &core.tests[0],
                &schema,
                &BTreeMap::new(),
                &cache,
                &tc,
                "c",
                limits,
            )
            .expect("coverage");
            (w.outcome_summary, hit)
        };
        let finished = "Finished(int(0))".to_owned();
        let exhausted = "Incomplete(call-fuel-exhausted)".to_owned();
        for run in [&outcome as &dyn Fn(_) -> _, &coverage] {
            assert_eq!(run(raised), (finished.clone(), false));
            assert_eq!(run(raised), (finished.clone(), true));
            assert_eq!(run(NormativeLimits::DEFAULT), (exhausted.clone(), false));
            let deeper = NormativeLimits {
                call_depth: 513,
                ..raised
            };
            assert_eq!(run(deeper), (finished.clone(), false));
            assert_eq!(run(raised), (finished.clone(), true));
        }
    }

    #[test]
    fn whole_program_witnesses_preserve_test_order() {
        let first = elaborate_spec("test a { 1 } test b { 2 }").expect("first");
        let reversed = elaborate_spec("test b { 2 } test a { 1 }").expect("reversed");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let run = |p, store: &MemoryCache| {
            let result = eval_program_cached(p, store, &tc, "order").expect("outcome");
            let (rich, hit) =
                eval_program_rich_coverage_cached(p, store, &tc, "order").expect("rich");
            assert_eq!(hit, result.cache_hit);
            (result.witness.outcome_summary, rich.outcome_summary, hit)
        };
        let initial = run(&first, &cache);
        assert!(!initial.2);
        assert!(run(&first, &cache).2);
        let cold = run(&reversed, &MemoryCache::new());
        assert_ne!(initial.0, cold.0);
        assert_ne!(initial.1, cold.1);
        assert_eq!(cold, run(&reversed, &cache));
        assert!(run(&reversed, &cache).2);
    }

    #[test]
    fn cached_match_obligations_survive_binder_renaming() {
        let src = "fn f(x: Int) -> Int { match x { 0 => 1, other => other + 2 } } test t { f(3) }";
        let base = elaborate_spec(src).expect("base");
        let renamed = elaborate_spec(&src.replace("other", "value")).expect("renamed");
        assert_eq!(base.semantic_digest, renamed.semantic_digest);
        let run = |p, store: &MemoryCache| {
            eval_program_rich_coverage_cached(p, store, &ToolchainId::ephemeral(), "binder")
                .expect("rich")
        };
        let cache = MemoryCache::new();
        assert!(!run(&base, &cache).1);
        let (warm, hit) = run(&renamed, &cache);
        assert!(hit);
        let (cold, _) = run(&renamed, &MemoryCache::new());
        assert_eq!(cold.coverage.branch_hits.len(), 1);
        assert_eq!(warm.coverage.branch_hits, cold.coverage.branch_hits);
    }

    #[test]
    fn spec_emi_hits_cache_on_unused_and_dead_branch_mutations_and_matches_direct_eval() {
        let cache = MemoryCache::new();
        let toolchain = ToolchainId::ephemeral();

        let base = elaborate_spec(EMI_BASE_SPEC).expect("base");
        let first =
            eval_program_cached(&base, &cache, &toolchain, "case/positive").expect("first eval");
        assert!(!first.cache_hit);
        assert_eq!(
            first.witness.outcome_summary,
            format_outcome_summary(&eval_program(&base))
        );

        // Verify CAS blob ref wiring: OutcomeRecord explicitly references DepSet.
        let outcome_blob = cache
            .get_blob(&first.outcome_digest)
            .expect("get outcome")
            .expect("present");
        assert_eq!(outcome_blob.kind, CacheArtifactKind::OutcomeRecord);
        assert_eq!(outcome_blob.refs, vec![first.dep_set_digest]);

        // 1. Mutate completely unused function -> global digest changes, DepSet STILL HITS!
        let mut_unused_src = EMI_BASE_SPEC.replace("x * 9", "x * 999");
        let mut_unused = elaborate_spec(&mut_unused_src).expect("mut unused");
        assert_ne!(base.semantic_digest, mut_unused.semantic_digest);
        let hit_unused = eval_program_cached(&mut_unused, &cache, &toolchain, "case/positive")
            .expect("cached unused");
        assert!(hit_unused.cache_hit, "out-of-cone fn edit must hit cache");
        assert_eq!(
            hit_unused.witness.outcome_summary,
            format_outcome_summary(&eval_program(&mut_unused))
        );

        // 2. Append brand-new unrelated function -> DepSet STILL HITS!
        let appended_src = append_independent_fn(
            EMI_BASE_SPEC,
            "fn extra_helper(k: Int) -> Int { k - 1 }",
        );
        let appended = elaborate_spec(&appended_src).expect("appended");
        assert_ne!(base.semantic_digest, appended.semantic_digest);
        let hit_appended = eval_program_cached(&appended, &cache, &toolchain, "case/positive")
            .expect("cached appended");
        assert!(
            hit_appended.cache_hit,
            "appending an independent fn must hit cache"
        );
        assert_eq!(
            hit_appended.witness.outcome_summary,
            format_outcome_summary(&eval_program(&appended))
        );

        // 3. Spec-EMI: mutate statically-referenced dead-branch callee `cold`!
        let mut_cold_src = EMI_BASE_SPEC.replace("x + 100", "x * 777 + 123");
        let mut_cold = elaborate_spec(&mut_cold_src).expect("mut cold");
        assert_ne!(base.semantic_digest, mut_cold.semantic_digest);
        let hit_cold = eval_program_cached(&mut_cold, &cache, &toolchain, "case/positive")
            .expect("cached dead branch");
        assert!(
            hit_cold.cache_hit,
            "dead-branch Spec-EMI mutation must hit cache"
        );
        assert_eq!(
            hit_cold.witness.outcome_summary,
            format_outcome_summary(&eval_program(&mut_cold))
        );

        // 4. Alpha-rename locals inside executed `hot` -> DepSet STILL HITS!
        let alpha_src = alpha_rename_fn_locals(EMI_BASE_SPEC, "hot", "_renamed").expect("alpha");
        let alpha = elaborate_spec(&alpha_src).expect("alpha core");
        let hit_alpha =
            eval_program_cached(&alpha, &cache, &toolchain, "case/positive").expect("cached alpha");
        assert!(
            hit_alpha.cache_hit,
            "alpha-renaming executed fn locals must hit cache"
        );

        // 5. Mutate executed branch `hot` -> MUST MISS and produce updated outcome!
        let mut_hot_src = EMI_BASE_SPEC.replace("x + 1", "x + 2");
        let mut_hot = elaborate_spec(&mut_hot_src).expect("mut hot");
        let miss_hot = eval_program_cached(&mut_hot, &cache, &toolchain, "case/positive")
            .expect("recompute hot");
        assert!(!miss_hot.cache_hit, "in-cone executed fn edit must miss");
        assert_ne!(
            miss_hot.witness.outcome_summary,
            first.witness.outcome_summary
        );
        assert_eq!(
            miss_hot.witness.outcome_summary,
            format_outcome_summary(&eval_program(&mut_hot))
        );
    }

    #[test]
    fn negative_machine_rule_dependency_invalidates_when_earlier_rule_is_inserted() {
        let base_src = r"
machine Counter {
    tapes { x: Int }
    rule inc {
        x: v => v + 1,
    } where {
        requires v < 1;
    }
}
fn unrelated(a: Int) -> Int { a + 5 }
test run_counter {
    Counter::run({ x: 0 }).last.tapes.x
}
";
        let with_override_src = r"
machine Counter {
    tapes { x: Int }
    rule jump {
        x: 0 => 10,
    }
    rule inc {
        x: v => v + 1,
    } where {
        requires v < 1;
    }
}
fn unrelated(a: Int) -> Int { a + 5 }
test run_counter {
    Counter::run({ x: 0 }).last.tapes.x
}
";
        let with_unrelated_edit_src = base_src.replace("a + 5", "a + 50");

        let cache = MemoryCache::new();
        let toolchain = ToolchainId::ephemeral();

        let base = elaborate_spec(base_src).expect("base");
        let first =
            eval_program_cached(&base, &cache, &toolchain, "case/counter").expect("first");
        assert!(!first.cache_hit);

        // Unrelated function edit hits cache.
        let un = elaborate_spec(&with_unrelated_edit_src).expect("unrelated");
        let hit = eval_program_cached(&un, &cache, &toolchain, "case/counter").expect("hit");
        assert!(hit.cache_hit);

        // Inserting a higher-priority rule into `Counter` invalidates via negative dependency!
        let inserted = elaborate_spec(with_override_src).expect("inserted");
        let miss =
            eval_program_cached(&inserted, &cache, &toolchain, "case/counter").expect("miss");
        assert!(
            !miss.cache_hit,
            "inserting an earlier machine rule must invalidate via negative dependency"
        );
        assert_ne!(miss.witness.outcome_summary, first.witness.outcome_summary);
        assert_eq!(
            miss.witness.outcome_summary,
            format_outcome_summary(&eval_program(&inserted))
        );
    }

    #[test]
    fn const_edit_and_toolchain_upgrade_invalidate_cached_witness() {
        let base_src = r"
const OFFSET: Int = 10;
fn f(x: Int) -> Int { x + 1 }
test t { f(5) }
";
        let mut_const_src = r"
const OFFSET: Int = 20;
fn f(x: Int) -> Int { x + 1 }
test t { f(5) }
";

        let cache = MemoryCache::new();
        let tc1 = ToolchainId::ephemeral();
        let tc2 = ToolchainId {
            eval_version: tc1.eval_version + 1,
            ..ToolchainId::ephemeral()
        };
        let external = ToolchainId::ephemeral()
            .with_rustc_version("rustc 1.99.0")
            .with_lean_version("leanprover/lean4:v9.9.9");

        let base = elaborate_spec(base_src).expect("base");
        let first = eval_program_cached(&base, &cache, &tc1, "case/const").expect("first");
        assert!(!first.cache_hit);

        // CoreEval never runs external tools, so their upgrades keep the witness.
        let tool_hit =
            eval_program_cached(&base, &cache, &external, "case/const").expect("tool hit");
        assert!(tool_hit.cache_hit);

        // Evaluator upgrade misses even on identical CoreProgram.
        let tc_miss = eval_program_cached(&base, &cache, &tc2, "case/const").expect("tc miss");
        assert!(!tc_miss.cache_hit);

        // Mutating an eagerly-evaluated `const` invalidates `CaseDepSet`.
        let mut_const = elaborate_spec(mut_const_src).expect("mut const");
        let const_miss =
            eval_program_cached(&mut_const, &cache, &tc1, "case/const").expect("const miss");
        assert!(!const_miss.cache_hit);
    }

    #[test]
    fn mutant_kill_witness_and_conic_filter_skip_out_of_cone_cases() {
        let base_a = elaborate_spec(
            r"
fn lhs_fn(x: Int) -> Int { x + 1 }
fn rhs_fn(x: Int) -> Int { x * 2 }
test t_left { lhs_fn(5) }
",
        )
        .expect("base_a");
        let base_b = elaborate_spec(
            r"
fn lhs_fn(x: Int) -> Int { x + 1 }
fn rhs_fn(x: Int) -> Int { x * 2 }
test t_right { rhs_fn(5) }
",
        )
        .expect("base_b");
        let mutant_left = elaborate_spec(
            r"
fn lhs_fn(x: Int) -> Int { x + 99 }
fn rhs_fn(x: Int) -> Int { x * 2 }
test t_left { lhs_fn(5) }
",
        )
        .expect("mutant_left");

        let table_a = base_a.digest_table();
        let table_b = base_b.digest_table();
        let table_mut = mutant_left.digest_table();

        let (_, rh_a, fh_a, gh_a) = eval_program_with_grammar_coverage(&base_a, &BTreeMap::new());
        let (_, rh_b, fh_b, gh_b) = eval_program_with_grammar_coverage(&base_b, &BTreeMap::new());
        let dep_a = CaseDepSet::from_eval(&base_a, &table_a, &rh_a, &fh_a, &gh_a);
        let dep_b = CaseDepSet::from_eval(&base_b, &table_b, &rh_b, &fh_b, &gh_b);

        let mut dep_map = BTreeMap::new();
        dep_map.insert("t_left".to_owned(), dep_a);
        dep_map.insert("t_right".to_owned(), dep_b);

        let ordered = vec!["t_left".to_owned(), "t_right".to_owned()];
        let conic = filter_cases_in_cone(&ordered, &dep_map, &mutant_left, &table_mut);
        assert_eq!(conic.in_cone, vec!["t_left".to_owned()]);
        assert_eq!(conic.out_of_cone, vec!["t_right".to_owned()]);

        // Store and re-lookup MutantKillWitness in ArtifactCache.
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let corpus_digest = ContentDigest::from_bytes([7u8; 32]);
        let w2_digest = crate::lang::core_hash::canon_world2_digest(&mutant_left);
        let witness = MutantKillWitness {
            mutant_id: "left-plus-99".to_owned(),
            baseline_world1_digest: table_a.world1_digest,
            mutant_world1_digest: table_mut.world1_digest,
            mutant_world2_digest: Some(w2_digest),
            killer_case_id: "t_left".to_owned(),
            extra_killer_case_ids: Vec::new(),
            extra_killers_corpus_digest: Some(corpus_digest),
            kill_matrix_complete: false,
            leg: "core-eval".to_owned(),
            baseline_outcome: "finished:int(6)".to_owned(),
            mutant_outcome: "finished:int(104)".to_owned(),
            killer_dep_set_digest: None,
        };
        witness.store(&cache, &tc).expect("store kill witness");
        let loaded = MutantKillWitness::lookup(
            &cache,
            &tc,
            table_a.world1_digest,
            table_mut.world1_digest,
            w2_digest,
            "core-eval",
            corpus_digest,
        )
        .expect("lookup")
        .expect("present");
        assert_eq!(loaded, witness);

        // Identical baseline and mutant outcomes must be rejected as an invalid kill witness.
        let invalid = MutantKillWitness {
            mutant_outcome: "finished:int(6)".to_owned(),
            ..witness
        };
        assert!(invalid.store(&cache, &tc).is_err());
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "tests multi-test, World-2 query, and byte-grammar depset invalidation")]
    fn multi_test_and_world2_query_and_all_grammar_suffixes_invalidate_depset() {
        let multi_base = elaborate_spec(
            r"
fn f(x: Int) -> Int { x + 1 }
test t1 { f(1) }
test t2 { f(2) }
",
        )
        .expect("multi_base");
        let multi_edit_t2 = elaborate_spec(
            r"
fn f(x: Int) -> Int { x + 1 }
test t1 { f(1) }
test t2 { f(99) }
",
        )
        .expect("multi_edit_t2");
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let first = eval_program_cached(&multi_base, &cache, &tc, "case/multi").expect("first");
        assert!(!first.cache_hit);
        let second =
            eval_program_cached(&multi_edit_t2, &cache, &tc, "case/multi").expect("second");
        assert!(
            !second.cache_hit,
            "mutating tests[1] must invalidate cached witness"
        );
        assert_ne!(
            first.witness.outcome_summary,
            second.witness.outcome_summary
        );

        // World-2 query mutation must trigger `is_affected_by_world1` conic validity.
        let query_base = elaborate_spec(
            r"
machine Counter {
    tapes { x: Int }
    rule inc { x: v => v + 1, } where { requires v < 2; }
}
query final_x(tr: Trace<Counter>) -> Int { tr.last.tapes.x }
test run_q { final_x(Counter::run({ x: 0 })) }
",
        )
        .expect("query_base");
        let query_mut = elaborate_spec(
            r"
machine Counter {
    tapes { x: Int }
    rule inc { x: v => v + 1, } where { requires v < 2; }
}
query final_x(tr: Trace<Counter>) -> Int { tr.last.tapes.x + 10 }
test run_q { final_x(Counter::run({ x: 0 })) }
",
        )
        .expect("query_mut");
        let base_q_table = query_base.digest_table();
        let mut_q_table = query_mut.digest_table();
        let (_, rh, fh, gh) = eval_program_all_tests_with_grammar_coverage(&query_base, &BTreeMap::new());
        let dep = CaseDepSet::from_eval(&query_base, &base_q_table, &rh, &fh, &gh);
        assert!(
            dep.is_affected_by_world1(&query_mut, &mut_q_table),
            "World-2 query mutation must mark CaseDepSet in-cone"
        );
        assert!(!dep.is_valid_against(&query_mut, &mut_q_table));

        // Grammar suffix parity: `_parse_bytes` / `_unparse_bytes` / `_unparse_cst` must be
        // tracked as direct grammar dependencies (all 9 suffixes shared with resolve.rs).
        let bytes_base = elaborate_spec(
            r"
enum ByteTag { One, Two }
mapping byte_tag : U8 <-> ByteTag {
    0x01 <-> ByteTag::One,
    0x02 <-> ByteTag::Two,
}
enum ByteFrame { Frame(ByteTag, Bytes) }
grammar ByteG : Bytes <-> ByteFrame {
    ByteFrame {
        tag:byte_tag len:Bytes::u16_be payload:Bytes::take(len) <-> ByteFrame::Frame(tag, payload);
    }
}
fn parse_one(b: Bytes) -> Option<ByteFrame> { ByteG_parse_bytes(b) }
test run_bytes { parse_one(Bytes::from_list([0x01, 0x00, 0x01, 0x41])) }
",
        )
        .expect("bytes_base");
        let bytes_mut = elaborate_spec(
            r"
enum ByteTag { One, Two }
mapping byte_tag : U8 <-> ByteTag {
    0x01 <-> ByteTag::One,
    0x02 <-> ByteTag::Two,
}
enum ByteFrame { Frame(ByteTag, Bytes) }
grammar ByteG : Bytes <-> ByteFrame {
    ByteFrame {
        tag:byte_tag len:Bytes::u8 payload:Bytes::take(len) <-> ByteFrame::Frame(tag, payload);
    }
}
fn parse_one(b: Bytes) -> Option<ByteFrame> { ByteG_parse_bytes(b) }
test run_bytes { parse_one(Bytes::from_list([0x01, 0x00, 0x01, 0x41])) }
",
        )
        .expect("bytes_mut");
        let byte_table_base = bytes_base.digest_table();
        let byte_table_mut = bytes_mut.digest_table();
        let (_, rh, fh, gh) = eval_program_all_tests_with_grammar_coverage(&bytes_base, &BTreeMap::new());
        let bdep = CaseDepSet::from_eval(&bytes_base, &byte_table_base, &rh, &fh, &gh);
        assert!(
            bdep.is_affected_by_world1(&bytes_mut, &byte_table_mut),
            "mutating grammar called via _parse_bytes must mark CaseDepSet in-cone"
        );
    }

    #[test]
    fn fingerprint_decides_the_same_cone_as_the_program() {
        let base_src = "
enum Tag { A, B }
const K: Int = 3;
machine Counter {
    tapes { x: Int }
    rule inc { x: v => v + 1, } where { requires v < 2; }
}
query last(tr: Trace<Counter>) -> Int { tr.last.tapes.x }
fn tag(t: Tag) -> Int { match t { Tag::A => 1, Tag::B => 2 } }
fn lhs(x: Int) -> Int { x + K }
fn rhs(x: Int) -> Int { x * 2 }
test t_lhs { lhs(5) }
test t_rhs { rhs(5) }
test t_tag { tag(Tag::A) }
test t_run { last(Counter::run({ x: 0 })) }
";
        let base = elaborate_spec(base_src).expect("base");
        let table = base.digest_table();
        let deps: Vec<_> = base
            .tests
            .iter()
            .map(|test| {
                let one = base.with_tests(vec![test.clone()]).expect("one test");
                let (_, rules, fns, grammars) =
                    eval_program_all_tests_with_grammar_coverage(&one, &BTreeMap::new());
                CaseDepSet::from_eval(&one, &table, &rules, &fns, &grammars)
            })
            .collect();
        let edits = [
            ("", ""),
            ("x + K", "x - K"),
            ("x * 2", "x * 3"),
            ("K: Int = 3", "K: Int = 4"),
            ("v < 2", "v < 3"),
            ("tr.last.tapes.x }", "tr.last.tapes.x + 1 }"),
            ("{ A, B }", "{ A, B, C(Int) }"),
            ("Tag::B => 2", "Tag::B => 2, Tag::C(n) => n"),
            ("lhs(5)", "lhs(6)"),
            ("test t_rhs { rhs(5) }", ""),
        ];
        let mut decisions = BTreeSet::new();
        for (find, replace) in edits {
            let mut source = base_src.replacen(find, replace, 1);
            if replace.contains("Tag::C") {
                source = source.replace("{ A, B }", "{ A, B, C(Int) }");
            }
            let Ok(mutant) = elaborate_spec(&source) else {
                assert_eq!(
                    replace, "{ A, B, C(Int) }",
                    "only the partial match is refused"
                );
                continue;
            };
            let mutant_table = mutant.digest_table();
            let fingerprint = MutantFingerprint::from_program(&mutant);
            assert_eq!(fingerprint.world1_digest, mutant_table.world1_digest);
            for (dep, test) in deps.iter().zip(&base.tests) {
                let expected = dep.is_affected_by_world1(&mutant, &mutant_table);
                assert_eq!(
                    dep.is_affected_by_fingerprint(&fingerprint),
                    expected,
                    "{} under `{find}` -> `{replace}`",
                    test.name
                );
                decisions.insert((test.name.clone(), expected));
            }
        }
        assert_eq!(
            decisions.len(),
            2 * base.tests.len(),
            "both answers per case"
        );
    }

    #[test]
    fn curated_record_round_trips_every_outcome_and_rejects_foreign_witnesses() {
        let digest = |byte| ContentDigest::from_bytes([byte; 32]);
        let cache = MemoryCache::new();
        let tc = ToolchainId::ephemeral();
        let witness = MutantKillWitness {
            mutant_id: "m".to_owned(),
            baseline_world1_digest: digest(2),
            mutant_world1_digest: digest(4),
            mutant_world2_digest: Some(digest(5)),
            killer_case_id: "a".to_owned(),
            extra_killer_case_ids: vec!["b".to_owned()],
            extra_killers_corpus_digest: Some(digest(3)),
            kill_matrix_complete: true,
            leg: "core-eval".to_owned(),
            baseline_outcome: "finished:int(1)".to_owned(),
            mutant_outcome: "finished:int(2)".to_owned(),
            killer_dep_set_digest: None,
        };
        let detail = || "detail".to_owned();
        let outcomes = [
            CuratedMutantCacheEntry::Killed {
                witness: Box::new(witness.clone()),
                detail: detail(),
            },
            CuratedMutantCacheEntry::StaticRefused {
                code: "type-mismatch".to_owned(),
                detail: detail(),
            },
            CuratedMutantCacheEntry::NonViable { detail: detail() },
            CuratedMutantCacheEntry::Survived,
            CuratedMutantCacheEntry::BudgetExceeded {
                reason: "call-fuel-exhausted".to_owned(),
                detail: detail(),
            },
            CuratedMutantCacheEntry::Inconclusive {
                status: "incomplete".to_owned(),
                detail: detail(),
            },
        ];
        let key = CuratedMutantCacheKey {
            sources_digest: digest(1),
            baseline_world1: digest(2),
            corpus_digest: digest(3),
            leg: "core-eval",
        };
        for entry in outcomes {
            let record = CuratedMutantRecord {
                mutant_worlds: Some((digest(4), digest(5))),
                hunt_settled: true,
                entry,
            };
            record.store(&cache, &tc, &key).expect("store");
            let found = CuratedMutantRecord::lookup(&cache, &tc, &key).expect("lookup");
            assert_eq!(found, Some(record));
        }
        let moved = CuratedMutantCacheKey {
            sources_digest: digest(9),
            ..key
        };
        assert_eq!(
            CuratedMutantRecord::lookup(&cache, &tc, &moved).expect("lookup"),
            None
        );
        let foreign = CuratedMutantRecord {
            mutant_worlds: Some((digest(4), digest(5))),
            hunt_settled: true,
            entry: CuratedMutantCacheEntry::Killed {
                witness: Box::new(MutantKillWitness {
                    baseline_world1_digest: digest(8),
                    ..witness
                }),
                detail: detail(),
            },
        };
        assert!(foreign.store(&cache, &tc, &key).is_err());
        let fault = CuratedMutantRecord {
            mutant_worlds: Some((digest(4), digest(5))),
            hunt_settled: true,
            entry: CuratedMutantCacheEntry::SoundnessFault(detail()),
        };
        assert!(fault.store(&cache, &tc, &moved).is_err());
        let found = CuratedMutantRecord::lookup(&cache, &tc, &moved).expect("lookup");
        assert_eq!(found, None);
    }

    #[test]
    fn auto_non_kill_records_round_trip_and_bind_every_key_field() {
        use crate::lang::cache::{AutoNonKillKey, load_outcome_record, store_outcome_record};
        let digest = |byte| ContentDigest::from_bytes([byte; 32]);
        let cache = MemoryCache::new();
        let key = AutoNonKillKey {
            baseline_world1: digest(1),
            mutant_world1: digest(2),
            mutant_world2: digest(3),
            leg: "core-eval",
            corpus_digest: digest(4),
            replayed_digest: digest(5),
        };
        let encode = |key: AutoNonKillKey<'_>| key.to_cache_key(ToolchainId::ephemeral());
        for outcome in [
            AutoNonKill::Survived,
            AutoNonKill::Incomplete {
                detail: "call-fuel-exhausted".to_owned(),
            },
        ] {
            store_outcome_record(&cache, &encode(key), &outcome);
            assert_eq!(load_outcome_record(&cache, &encode(key)), Some(outcome));
        }
        let other = digest(9);
        for moved in [
            AutoNonKillKey { baseline_world1: other, ..key },
            AutoNonKillKey { mutant_world1: other, ..key },
            AutoNonKillKey { mutant_world2: other, ..key },
            AutoNonKillKey { leg: "native", ..key },
            AutoNonKillKey { corpus_digest: other, ..key },
            AutoNonKillKey { replayed_digest: other, ..key },
        ] {
            assert_eq!(load_outcome_record::<AutoNonKill>(&cache, &encode(moved)), None);
        }
    }

    #[test]
    fn kill_index_survives_unrelated_edits_and_drops_an_edited_killer() {
        let digest = |byte| ContentDigest::from_bytes([byte; 32]);
        let (cache, tc) = (MemoryCache::new(), ToolchainId::ephemeral());
        let mutant = MutantKillIndexKey {
            baseline_world1: digest(1),
            mutant_world1: digest(2),
            world2_delta: digest(3),
            leg: "core-eval",
        };
        let kill = |id: &str, byte| MutantCaseKill {
            killer: KillerCase {
                id: id.to_owned(),
                digest: digest(byte),
            },
            baseline_outcome: "finished:int(1)".to_owned(),
            mutant_outcome: format!("finished:int({byte})"),
        };
        let current = |corpus: &[(&str, u8)]| {
            MutantCaseKill::current(&cache, &tc, &mutant, |killer| {
                corpus
                    .iter()
                    .any(|&(id, byte)| killer.id == id && killer.digest == digest(byte))
            })
            .expect("lookup")
        };
        let record = |kills: &[MutantCaseKill]| MutantCaseKill::record(&cache, &tc, &mutant, kills);
        assert!(current(&[("a", 10)]).is_empty());
        let (a, b) = (kill("a", 10), kill("b", 11));
        record(&[a.clone(), b.clone()]).expect("record");
        assert_eq!(current(&[("a", 10), ("b", 11), ("c", 12)]), [a.clone(), b.clone()]);
        assert_eq!(current(&[("a", 20), ("b", 11)]), [b]);
        assert!(current(&[("a", 20), ("b", 21)]).is_empty());

        let blobs = cache.blob_count();
        record(std::slice::from_ref(&a)).expect("repeat");
        assert_eq!(cache.blob_count(), blobs, "a known kill is not rewritten");

        let many: Vec<_> = (30..50).map(|byte| kill("m", byte)).collect();
        record(&many).expect("bounded");
        let all = MutantCaseKill::current(&cache, &tc, &mutant, |_| true).expect("lookup");
        assert_eq!(all, many[..MAX_INDEXED_KILLERS]);
        let same = MutantCaseKill {
            mutant_outcome: a.baseline_outcome.clone(),
            ..a
        };
        assert!(record(&[same]).is_err());
    }

    #[test]
    fn world2_delta_ignores_inherited_corpus_edits() {
        let program = |f: &str, a: &str, b: &str, q: &str| {
            elaborate_spec(&format!(
                "fn f(x: Int) -> Int {{ {f} }} query q() -> Bool {{ {q} }}
                 test a {{ {a} }} test b {{ {b} }}"
            ))
            .expect("spec")
        };
        let delta = |base: &CoreProgram, mutant: &CoreProgram| {
            MutantFingerprint::from_program(mutant)
                .world2_delta(&World2Digests::from_program(base))
        };
        let v1 = program("x", "f(1)", "f(2)", "true");
        let v2 = program("x", "f(1)", "f(3)", "true");
        let world1_only = delta(&v1, &program("x + 1", "f(1)", "f(2)", "true"));
        assert_eq!(
            world1_only,
            delta(&v2, &program("x + 1", "f(1)", "f(3)", "true")),
            "both mutants change only `f`"
        );
        let test_mutant = delta(&v1, &program("x", "f(9)", "f(2)", "true"));
        assert_ne!(test_mutant, world1_only);
        assert_eq!(test_mutant, delta(&v2, &program("x", "f(9)", "f(3)", "true")));
        assert_ne!(delta(&v1, &program("x", "f(1)", "f(2)", "false")), world1_only);
    }
}

//! Verified backend outcomes shared by source and specification audits.
use crate::lang::LangError;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, OutcomeBatchKey, PersistableOutcome,
    SpecCaseOutcomeKey, SpecOutcomeKey, ToolchainId,
};
use crate::lang::compare::CanonicalOutcome;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Default)]
pub(crate) struct Outcomes<'a> {
    pub cache: Option<&'a dyn ArtifactCache>,
    pub hits: AtomicUsize,
    pub misses: AtomicUsize,
    /// Vectors served from per-case entries after their batch missed.
    pub case_hits: AtomicUsize,
    identity: OnceLock<ToolchainId>,
}

fn error(e: impl std::fmt::Display) -> LangError {
    LangError::Backend {
        backend: "artifact-cache",
        detail: e.to_string(),
    }
}

/// A persistent store accepts refs only under a persistable toolchain identity.
fn persistable(cache: &dyn ArtifactCache, toolchain: &ToolchainId) -> bool {
    !cache.is_persistent() || toolchain.is_persistable()
}

fn check_vector_len(expected: usize, actual: usize) -> Result<(), LangError> {
    if expected == actual {
        Ok(())
    } else {
        Err(error(format!(
            "outcome batch length mismatch (expected {expected}, got {actual})"
        )))
    }
}

impl<'a> Outcomes<'a> {
    pub fn new(cache: Option<&'a dyn ArtifactCache>) -> Self {
        Self {
            cache,
            ..Self::default()
        }
    }

    pub(crate) fn toolchain(&self) -> &ToolchainId {
        self.identity
            .get_or_init(crate::lang::cache::detect_external_tools)
    }

    /// Returns the cache only when it may serve and store entries under the current identity.
    fn usable_cache(&self) -> Option<(&'a dyn ArtifactCache, &ToolchainId)> {
        let cache = self.cache?;
        let toolchain = self.toolchain();
        persistable(cache, toolchain).then_some((cache, toolchain))
    }

    pub fn batch(
        &self,
        batch: OutcomeBatchKey<'_>,
        expected_len: usize,
        run: impl FnOnce() -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        if self.cache.is_none() {
            let outs = run();
            check_vector_len(expected_len, outs.len())?;
            return Ok(outs);
        }
        let Some((cache, toolchain)) = self.usable_cache() else {
            self.misses.fetch_add(1, Ordering::Relaxed);
            let outs = run();
            check_vector_len(expected_len, outs.len())?;
            return Ok(outs);
        };
        let key = batch.to_cache_key(toolchain.clone());
        if let Some(outs) = Self::load_batch(cache, &key) {
            check_vector_len(expected_len, outs.len())?;
            self.hits.fetch_add(1, Ordering::Relaxed);
            return Ok(outs);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let outs = run();
        check_vector_len(expected_len, outs.len())?;
        Self::store_batch(cache, &key, &outs)?;
        Ok(outs)
    }

    /// Like [`Self::batch`] for selected vectors, which are also stored one by one.
    ///
    /// When the batch misses, `run` receives the ascending positions of the vectors without an
    /// entry of their own and returns their outcomes in that order. It is not called when every
    /// vector has one. `case_digests` holds the resolved digest of each vector.
    ///
    /// `hits` and `misses` count whole batches; `case_hits` counts the vectors reused after a
    /// batch miss.
    pub fn spec_batch(
        &self,
        batch: SpecOutcomeKey<'_>,
        case_digests: &[blake3::Hash],
        run: impl FnOnce(&[usize]) -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        let count = case_digests.len();
        let cases = batch
            .cases(case_digests)
            .ok_or_else(|| error("spec batch inputs differ in length"))?;
        let Some((cache, toolchain)) = self.usable_cache() else {
            if self.cache.is_some() {
                self.misses.fetch_add(1, Ordering::Relaxed);
            }
            let outs = run(&(0..count).collect::<Vec<_>>());
            check_vector_len(count, outs.len())?;
            return Ok(outs);
        };
        let batch_key = batch.to_cache_key(toolchain.clone());
        if let Some(outs) = Self::load_batch(cache, &batch_key) {
            check_vector_len(count, outs.len())?;
            self.hits.fetch_add(1, Ordering::Relaxed);
            return Ok(outs);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let keys: Vec<CacheKey> = cases
            .iter()
            .map(|case| case.to_cache_key(toolchain.clone()))
            .collect();
        let mut slots: Vec<Option<CanonicalOutcome>> = keys
            .iter()
            .map(|key| {
                Self::lookup::<PersistableOutcome>(cache, key.domain, key.schema_version, key)
                    .map(Into::into)
            })
            .collect();
        let missing: Vec<usize> = (0..count).filter(|&i| slots[i].is_none()).collect();
        self.case_hits
            .fetch_add(count - missing.len(), Ordering::Relaxed);
        if !missing.is_empty() {
            let outs = run(&missing);
            check_vector_len(missing.len(), outs.len())?;
            let lease = cache
                .acquire_lease(SpecCaseOutcomeKey::DOMAIN)
                .map_err(error)?;
            for (i, out) in missing.into_iter().zip(outs) {
                if let Ok(outcome) = PersistableOutcome::try_from(&out) {
                    Self::put_record(cache, &keys[i], &outcome)?;
                }
                slots[i] = Some(out);
            }
            drop(lease);
        }
        let outs: Vec<CanonicalOutcome> = slots.into_iter().flatten().collect();
        check_vector_len(count, outs.len())?;
        Self::store_batch(cache, &batch_key, &outs)?;
        Ok(outs)
    }

    fn load_batch(cache: &dyn ArtifactCache, key: &CacheKey) -> Option<Vec<CanonicalOutcome>> {
        Self::lookup::<Vec<PersistableOutcome>>(cache, key.domain, key.schema_version, key)
            .map(|stored| stored.into_iter().map(Into::into).collect())
    }

    /// Stores a batch unless it is empty or has an outcome that must not persist.
    fn store_batch(
        cache: &dyn ArtifactCache,
        key: &CacheKey,
        outs: &[CanonicalOutcome],
    ) -> Result<(), LangError> {
        if outs.is_empty() {
            return Ok(());
        }
        let Ok(persistable) = outs
            .iter()
            .map(PersistableOutcome::try_from)
            .collect::<Result<Vec<_>, _>>()
        else {
            return Ok(());
        };
        // Hold a lease across blob + ref publication so a concurrent GC cannot sweep the
        // fresh, still-unreferenced blob and leave a dangling ref behind.
        let lease = cache.acquire_lease(key.domain).map_err(error)?;
        Self::put_record(cache, key, &persistable)?;
        drop(lease);
        Ok(())
    }

    /// Publishes one record; the caller holds a lease.
    fn put_record<T: serde::Serialize>(
        cache: &dyn ArtifactCache,
        key: &CacheKey,
        value: &T,
    ) -> Result<(), LangError> {
        let bytes = serde_json::to_vec(value).map_err(error)?;
        let digest = cache
            .put_blob(
                CacheArtifactKind::OutcomeRecord,
                key.schema_version,
                &[],
                &bytes,
            )
            .map_err(error)?;
        cache.put_ref(key.domain, key, digest).map_err(error)
    }

    /// Reads one cached outcome record, treating unreadable or malformed entries as misses.
    ///
    /// A torn or corrupt ref/blob must not wedge every later run: reporting it and recomputing
    /// lets the following store overwrite the bad entry.
    fn lookup<T: serde::de::DeserializeOwned>(
        cache: &dyn ArtifactCache,
        domain: &str,
        schema: u16,
        key: &CacheKey,
    ) -> Option<T> {
        let read = || -> Result<Option<T>, String> {
            let Some(digest) = cache.get_ref(domain, key).map_err(|e| e.to_string())? else {
                return Ok(None);
            };
            let Some(blob) = cache.get_blob(&digest).map_err(|e| e.to_string())? else {
                return Ok(None);
            };
            if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != schema {
                return Err("invalid outcome envelope".into());
            }
            serde_json::from_slice(&blob.payload)
                .map(Some)
                .map_err(|e| e.to_string())
        };
        read().unwrap_or_else(|err| {
            eprintln!("artifact cache entry in `{domain}` unreadable, recomputing: {err}");
            None
        })
    }

    /// Reads a JSON-encoded summary record through the unified persistability guard, updating
    /// hit/miss accounting cleanly (returns `Ok(None)` when uncached or toolchain is ephemeral).
    pub fn read_json<T: serde::de::DeserializeOwned>(
        &self,
        make_key: impl FnOnce(&ToolchainId) -> CacheKey,
    ) -> Result<Option<T>, LangError> {
        if self.cache.is_none() {
            return Ok(None);
        }
        let Some((cache, toolchain)) = self.usable_cache() else {
            self.misses.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        let key = make_key(toolchain);
        let Some(digest) = cache.get_ref(key.domain, &key).map_err(error)? else {
            self.misses.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        let Some(blob) = cache.get_blob(&digest).map_err(error)? else {
            self.misses.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != key.schema_version {
            return Err(error("invalid cached JSON summary envelope"));
        }
        let value: T = serde_json::from_slice(&blob.payload).map_err(error)?;
        self.hits.fetch_add(1, Ordering::Relaxed);
        Ok(Some(value))
    }

    /// Stores a JSON-encoded summary record through the unified persistability guard (no-op when
    /// no cache is attached or the toolchain identity is ephemeral on a persistent store).
    pub fn store_json<T: serde::Serialize>(
        &self,
        make_key: impl FnOnce(&ToolchainId) -> CacheKey,
        value: &T,
    ) -> Result<(), LangError> {
        let Some((cache, toolchain)) = self.usable_cache() else {
            return Ok(());
        };
        let key = make_key(toolchain);
        let lease = cache.acquire_lease(key.domain).map_err(error)?;
        Self::put_record(cache, &key, value)?;
        drop(lease);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::{LeanLiveProbeKey, MemoryCache, TransformProbeKey};
    use crate::lang::compare::CompareLeg;
    use crate::lang::core_eval::NormativeLimits;

    #[test]
    fn outcome_envelopes_follow_each_batch_schema() {
        let store = MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        let toolchain = cache.identity.get_or_init(ToolchainId::ephemeral);
        let live = |hooks_digest| {
            OutcomeBatchKey::LeanLive(LeanLiveProbeKey {
                base_digest: "base",
                resolved_digest: blake3::hash(b"probe"),
                hooks_digest,
            })
        };
        for batch in [
            OutcomeBatchKey::Transform(TransformProbeKey),
            live("first"),
            live("second"),
        ] {
            let key = batch.to_cache_key(toolchain.clone());
            let expected = vec![CanonicalOutcome::Finished {
                value: "int(1)".into(),
            }];
            cache
                .batch(batch, expected.len(), || expected.clone())
                .expect("cold");
            let digest = store
                .get_ref(key.domain, &key)
                .expect("lookup")
                .expect("reference");
            let blob = store.get_blob(&digest).expect("read").expect("record");
            assert_eq!(blob.schema, key.schema_version);
            assert_eq!(
                cache
                    .batch(batch, expected.len(), || panic!("unexpected miss"))
                    .expect("warm"),
                expected
            );
        }
        assert_eq!(cache.hits.load(Ordering::Relaxed), 3);
        assert_eq!(cache.misses.load(Ordering::Relaxed), 3);
    }

    fn finished(i: usize) -> CanonicalOutcome {
        CanonicalOutcome::Finished {
            value: format!("v{i}"),
        }
    }

    #[test]
    fn batch_rejects_truncated_outcomes_and_read_json_tracks_misses() {
        let store = MemoryCache::new();
        let outcomes = Outcomes::new(Some(&store));
        let key = OutcomeBatchKey::Transform(TransformProbeKey);
        let err = outcomes
            .batch(key, 2, || vec![finished(0)])
            .expect_err("truncated batch must fail closed and never poison CAS");
        assert!(err.to_string().contains("batch length mismatch"));
        assert_eq!(
            outcomes
                .batch(key, 2, || vec![finished(0), finished(1)])
                .expect("subsequent valid batch must run cleanly"),
            vec![finished(0), finished(1)]
        );
        assert!(
            outcomes
                .read_json::<u32>(|tc| OutcomeBatchKey::Transform(TransformProbeKey)
                    .to_cache_key(tc.clone()))
                .is_err()
        );
        let json_key = |tc: &ToolchainId| {
            crate::lang::cache::GrammarGenSummaryKey {
                base_digest: "b",
                grammar_name: "G",
                grammar_digest: kayo_cas_core::ContentDigest::from_bytes([7u8; 32]),
                eval_fn: "",
                legs_tag: "core-eval,native",
                hooks_digest: "",
                max_k2: 1,
                max_negatives: 1,
            }
            .to_cache_key(tc.clone())
        };
        let misses_before = outcomes.misses.load(Ordering::Relaxed);
        assert!(outcomes.read_json::<u32>(json_key).expect("miss").is_none());
        assert_eq!(
            outcomes.misses.load(Ordering::Relaxed),
            misses_before + 1,
            "read_json miss must increment misses counter"
        );
    }

    /// Runs a batch of `(source, limits)` vectors; returns the outcomes and the evaluated sources.
    fn run_spec(
        outcomes: &Outcomes<'_>,
        hooks_digest: &str,
        rows: &[(&str, NormativeLimits)],
        eval: impl Fn(&str) -> CanonicalOutcome,
    ) -> (Vec<CanonicalOutcome>, Vec<String>) {
        let (sources, limits): (Vec<_>, Vec<_>) = rows.iter().copied().unzip();
        let digests: Vec<_> = sources.iter().map(|s| blake3::hash(s.as_bytes())).collect();
        let batch = SpecOutcomeKey {
            leg: CompareLeg::CoreEval,
            base_digest: "base",
            resolved_digest: blake3::hash(sources.join("\0").as_bytes()),
            driver: "source",
            hooks_digest,
            oracle_timeout_secs: 0,
            timeout_secs: 30,
            budget: 1,
            limits: &limits,
            sources: &sources,
        };
        let mut evaluated = Vec::new();
        let outs = outcomes
            .spec_batch(batch, &digests, |missing| {
                missing
                    .iter()
                    .map(|&i| {
                        evaluated.push(sources[i].to_owned());
                        eval(sources[i])
                    })
                    .collect()
            })
            .expect("batch");
        (outs, evaluated)
    }

    fn echo(source: &str) -> CanonicalOutcome {
        CanonicalOutcome::Finished {
            value: source.to_owned(),
        }
    }

    #[test]
    fn one_edited_case_reuses_every_other_spec_outcome() {
        let store = MemoryCache::new();
        let outcomes = Outcomes::new(Some(&store));
        let names: Vec<String> = (0..500).map(|i| format!("case {i}")).collect();
        let mut rows: Vec<_> = names
            .iter()
            .map(|name| (name.as_str(), NormativeLimits::DEFAULT))
            .collect();
        let run = |rows: &[_], hooks| run_spec(&outcomes, hooks, rows, echo);
        assert_eq!(run(&rows, "h").1.len(), 500);
        assert!(run(&rows, "h").1.is_empty());

        rows[250].0 = "edited";
        let (outs, evaluated) = run(&rows, "h");
        assert_eq!(evaluated, ["edited"]);
        let expected: Vec<_> = rows.iter().map(|(source, _)| echo(source)).collect();
        assert_eq!(outs, expected);
        assert_eq!(outcomes.case_hits.load(Ordering::Relaxed), 499);

        rows.swap(0, 499);
        let (outs, evaluated) = run(&rows, "h");
        assert!(evaluated.is_empty(), "a reordered corpus runs nothing");
        assert_eq!((&outs[0], &outs[499]), (&echo("case 499"), &echo("case 0")));

        rows[7].1.call_fuel += 1;
        assert_eq!(run(&rows, "h").1, ["case 7"], "limits are part of the key");
        assert_eq!(run(&rows, "other").1.len(), 500, "hooks are part of the key");
    }

    #[test]
    fn transient_cases_rerun_without_their_neighbours() {
        let store = MemoryCache::new();
        let outcomes = Outcomes::new(Some(&store));
        let rows = ["a", "slow", "b"].map(|source| (source, NormativeLimits::DEFAULT));
        let timeout = |source: &str| match source {
            "slow" => CanonicalOutcome::Incomplete {
                reason: "timeout".into(),
            },
            _ => echo(source),
        };
        assert_eq!(run_spec(&outcomes, "h", &rows, timeout).1.len(), 3);
        for _ in 0..2 {
            assert_eq!(run_spec(&outcomes, "h", &rows, timeout).1, ["slow"]);
        }
        assert_eq!(run_spec(&outcomes, "h", &rows, echo).0[1], echo("slow"));
        assert!(run_spec(&outcomes, "h", &rows, timeout).1.is_empty());
        let uncached = Outcomes::default();
        assert_eq!(run_spec(&uncached, "h", &rows, echo).1.len(), 3);
    }
}

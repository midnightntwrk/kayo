//! Verified backend outcomes shared by source and specification audits.
use crate::lang::LangError;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, OutcomeBatchKey, PersistableOutcome, ToolchainId,
};
use crate::lang::compare::CanonicalOutcome;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Default)]
pub(crate) struct Outcomes<'a> {
    pub cache: Option<&'a dyn ArtifactCache>,
    pub hits: AtomicUsize,
    pub misses: AtomicUsize,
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
        if let Some(stored) = Self::lookup::<Vec<PersistableOutcome>>(
            cache,
            key.domain,
            key.schema_version,
            &key,
        ) {
            check_vector_len(expected_len, stored.len())?;
            self.hits.fetch_add(1, Ordering::Relaxed);
            return Ok(stored.into_iter().map(Into::into).collect());
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let outs = run();
        check_vector_len(expected_len, outs.len())?;
        if !outs.is_empty()
            && let Ok(persistable) = outs
                .iter()
                .map(PersistableOutcome::try_from)
                .collect::<Result<Vec<_>, _>>()
        {
            let bytes = serde_json::to_vec(&persistable).map_err(error)?;
            // Hold a lease across blob + ref publication so a concurrent GC cannot sweep the
            // fresh, still-unreferenced blob and leave a dangling ref behind.
            let lease = cache.acquire_lease(key.domain).map_err(error)?;
            let d = cache
                .put_blob(
                    CacheArtifactKind::OutcomeRecord,
                    key.schema_version,
                    &[],
                    &bytes,
                )
                .map_err(error)?;
            cache.put_ref(key.domain, &key, d).map_err(error)?;
            drop(lease);
        }
        Ok(outs)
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
        let bytes = serde_json::to_vec(value).map_err(error)?;
        let lease = cache.acquire_lease(key.domain).map_err(error)?;
        let digest = cache
            .put_blob(
                CacheArtifactKind::OutcomeRecord,
                key.schema_version,
                &[],
                &bytes,
            )
            .map_err(error)?;
        cache.put_ref(key.domain, &key, digest).map_err(error)?;
        drop(lease);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::{LeanLiveProbeKey, MemoryCache, TransformProbeKey};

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
}

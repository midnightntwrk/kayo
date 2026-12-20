//! Verified backend outcomes shared by source and specification audits.
use crate::lang::LangError;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, OutcomeBatchKey, PersistableOutcome, ToolchainId,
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

impl<'a> Outcomes<'a> {
    pub fn new(cache: Option<&'a dyn ArtifactCache>) -> Self {
        Self {
            cache,
            ..Self::default()
        }
    }

    pub fn batch(
        &self,
        batch: OutcomeBatchKey<'_>,
        run: impl FnOnce() -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        let Some(cache) = self.cache else {
            return Ok(run());
        };
        let toolchain = self
            .identity
            .get_or_init(crate::lang::cache::detect_external_tools);
        let key = batch.to_cache_key(toolchain.clone());
        if let Some(digest) = cache.get_ref(key.domain, &key).map_err(error)?
            && let Some(blob) = cache.get_blob(&digest).map_err(error)?
        {
            if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != key.schema_version {
                return Err(error("invalid outcome envelope"));
            }
            self.hits.fetch_add(1, Ordering::Relaxed);
            let stored: Vec<PersistableOutcome> =
                serde_json::from_slice(&blob.payload).map_err(error)?;
            return Ok(stored.into_iter().map(Into::into).collect());
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let outs = run();
        if !outs.is_empty()
            && let Ok(persistable) = outs
                .iter()
                .map(PersistableOutcome::try_from)
                .collect::<Result<Vec<_>, _>>()
        {
            let bytes = serde_json::to_vec(&persistable).map_err(error)?;
            let d = cache
                .put_blob(
                    CacheArtifactKind::OutcomeRecord,
                    key.schema_version,
                    &[],
                    &bytes,
                )
                .map_err(error)?;
            cache.put_ref(key.domain, &key, d).map_err(error)?;
        }
        Ok(outs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::cache::{FuzzSpecBatchKey, MemoryCache, TransformProbeKey};

    #[test]
    fn outcome_envelopes_follow_each_batch_schema() {
        let store = MemoryCache::new();
        let cache = Outcomes::new(Some(&store));
        let toolchain = cache.identity.get_or_init(ToolchainId::dev);
        let fuzz = |hooks_digest| {
            OutcomeBatchKey::FuzzSpec(FuzzSpecBatchKey {
                base_digest: "base",
                eval_fn: "eval",
                seed: 1,
                count: 1,
                hooks_digest,
            })
        };
        for batch in [
            OutcomeBatchKey::Transform(TransformProbeKey),
            fuzz("first"),
            fuzz("second"),
        ] {
            let key = batch.to_cache_key(toolchain.clone());
            let expected = vec![CanonicalOutcome::Finished {
                value: "int(1)".into(),
            }];
            cache.batch(batch, || expected.clone()).expect("cold");
            let digest = store
                .get_ref(key.domain, &key)
                .expect("lookup")
                .expect("reference");
            let blob = store.get_blob(&digest).expect("read").expect("record");
            assert_eq!(blob.schema, key.schema_version);
            assert_eq!(
                cache
                    .batch(batch, || panic!("unexpected miss"))
                    .expect("warm"),
                expected
            );
        }
        assert_eq!(cache.hits.load(Ordering::Relaxed), 3);
        assert_eq!(cache.misses.load(Ordering::Relaxed), 3);
    }
}

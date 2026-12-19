//! Verified backend outcomes shared by source and specification audits.
use crate::lang::LangError;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, PersistableOutcome, ToolchainId,
};
use crate::lang::compare::{CanonicalOutcome, CompareLeg};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

const OUTCOMES_SCHEMA: u16 = 2;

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
        domain: &'static str,
        leg: CompareLeg,
        inputs: &[&[u8]],
        run: impl FnOnce() -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        let Some(cache) = self.cache else {
            return Ok(run());
        };
        let toolchain = self
            .identity
            .get_or_init(crate::lang::cache::detect_external_tools);
        let mut parts: Vec<&[u8]> = Vec::with_capacity(inputs.len() + 1);
        parts.push(leg.as_str().as_bytes());
        parts.extend_from_slice(inputs);
        let key = CacheKey::from_parts(domain, OUTCOMES_SCHEMA, toolchain.clone(), &parts);
        if let Some(digest) = cache.get_ref(domain, &key).map_err(error)?
            && let Some(blob) = cache.get_blob(&digest).map_err(error)?
        {
            if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != OUTCOMES_SCHEMA {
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
                .put_blob(CacheArtifactKind::OutcomeRecord, OUTCOMES_SCHEMA, &[], &bytes)
                .map_err(error)?;
            cache.put_ref(domain, &key, d).map_err(error)?;
        }
        Ok(outs)
    }
}

//! Verified backend outcomes shared by source and specification audits.
use crate::lang::LangError;
use crate::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId, update_len_prefixed,
};
use crate::lang::compare::{CanonicalOutcome, CompareLeg, resolve_kore_lean_binary};
use kayo_kore::ContentDigest;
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
        domain: &'static str,
        leg: CompareLeg,
        inputs: &[&[u8]],
        run: impl FnOnce() -> Vec<CanonicalOutcome>,
    ) -> Result<Vec<CanonicalOutcome>, LangError> {
        let Some(cache) = self.cache else {
            return Ok(run());
        };
        let toolchain = self.identity.get_or_init(|| {
            let mut id = ToolchainId::detect_external_tools();
            if let Some(path) = resolve_kore_lean_binary()
                && let Ok(bytes) = std::fs::read(path)
            {
                id.exe_digest.push_str(&blake3::hash(&bytes).to_hex());
            }
            id
        });
        let mut hash = blake3::Hasher::new();
        update_len_prefixed(&mut hash, leg.as_str().as_bytes());
        for input in inputs {
            update_len_prefixed(&mut hash, input);
        }
        let key = CacheKey::new(
            domain,
            1,
            toolchain.clone(),
            ContentDigest::from_bytes(*hash.finalize().as_bytes()),
        );
        if let Some(digest) = cache.get_ref(domain, &key).map_err(error)?
            && let Some(blob) = cache.get_blob(&digest).map_err(error)?
        {
            if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != 1 {
                return Err(error("invalid outcome envelope"));
            }
            self.hits.fetch_add(1, Ordering::Relaxed);
            return serde_json::from_slice(&blob.payload).map_err(error);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let outs = run();
        if !outs.is_empty()
            && outs.iter().all(|out| {
                matches!(
                    out,
                    CanonicalOutcome::Finished { .. } | CanonicalOutcome::Refused { .. }
                )
            })
        {
            let bytes = serde_json::to_vec(&outs).map_err(error)?;
            let d = cache
                .put_blob(CacheArtifactKind::OutcomeRecord, 1, &[], &bytes)
                .map_err(error)?;
            cache.put_ref(domain, &key, d).map_err(error)?;
        }
        Ok(outs)
    }
}

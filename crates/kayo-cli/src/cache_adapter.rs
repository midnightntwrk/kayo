//! CLI adapter bridging `kayo-dsl`'s storage-agnostic [`ArtifactCache`] trait to
//! `kayo-check`'s locked on-disk [`CasStore`].

use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::sync::Arc;

use kayo_check::cas::{CasStats, RefPrunePolicy, RefPruneReport, VerifyReport};
use kayo_check::{CasStore, CheckError, GcOptions, GcReport};
use kayo_dsl::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheBlob, CacheError, CacheKey, CacheLeaseGuard,
};
use kayo_kore::ContentDigest;
use serde::Serialize;

use crate::CliError;

/// Arguments for `kayo cache`.
#[derive(Debug, clap::Args)]
pub struct CacheArgs {
    /// CAS directory (defaults to the per-user cache).
    #[arg(long, global = true)]
    pub cache_dir: Option<PathBuf>,
    /// Maintenance action.
    #[command(subcommand)]
    pub action: CacheAction,
}

/// Subverbs for `kayo cache`.
#[derive(Debug, clap::Subcommand)]
pub enum CacheAction {
    /// Optionally prune stale refs, then sweep blobs no ref, root, or live lease reaches.
    Gc {
        /// Report what would be removed without deleting anything.
        #[arg(long)]
        dry_run: bool,
        /// Before sweeping, remove refs last written more than this many days ago.
        #[arg(long, value_name = "DAYS")]
        max_age_days: Option<u64>,
        /// Before sweeping, remove refs written before the running `kayo` executable was built.
        #[arg(long)]
        prune_stale_toolchains: bool,
        /// Sweep even when no ref or root remains, emptying the store.
        #[arg(long = "all")]
        allow_empty_roots: bool,
    },
    /// Re-hash every blob and ref, moving corrupt entries to `corrupt/`.
    Verify {
        /// Report corruption without quarantining it.
        #[arg(long)]
        dry_run: bool,
    },
    /// Report blob, ref, root, lease, and quarantine counts.
    Stats,
}

#[derive(Debug, Serialize)]
struct CacheCommandReport {
    dir: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    prune: Option<RefPruneReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    gc: Option<GcReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify: Option<VerifyReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stats: Option<CasStats>,
}

/// Runs `kayo cache`, returning `(clean, rendered)`.
///
/// `verify` is unclean when any blob or ref is corrupt or dangling.
///
/// # Errors
/// Returns [`CliError`] when no cache directory resolves, the store is missing, or a CAS
/// operation fails.
pub fn run_cache(args: &CacheArgs, json: bool) -> Result<(bool, String), CliError> {
    let dir = args
        .cache_dir
        .clone()
        .or_else(default_user_cas_dir)
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "no cache directory: pass --cache-dir or set an absolute XDG_CACHE_HOME or HOME"
                    .to_owned(),
            )
        })?;
    if !dir.is_dir() {
        return Err(CliError::InvalidArgument(format!(
            "no content-addressed cache at {}",
            dir.display()
        )));
    }
    let store = CasStore::open(&dir)?;
    let mut report = CacheCommandReport {
        dir,
        prune: None,
        gc: None,
        verify: None,
        stats: None,
    };
    let clean = match &args.action {
        CacheAction::Gc {
            dry_run,
            max_age_days,
            prune_stale_toolchains,
            allow_empty_roots,
        } => {
            if max_age_days.is_some() || *prune_stale_toolchains {
                report.prune = Some(store.prune_refs(RefPrunePolicy {
                    max_age_secs: max_age_days.map(|days| days.saturating_mul(86_400)),
                    non_current_toolchain: *prune_stale_toolchains,
                    dry_run: *dry_run,
                })?);
            }
            report.gc = Some(store.gc_with_config(
                &[],
                GcOptions {
                    dry_run: *dry_run,
                    allow_empty_roots: *allow_empty_roots,
                    ..GcOptions::default()
                },
            )?);
            true
        }
        CacheAction::Verify { dry_run } => {
            let verified = store.verify(!*dry_run)?;
            let clean = verified.blobs_corrupt == 0
                && verified.refs_corrupt == 0
                && verified.refs_dangling == 0;
            report.verify = Some(verified);
            clean
        }
        CacheAction::Stats => {
            report.stats = Some(store.stats()?);
            true
        }
    };
    let rendered = if json {
        let mut rendered = serde_json::to_string_pretty(&report)?;
        rendered.push('\n');
        rendered
    } else {
        render_cache_report(&report)
    };
    Ok((clean, rendered))
}

fn render_cache_report(report: &CacheCommandReport) -> String {
    let mut out = format!("cache: {}\n", report.dir.display());
    if let Some(prune) = &report.prune {
        let verb = if prune.dry_run { "would prune" } else { "pruned" };
        let _ = writeln!(
            out,
            "refs: {verb} {}/{}, {} quarantined",
            prune.pruned, prune.inspected, prune.quarantined
        );
    }
    if let Some(gc) = &report.gc {
        let verb = if gc.dry_run { "would sweep" } else { "swept" };
        let _ = writeln!(
            out,
            "blobs: kept {} ({} bytes), {verb} {} ({} bytes), {} quarantined",
            gc.kept_entries, gc.kept_bytes, gc.swept_entries, gc.swept_bytes, gc.quarantined_entries
        );
    }
    if let Some(verify) = &report.verify {
        let _ = writeln!(
            out,
            "blobs: {} ok, {} corrupt",
            verify.blobs_ok, verify.blobs_corrupt
        );
        let _ = writeln!(
            out,
            "refs: {} ok, {} corrupt, {} dangling",
            verify.refs_ok, verify.refs_corrupt, verify.refs_dangling
        );
        let _ = writeln!(out, "quarantined: {}", verify.quarantined);
        for failure in &verify.failures {
            let _ = writeln!(out, "  {failure}");
        }
    }
    if let Some(stats) = &report.stats {
        let _ = writeln!(out, "blobs: {} ({} bytes)", stats.blobs, stats.blob_bytes);
        for (namespace, count) in &stats.refs_by_namespace {
            let _ = writeln!(out, "refs/{namespace}: {count}");
        }
        let _ = writeln!(out, "run-artifacts: {}", stats.run_artifact_refs);
        let _ = writeln!(out, "gc roots: {}, leases: {}", stats.gc_roots, stats.leases);
        let _ = writeln!(
            out,
            "quarantined: {} ({} bytes)",
            stats.quarantined, stats.quarantined_bytes
        );
    }
    out
}

/// Returns the default per-UID user CAS directory (`$XDG_CACHE_HOME/kayo/cas` or
/// `$HOME/.cache/kayo/cas`), or `None` when neither yields an absolute path.
///
/// Never falls back to a working-directory-relative path.
#[must_use]
pub fn default_user_cas_dir() -> Option<PathBuf> {
    user_cas_dir_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

/// Resolves the user CAS directory from explicit `XDG_CACHE_HOME` and `HOME` values.
///
/// Empty or relative values are ignored, so the result is always absolute or `None`.
#[must_use]
pub fn user_cas_dir_from(xdg: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    let absolute = |value: Option<OsString>| {
        value
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    };
    absolute(xdg)
        .map(|xdg| xdg.join("kayo").join("cas"))
        .or_else(|| absolute(home).map(|home| home.join(".cache").join("kayo").join("cas")))
}

/// [`ArtifactCache`] adapter backed by `kayo-check`'s locked, self-verifying [`CasStore`].
#[derive(Clone, Debug)]
pub struct CasArtifactCache {
    store: Arc<CasStore>,
}

impl CasArtifactCache {
    /// Wraps an already-opened [`CasStore`].
    #[must_use]
    pub const fn new(store: Arc<CasStore>) -> Self {
        Self { store }
    }

    /// Opens or initializes a [`CasStore`] at `root` and wraps it as an [`ArtifactCache`].
    ///
    /// # Errors
    /// Returns [`CacheError`] if the store directory cannot be created.
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, CacheError> {
        let store = CasStore::open(root).map_err(map_check_error)?;
        Ok(Self {
            store: Arc::new(store),
        })
    }

    /// Returns a reference to the underlying [`CasStore`].
    #[must_use]
    pub fn store(&self) -> &CasStore {
        &self.store
    }
}

impl ArtifactCache for CasArtifactCache {
    fn put_blob(
        &self,
        kind: CacheArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        self.store
            .put_blob_with_refs(kind, schema, refs, payload)
            .map_err(map_check_error)
    }

    fn get_blob(&self, digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError> {
        let Some(stored) = self
            .store
            .get_blob_envelope(digest)
            .map_err(map_check_error)?
        else {
            return Ok(None);
        };
        Ok(Some(CacheBlob {
            kind: stored.kind,
            schema: stored.schema,
            refs: stored.refs,
            payload: stored.payload,
        }))
    }

    fn put_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), CacheError> {
        self.store
            .put_cache_ref(namespace, key, target)
            .map_err(map_check_error)
    }

    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        self.store
            .get_cache_ref(namespace, key)
            .map_err(map_check_error)
    }

    fn acquire_lease(&self, owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        let lease = self.store.acquire_lease(owner).map_err(map_check_error)?;
        Ok(CacheLeaseGuard::wrap(lease))
    }

    fn is_persistent(&self) -> bool {
        true
    }
}

fn map_check_error(err: CheckError) -> CacheError {
    match err {
        CheckError::StoreIntegrity(msg) => CacheError::Integrity(msg),
        CheckError::Serialization(msg) => CacheError::Serialization(msg),
        CheckError::EphemeralToolchain {
            namespace,
            exe_digest,
        } => CacheError::EphemeralToolchain {
            namespace,
            exe_digest,
        },
        other => CacheError::Io(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::path::PathBuf;

    use kayo_dsl::lang::cache::{
        ArtifactCache, CacheArtifactKind, CacheError, CacheKey, ToolchainId,
        compute_cache_blob_digest,
    };
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{CasArtifactCache, user_cas_dir_from};

    fn persistable_test_toolchain() -> ToolchainId {
        ToolchainId {
            exe_digest: "0123456789abcdef".repeat(4),
            ..ToolchainId::ephemeral()
        }
    }

    #[test]
    fn user_cas_dir_from_never_relative() {
        assert_eq!(user_cas_dir_from(None, None), None);
        assert_eq!(
            user_cas_dir_from(Some(OsString::new()), Some(OsString::from("/tmp/kayo-test-user"))),
            Some(PathBuf::from("/tmp/kayo-test-user/.cache/kayo/cas"))
        );
        assert_eq!(
            user_cas_dir_from(Some(OsString::from("/xdg")), Some(OsString::from("/tmp/kayo-test-user"))),
            Some(PathBuf::from("/xdg/kayo/cas"))
        );
        assert_eq!(
            user_cas_dir_from(Some(OsString::from("rel")), Some(OsString::from("also-rel"))),
            None
        );
        assert_eq!(user_cas_dir_from(None, Some(OsString::new())), None);
        if let Some(dir) = super::default_user_cas_dir() {
            assert!(dir.is_absolute());
        }
    }

    #[test]
    fn cache_command_reports_stats_verifies_and_collects() {
        use clap::Parser as _;

        let dir = tempdir().expect("create tempdir");
        let cas = dir.path().join("cas");
        let cache = CasArtifactCache::open(&cas).expect("open cas adapter");
        cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"orphan")
            .expect("put orphan");
        let cas_arg = cas.to_str().expect("utf-8 tempdir").to_owned();
        let run = |argv: &[&str]| {
            let cli = crate::Cli::parse_from(
                ["kayo", "cache", "--cache-dir", cas_arg.as_str()]
                    .into_iter()
                    .chain(argv.iter().copied()),
            );
            let crate::Command::Cache(args) = cli.command else {
                panic!("expected Command::Cache");
            };
            super::run_cache(&args, true).expect("cache command")
        };

        let (clean, stats) = run(&["stats"]);
        assert!(clean);
        assert!(stats.contains("\"blobs\": 1"), "{stats}");
        let (clean, verify) = run(&["verify"]);
        assert!(clean, "{verify}");
        let (_, dry) = run(&["gc", "--all", "--dry-run"]);
        assert!(dry.contains("\"swept_entries\": 1"), "{dry}");
        assert_eq!(cache.store().entry_count().expect("count"), 1);
        run(&["gc", "--all"]);
        assert_eq!(cache.store().entry_count().expect("count"), 0);
    }

    #[test]
    fn cas_adapter_rejects_ephemeral() {
        let dir = tempdir().expect("create tempdir");
        let cache = CasArtifactCache::open(dir.path().join("cas")).expect("open cas adapter");
        assert!(cache.is_persistent());
        let target = cache
            .put_blob(CacheArtifactKind::OutcomeRecord, 1, &[], b"x")
            .expect("put blob");
        let key = CacheKey::from_parts("ns", 1, ToolchainId::ephemeral(), &[b"in"]);
        let err = cache
            .put_ref("ns", &key, target)
            .expect_err("persistent adapter must refuse ephemeral identity");
        assert!(matches!(err, CacheError::EphemeralToolchain { .. }));
        assert_eq!(cache.get_ref("ns", &key).expect("lookup"), None);
    }

    #[test]
    fn cas_artifact_cache_roundtrip_digest_parity_and_gc_survival() {
        let dir = tempdir().expect("create tempdir");
        let cache = CasArtifactCache::open(dir.path().join("cas")).expect("open cas adapter");

        let lease = cache.acquire_lease("adapter-test").expect("acquire lease");
        let leaf = cache
            .put_blob(CacheArtifactKind::DepSet, 1, &[], b"dep-leaf")
            .expect("put leaf");
        let expected_leaf =
            compute_cache_blob_digest(CacheArtifactKind::DepSet, 1, &[], b"dep-leaf");
        assert_eq!(
            leaf, expected_leaf,
            "kayo-dsl and kayo-check blob digests must agree byte-for-byte"
        );

        let parent = cache
            .put_blob(CacheArtifactKind::ElaboratedCore, 1, &[leaf], b"core-ir")
            .expect("put parent");
        let key = CacheKey::new(
            "elaborated-core",
            1,
            persistable_test_toolchain(),
            ContentDigest::from_bytes(*blake3::hash(b"source-file").as_bytes()),
        );
        cache
            .put_ref("elaborated-core", &key, parent)
            .expect("put ref");
        drop(lease);

        let orphan = cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"orphan-table")
            .expect("put orphan");

        let report = cache.store().gc(&[]).expect("GC keeps ref-rooted graph");
        assert_eq!(report.kept_entries, 2);
        assert_eq!(report.swept_entries, 1);

        assert_eq!(
            cache.get_ref("elaborated-core", &key).expect("get ref"),
            Some(parent)
        );
        let loaded = cache
            .get_blob(&parent)
            .expect("get parent")
            .expect("parent survives GC");
        assert_eq!(loaded.kind, CacheArtifactKind::ElaboratedCore);
        assert_eq!(loaded.refs, vec![leaf]);
        assert_eq!(loaded.payload, b"core-ir");
        assert!(cache.get_blob(&leaf).expect("leaf survives GC").is_some());
        assert!(cache.get_blob(&orphan).expect("orphan swept").is_none());
    }

    #[test]
    fn eval_program_cached_persists_witness_and_depset_across_cas_gc() {
        use kayo_dsl::lang::depset::eval_program_cached;
        use kayo_dsl::lang::elaborate_spec;

        let dir = tempdir().expect("create tempdir");
        let cas_path = dir.path().join("cas");
        let cache = CasArtifactCache::open(&cas_path).expect("open cas adapter");
        let tc = persistable_test_toolchain();

        let base_src = r"
fn hot(x: Int) -> Int { x + 1 }
fn cold(x: Int) -> Int { x + 100 }
fn entry(x: Int) -> Int { if (x > 0) { hot(x) } else { cold(x) } }
test positive { entry(5) }
";
        let base = elaborate_spec(base_src).expect("base");
        let first =
            eval_program_cached(&base, &cache, &tc, "cli-cas/positive").expect("first cached eval");
        assert!(!first.cache_hit);

        let orphan = cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"unreachable")
            .expect("put orphan");
        let gc = cache
            .store()
            .gc(&[])
            .expect("GC keeps OutcomeRecord + DepSet");
        assert_eq!(gc.kept_entries, 2);
        assert_eq!(gc.swept_entries, 1);
        assert!(cache.get_blob(&orphan).expect("check orphan").is_none());

        // Re-open CAS from disk and verify dead-branch Spec-EMI edit hits the persisted witness.
        let reopened = CasArtifactCache::open(&cas_path).expect("reopen cas adapter");
        let dead_branch_mut =
            elaborate_spec(&base_src.replace("x + 100", "x * 555")).expect("mutated");
        assert_ne!(base.semantic_digest, dead_branch_mut.semantic_digest);
        let hit = eval_program_cached(&dead_branch_mut, &reopened, &tc, "cli-cas/positive")
            .expect("reopened Spec-EMI hit");
        assert!(hit.cache_hit);
        assert_eq!(hit.witness.outcome_summary, first.witness.outcome_summary);
    }
}

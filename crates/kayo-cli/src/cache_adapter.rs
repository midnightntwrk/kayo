//! `kayo cache` maintenance over the locked on-disk [`CasStore`] and per-user CAS directory
//! resolution.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use kayo_cas_core::ContentDigest;
use kayo_cas_core::store::{
    ActiveKeySource, CasStats, CasStore, GcOptions, GcReport, GcRootEntry, RefPrunePolicy,
    RefPruneReport, VerifyReport, parse_digest_hex,
};
use kayo_lang_verify::lang::v2_store::TransparencyLog;
use serde::Serialize;

use crate::CliError;
use crate::tlog_cmd::{LOG_FILE, log_err, resolve_log_file};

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
        /// Transparency log file(s) whose non-revoked certificates, sign-offs, and revocation
        /// records are pinned as GC roots.
        #[arg(long = "log", value_name = "PATH")]
        logs: Vec<PathBuf>,
    },
    /// Re-hash every blob and ref, moving corrupt entries to `corrupt/`.
    Verify {
        /// Report corruption without quarantining it.
        #[arg(long)]
        dry_run: bool,
    },
    /// Report blob, ref, root, lease, and quarantine counts.
    Stats,
    /// Pin a blob and its entire transitive dependency graph under a named persistent GC root.
    Pin {
        /// Safe identifier for the persistent GC root under `gcroots/<root-name>.root`.
        root_name: String,
        /// 64-character hex BLAKE3 digest of the root blob to pin.
        digest: String,
    },
    /// Remove a named persistent GC root pin so unreachable blobs can be swept by `gc`.
    Unpin {
        /// Persistent GC root name to unregister.
        root_name: String,
    },
    /// List all verified persistent GC root pins.
    Pins,
}

#[derive(Debug, Serialize)]
struct CachePinReport {
    root_name: String,
    target: String,
    pinned_blobs: usize,
}

#[derive(Debug, Serialize)]
struct CacheUnpinReport {
    root_name: String,
    removed: bool,
}

#[derive(Debug, Serialize)]
struct CacheCommandReport {
    schema: &'static str,
    dir: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    prune: Option<RefPruneReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    gc: Option<GcReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify: Option<VerifyReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stats: Option<CasStats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pin: Option<CachePinReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unpin: Option<CacheUnpinReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pins: Option<Vec<GcRootEntry>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tlog_roots: Option<usize>,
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
        schema: "kayo-cache/1",
        dir: dir.clone(),
        prune: None,
        gc: None,
        verify: None,
        stats: None,
        pin: None,
        unpin: None,
        pins: None,
        tlog_roots: None,
    };
    let clean = match &args.action {
        CacheAction::Gc {
            dry_run,
            max_age_days,
            prune_stale_toolchains,
            allow_empty_roots,
            logs,
        } => {
            if max_age_days.is_some() || *prune_stale_toolchains {
                report.prune = Some(store.prune_refs(RefPrunePolicy {
                    max_age_secs: max_age_days.map(|days| days.saturating_mul(86_400)),
                    non_current_toolchain: *prune_stale_toolchains,
                    dry_run: *dry_run,
                })?);
            }
            let extra_roots = collect_tlog_gc_roots(&dir, logs)?;
            let active_sources: Vec<ActiveKeySource> = if extra_roots.is_empty() {
                Vec::new()
            } else {
                report.tlog_roots = Some(extra_roots.len());
                vec![ActiveKeySource::Digests(extra_roots)]
            };
            report.gc = Some(store.gc_with_config(
                &active_sources,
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
        CacheAction::Pin { root_name, digest } => {
            let parsed = parse_digest_hex(digest)
                .map_err(|err| CliError::InvalidArgument(format!("invalid digest `{digest}`: {err}")))?;
            let pinned_blobs = store.pin_blob_graph(root_name, parsed)?;
            report.pin = Some(CachePinReport {
                root_name: root_name.clone(),
                target: parsed.to_string(),
                pinned_blobs,
            });
            true
        }
        CacheAction::Unpin { root_name } => {
            let removed = store.unregister_gc_root(root_name)?;
            report.unpin = Some(CacheUnpinReport {
                root_name: root_name.clone(),
                removed,
            });
            true
        }
        CacheAction::Pins => {
            report.pins = Some(store.list_gc_roots()?);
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
    if let Some(pin) = &report.pin {
        let _ = writeln!(
            out,
            "pinned root `{}` -> {} ({} blob(s))",
            pin.root_name, pin.target, pin.pinned_blobs
        );
    }
    if let Some(unpin) = &report.unpin {
        if unpin.removed {
            let _ = writeln!(out, "unpinned root `{}`", unpin.root_name);
        } else {
            let _ = writeln!(out, "root `{}` was not pinned", unpin.root_name);
        }
    }
    if let Some(pins) = &report.pins {
        let _ = writeln!(out, "pins: {}", pins.len());
        for entry in pins {
            let _ = writeln!(
                out,
                "  {} -> {} (updated {})",
                entry.name, entry.target, entry.updated_unix_secs
            );
        }
    }
    out
}

/// Best-effort persistence of one exploratory campaign receipt into the user's CAS store.
///
/// Warns on standard error when the store cannot be opened or written.
/// Skips persistence when the current executable has no digest or no user cache directory resolves,
/// matching `kayo hillclimb`'s cache policy.
pub fn record_user_campaign_receipt(
    target: &std::path::Path,
    receipt: &kayo_dsl::lang::campaign::CampaignReceipt,
) {
    if kayo_cas_core::exe_fingerprint().is_none() {
        return;
    }
    let Some(dir) = default_user_cas_dir() else {
        return;
    };
    if let Err(reason) = persist_campaign_receipt(&dir, target, receipt) {
        eprintln!(
            "warning: the `{}` campaign receipt was not saved to {}: {reason}",
            receipt.kind.as_str(),
            dir.display()
        );
    }
}

/// Collects CAS GC roots from every explicitly supplied `--log` plus any adjacent
/// `<cache_dir>/transparency-log.ndjson`.
fn collect_tlog_gc_roots(
    cache_dir: &Path,
    explicit_logs: &[PathBuf],
) -> Result<BTreeSet<ContentDigest>, CliError> {
    let mut paths: Vec<PathBuf> = explicit_logs.iter().map(|p| resolve_log_file(p)).collect();
    let default_log = cache_dir.join(LOG_FILE);
    if default_log.is_file() && !paths.contains(&default_log) {
        paths.push(default_log);
    }
    let mut roots = BTreeSet::new();
    for path in paths {
        let log = TransparencyLog::open(&path).map_err(|e| log_err(&e))?;
        roots.extend(log.gc_roots().map_err(|e| log_err(&e))?);
    }
    Ok(roots)
}

/// Normalizes a campaign target path to match `kayo hillclimb`'s `canonical_project_id`:
/// strips a trailing `kayo.toml` file name to its parent directory before resolving any
/// sibling `hillclimb.toml` / `FLOW.toml`.
#[must_use]
pub(crate) fn canonical_campaign_target(target: &Path) -> PathBuf {
    let base = if target.file_name().is_some_and(|n| n == "kayo.toml") && target.is_file() {
        target.parent().unwrap_or(target)
    } else {
        target
    };
    kayo_dsl::lang::flow::resolve_hillclimb_manifest(base)
}

fn persist_campaign_receipt(
    dir: &std::path::Path,
    target: &std::path::Path,
    receipt: &kayo_dsl::lang::campaign::CampaignReceipt,
) -> Result<(), String> {
    let store = CasStore::open(dir).map_err(|e| format!("open the store: {e}"))?;
    let resolved = canonical_campaign_target(target);
    let project_id = kayo_dsl::lang::campaign::canonical_project_id(&resolved);
    let toolchain = kayo_dsl::lang::cache::detect_external_tools();
    kayo_dsl::lang::campaign::record_campaign_receipt(&store, toolchain, &project_id, receipt)
}

/// Default per-user CAS directory (`$XDG_CACHE_HOME/kayo/cas` or `$HOME/.cache/kayo/cas`), or
/// `None` when neither yields an absolute path.
///
/// Never falls back to a working-directory-relative path.
#[must_use]
pub fn default_user_cas_dir() -> Option<PathBuf> {
    user_cas_dir_from(
        kayo_process::env_config::xdg_cache_home(),
        kayo_process::env_config::home_dir(),
    )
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

#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::path::PathBuf;

    use kayo_cas_core::store::CasStore;
    use kayo_dsl::lang::cache::{
        ArtifactCache, CacheArtifactKind, CacheError, CacheKey, ToolchainId,
        compute_cache_blob_digest,
    };
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::user_cas_dir_from;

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
        let store = CasStore::open(&cas).expect("open cas");
        store
            .put_blob(CacheArtifactKind::LalrTable, b"orphan")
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
        assert_eq!(store.entry_count().expect("count"), 1);
        run(&["gc", "--all"]);
        assert_eq!(store.entry_count().expect("count"), 0);
    }

    #[test]
    fn campaign_receipt_persistence_reports_open_and_write_failures() {
        use kayo_dsl::lang::campaign::{
            CAMPAIGN_RECEIPT_SCHEMA, CampaignKind, CampaignReceipt, CampaignStatus,
        };

        let dir = tempdir().expect("create tempdir");
        let receipt = CampaignReceipt {
            schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
            kind: CampaignKind::Fuzz,
            spec_world1_digest: "ab".repeat(32),
            subject_or_adapter: None,
            status: CampaignStatus::Clean,
            trials: None,
            steps: None,
            seed: None,
            max_exponent_tenths: None,
            crash_depth: None,
            summary: String::new(),
            findings_preview: Vec::new(),
            recorded_at_unix: 0,
        };
        let persist =
            |cas: &std::path::Path| super::persist_campaign_receipt(cas, dir.path(), &receipt);

        persist(&dir.path().join("cas")).expect("writable store");

        let file = dir.path().join("file");
        std::fs::write(&file, b"").expect("write");
        let err = persist(&file).expect_err("the store root is a file");
        assert!(err.contains("open"), "{err}");

        let blocked = dir.path().join("blocked");
        let store = CasStore::open(&blocked).expect("open cas");
        std::fs::write(store.tmp_dir(), b"").expect("write");
        let err = persist(&blocked).expect_err("the temporary directory is a file");
        assert!(err.contains("campaign receipt blob"), "{err}");
    }

    #[test]
    fn cas_store_artifact_cache_rejects_ephemeral() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let cache: &dyn ArtifactCache = &store;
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
    fn cas_store_artifact_cache_roundtrip_digest_parity_and_gc_survival() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let cache: &dyn ArtifactCache = &store;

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

        let report = store.gc(&[]).expect("GC keeps ref-rooted graph");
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
        let store = CasStore::open(&cas_path).expect("open cas");
        let cache: &dyn ArtifactCache = &store;
        let tc = persistable_test_toolchain();

        let base_src = r"
fn hot(x: Int) -> Int { x + 1 }
fn cold(x: Int) -> Int { x + 100 }
fn entry(x: Int) -> Int { if (x > 0) { hot(x) } else { cold(x) } }
test positive { entry(5) }
";
        let base = elaborate_spec(base_src).expect("base");
        let first =
            eval_program_cached(&base, cache, &tc, "cli-cas/positive").expect("first cached eval");
        assert!(!first.cache_hit);

        let orphan = cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"unreachable")
            .expect("put orphan");
        let gc = store.gc(&[]).expect("GC keeps OutcomeRecord + DepSet");
        assert_eq!(gc.kept_entries, 2);
        assert_eq!(gc.swept_entries, 1);
        assert!(cache.get_blob(&orphan).expect("check orphan").is_none());

        // Re-open CAS from disk and verify dead-branch Spec-EMI edit hits the persisted witness.
        let reopened = CasStore::open(&cas_path).expect("reopen cas");
        let dead_branch_mut =
            elaborate_spec(&base_src.replace("x + 100", "x * 555")).expect("mutated");
        assert_ne!(base.semantic_digest, dead_branch_mut.semantic_digest);
        let hit = eval_program_cached(&dead_branch_mut, &reopened, &tc, "cli-cas/positive")
            .expect("reopened Spec-EMI hit");
        assert!(hit.cache_hit);
        assert_eq!(hit.witness.outcome_summary, first.witness.outcome_summary);
    }

    #[test]
    fn cache_pin_pins_and_unpin_protect_blob_graph_from_gc() {
        use clap::Parser as _;
        use serde_json::Value;

        let dir = tempdir().expect("create tempdir");
        let cas = dir.path().join("cas");
        let store = CasStore::open(&cas).expect("open cas");
        let leaf = store
            .put_blob(CacheArtifactKind::DepSet, b"pinned-leaf")
            .expect("put leaf");
        let root = store
            .put_blob_with_refs(CacheArtifactKind::KayoTrace, 1, &[leaf], b"pinned-trace")
            .expect("put root");
        let orphan = store
            .put_blob(CacheArtifactKind::LalrTable, b"unpinned-orphan")
            .expect("put orphan");

        let cas_arg = cas.to_str().expect("utf-8 tempdir").to_owned();
        let run = |argv: &[&str], json_out: bool| {
            let cli = crate::Cli::parse_from(
                ["kayo", "cache", "--cache-dir", cas_arg.as_str()]
                    .into_iter()
                    .chain(argv.iter().copied()),
            );
            let crate::Command::Cache(args) = cli.command else {
                panic!("expected Command::Cache");
            };
            super::run_cache(&args, json_out)
        };

        let root_hex = root.to_string();
        let (clean, pin_json) = run(&["pin", "trace-incident-1", &root_hex], true).expect("pin");
        assert!(clean);
        let pin_val: Value = serde_json::from_str(&pin_json).expect("pin json");
        assert_eq!(pin_val["pin"]["root_name"], "trace-incident-1");
        assert_eq!(pin_val["pin"]["target"], root_hex);
        assert_eq!(pin_val["pin"]["pinned_blobs"], 2);

        let (clean, listed_json) = run(&["pins"], true).expect("pins json");
        assert!(clean);
        let listed_val: Value = serde_json::from_str(&listed_json).expect("pins json");
        assert_eq!(listed_val["pins"].as_array().map(Vec::len), Some(1));
        assert_eq!(listed_val["pins"][0]["name"], "trace-incident-1");

        let (clean, listed_text) = run(&["pins"], false).expect("pins text");
        assert!(clean);
        assert!(listed_text.contains("trace-incident-1"), "{listed_text}");

        let (clean, gc_json) = run(&["gc"], true).expect("gc with pin");
        assert!(clean);
        let gc_val: Value = serde_json::from_str(&gc_json).expect("gc json");
        assert_eq!(gc_val["gc"]["kept_entries"], 2);
        assert_eq!(gc_val["gc"]["swept_entries"], 1);
        assert!(store.get_blob(&root).expect("root kept").is_some());
        assert!(store.get_blob(&leaf).expect("leaf kept").is_some());
        assert!(store.get_blob(&orphan).expect("orphan swept").is_none());

        let (clean, unpin_json) = run(&["unpin", "trace-incident-1"], true).expect("unpin");
        assert!(clean);
        let unpin_val: Value = serde_json::from_str(&unpin_json).expect("unpin json");
        assert_eq!(unpin_val["unpin"]["removed"], true);

        let (clean, empty_pins) = run(&["pins"], true).expect("pins after unpin");
        assert!(clean);
        let empty_val: Value = serde_json::from_str(&empty_pins).expect("empty pins json");
        assert_eq!(empty_val["pins"].as_array().map(Vec::len), Some(0));

        let _ = run(&["gc", "--all"], true).expect("gc --all after unpin");
        assert_eq!(store.entry_count().expect("count"), 0);

        let bad = run(&["pin", "bad-root", "not-a-hex-digest"], true);
        assert!(bad.is_err());
    }

    #[test]
    fn cache_gc_respects_transparency_log_gc_roots() {
        use clap::Parser as _;
        use kayo_lang_verify::lang::v2_store::{LogEvent, TransparencyLog};

        let dir = tempdir().expect("tempdir");
        let cas = dir.path().join("cas");
        let store = CasStore::open(&cas).expect("open cas");
        let pinned = store
            .put_blob(CacheArtifactKind::EdgeCert, b"pinned-cert")
            .expect("put pinned");
        let orphan = store
            .put_blob(CacheArtifactKind::LalrTable, b"orphan-blob")
            .expect("put orphan");

        let log_path = dir.path().join("transparency-log.ndjson");
        let log = TransparencyLog::open(&log_path).expect("open log");
        log.append(LogEvent::Inclusion {
            cert_digest: pinned,
            verdict_digest: ContentDigest::from_bytes([0x42; 32]),
        })
        .expect("append inclusion");

        let cas_arg = cas.to_str().expect("utf-8").to_owned();
        let log_arg = log_path.to_str().expect("utf-8").to_owned();
        let cli = crate::Cli::parse_from([
            "kayo",
            "cache",
            "--cache-dir",
            cas_arg.as_str(),
            "gc",
            "--log",
            log_arg.as_str(),
        ]);
        let crate::Command::Cache(args) = cli.command else {
            panic!("expected Command::Cache");
        };
        let (clean, rendered) = super::run_cache(&args, true).expect("gc");
        assert!(clean, "{rendered}");
        assert!(rendered.contains("\"tlog_roots\": 1"), "{rendered}");
        assert!(store.get_blob(&pinned).expect("get pinned").is_some());
        assert!(store.get_blob(&orphan).expect("get orphan").is_none());
    }

    #[test]
    fn campaign_target_strips_kayo_toml_to_match_hillclimb_project_id() {
        let dir = tempdir().expect("tempdir");
        let manifest = dir.path().join("kayo.toml");
        std::fs::write(&manifest, "[package]\nname = \"app\"\nentry = \"main.kayo\"\n")
            .expect("write");
        assert_eq!(
            super::canonical_campaign_target(&manifest),
            dir.path(),
            "without hillclimb.toml, kayo.toml normalizes to its parent directory"
        );
        let hillclimb = dir.path().join("hillclimb.toml");
        std::fs::write(&hillclimb, "").expect("write hillclimb.toml");
        assert_eq!(
            super::canonical_campaign_target(&manifest),
            hillclimb,
            "with hillclimb.toml beside kayo.toml, both resolve to hillclimb.toml"
        );
    }
}

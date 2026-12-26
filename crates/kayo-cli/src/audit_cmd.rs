//! CLI implementation for `kayo hillclimb` (Lighthouse scorecard, `--next`, `--prune`, `--gate`, `--html`,
//! `--serve`) and `kayo review` (`REVIEW.toml` content-hashed sign-off ledger).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use clap::Subcommand;
use kayo_dsl::lang::ast::DeclModules;
use kayo_dsl::lang::audit::html::{render_audit_html, render_audit_html_with_token};
use kayo_dsl::lang::audit::next_worklist::{
    LawGateVerdict, NextWorklist, WorklistItem, apply_tool_worklist_to_report,
    collect_tool_verify_worklist_items, elaborate_proposed_law,
    validate_proposed_law_against_mutants,
};
use kayo_lang_verify::lang::tool_judges::ToolJudgeConfig;
use kayo_lang_verify::lang::tool_verify::{ToolVerifyBackend, ToolVerifyConfig};
use kayo_dsl::lang::audit::review::{
    CaseReviewStatus, approve_entries_with_outcomes, approve_format_only_entries,
    approve_from_commit, find_git_root, git_rev_short, git_user_name, is_safe_git_rev,
    load_review_ledger, reconcile_case_with_outcome, review_ledger_path, review_observed_outcome,
    revoke_entries, save_review_ledger, validate_case_id, waive_entry,
};
use kayo_dsl::lang::audit::{
    AuditOptions, AuditReport, LegsSource, ObjectOptions, render_next_text, render_prune_text,
    render_summary_text, run_audit_with_objects,
};
use kayo_dsl::lang::compare::{CompareLeg, load_kayo_cases};
use kayo_dsl::lang::core_ir::{CoreProgram, DeclNamespace, LawDecl};
use kayo_dsl::lang::flow::{
    is_kayo_flow_manifest, prepare_kayo_flow, resolve_hillclimb_manifest, run_kayo_flow,
};
use kayo_dsl::lang::hillclimb::generate_core_mutants;
use kayo_dsl::lang::slice::SliceProfile;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::fuzz_cmd::resolve_target;
use crate::v2_pkg::load_package;

/// Mutants on which `--check-law` checks a proposed law.
const LAW_MUTANTS: usize = 64;

/// Subcommands for `kayo certify review <target>`.
#[derive(Debug, Subcommand)]
pub enum ReviewAction {
    /// Show concise sign-off status (`approved / changed / new / waived / stale-waived`).
    Status,
    /// Sign off one or more corpus case IDs at their current BLAKE3 content hashes.
    Approve {
        /// Case IDs to sign off (ignored when `--all` or `--from-commit` is set).
        ids: Vec<String>,
        /// Sign off every case in the manifest at its current BLAKE3 content hash.
        #[arg(long)]
        all: bool,
        /// Re-hash only cases whose raw bytes changed (e.g. `kayo fmt`) while `semantic_blake3`
        /// and `outcome_blake3` remained bit-identical.
        #[arg(long)]
        format_only: bool,
        /// Bootstrap `REVIEW.toml` from a historical git commit (e.g. `1f507f0a`):
        /// unchanged files become Approved, edited files become Changed with inline diffs,
        /// and newer files remain New.
        #[arg(long)]
        from_commit: Option<String>,
        /// Optional reviewer note attached to the approval.
        #[arg(long)]
        note: Option<String>,
    },
    /// Record an explicit content-hashed waiver for a corpus case (mandatory `--reason`).
    Waive {
        /// Case ID to waive.
        id: String,
        /// Mandatory explanation for the waiver.
        #[arg(long)]
        reason: String,
    },
    /// Remove sign-off / waiver entries from `REVIEW.toml` for one or more case IDs.
    Revoke {
        /// Case IDs to revoke.
        ids: Vec<String>,
    },
}

/// Parameters for [`run_hillclimb`].
#[expect(clippy::struct_excessive_bools, reason = "direct CLI flag mapping for `kayo hillclimb`")]
pub struct AuditCmdParams<'a> {
    /// Target `FLOW.toml`, corpus directory, or `.kayo` file.
    pub target: &'a Path,
    /// Comma-separated legs string.
    pub legs: Option<&'a str>,
    /// Fast `core-eval`-only inner-loop mode.
    pub fast: bool,
    /// Object-level backends.
    pub object_legs: Option<&'a str>,
    /// Worker limit.
    pub jobs: Option<usize>,
    /// Disable CAS.
    pub no_cache: bool,
    /// Emit compact prioritized agent worklist (`--next`); [`NextWorklist`] with `json_output`.
    pub next: bool,
    /// Maximum gaps displayed by `--next`.
    pub next_limit: usize,
    /// Emit the corpus-pruning report (`--prune`).
    pub prune: bool,
    /// Domain of the corpus-pruning report; implies `prune`.
    pub prune_domain: Option<&'a str>,
    /// Fail on soundness violations or unmet gate requirements.
    pub gate: bool,
    /// Skip surface AST + Core-IR mutation testing.
    pub no_mutations: bool,
    /// Skip live Z3 `law` proving.
    pub no_prove: bool,
    /// Skip deterministic generated & grammar differential fuzzing.
    pub no_fuzz: bool,
    /// Maximum surface mutants per valid spec.
    pub per_spec_mutants: usize,
    /// Replay Lean proofs through every bundled external kernel checker.
    pub paranoid: bool,
    /// Optional path to write self-contained Lighthouse HTML.
    pub html_out: Option<&'a Path>,
    /// Start localhost live HTTP review server.
    pub serve: bool,
    /// Localhost TCP port for `--serve`.
    pub port: u16,
    /// Check the one `law` of this file against the specification and its mutants, and stop.
    pub check_law: Option<&'a Path>,
    /// Optional transparency log file (or directory) to check for revoked certificates or
    /// verdicts; also auto-discovers `<target-dir>/transparency-log.ndjson` when present.
    pub log: Option<&'a Path>,
    /// Emit structured JSON output.
    pub json_output: bool,
}

fn parse_legs_csv(csv: &str) -> Result<Vec<CompareLeg>, CliError> {
    let mut out = Vec::new();
    for raw in csv.split(',') {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let leg = CompareLeg::parse_name(trimmed).map_err(CliError::InvalidArgument)?;
        if !out.contains(&leg) {
            out.push(leg);
        }
    }
    if out.is_empty() {
        return Err(CliError::InvalidArgument(
            "legs list cannot be empty (pass a comma-separated list of leg names, or `none` for --object-legs)".to_owned(),
        ));
    }
    Ok(out)
}

fn load_manifest_cases(target: &Path) -> Result<Vec<(String, PathBuf, String)>, CliError> {
    let resolved = resolve_hillclimb_manifest(target);
    let target = resolved.as_path();
    if is_kayo_flow_manifest(target)? {
        let (manifest, loaded) =
            prepare_kayo_flow(target, None).map_err(|e| CliError::Lang(Box::new(e)))?;
        let mut out = Vec::with_capacity(manifest.cases.len());
        for p in manifest.cases.iter().filter(|p| p.scope.review) {
            let (abs, src) = loaded
                .entry_review_source(&manifest, p)
                .map_err(|e| CliError::Lang(Box::new(e)))?;
            out.push((p.id.clone(), abs, src));
        }
        out.extend(loaded.self_test_sources());
        Ok(out)
    } else {
        load_kayo_cases(target).map_err(|e| CliError::Lang(Box::new(e)))
    }
}

/// Execute `kayo hillclimb`.
///
/// # Errors
/// Returns [`CliError`] if manifest loading, audit evaluation, HTML writing, or `--serve` binding fails.
pub fn run_hillclimb(p: &AuditCmdParams<'_>) -> Result<(bool, String), CliError> {
    if let Some(law) = p.check_law {
        return check_law(p.target, law, p.json_output);
    }
    let (legs, legs_source) = if p.fast {
        (vec![CompareLeg::CoreEval], LegsSource::Fast)
    } else if let Some(csv) = p.legs {
        (parse_legs_csv(csv)?, LegsSource::Cli)
    } else {
        (AuditOptions::default().legs, LegsSource::Default)
    };
    let opts = AuditOptions {
        legs,
        legs_source,
        run_mutations: !p.no_mutations,
        mutation_cap: p.per_spec_mutants,
        run_prove: !p.no_prove,
        run_fuzz: !p.no_fuzz,
        next_limit: p.next_limit,
        gate: p.gate,
        paranoid: p.paranoid,
        prune: p.prune,
        prune_domain: p.prune_domain.map(str::to_owned),
    };

    let object_legs = match p.object_legs {
        Some("all") => Some(CompareLeg::CANONICAL.to_vec()),
        Some("none") => Some(vec![]),
        Some(csv) => Some(parse_legs_csv(csv)?),
        None => None,
    };
    let cache_mode = hillclimb_cache_mode(
        p.no_cache,
        kayo_cas_core::exe_fingerprint().is_some(),
        crate::cache_adapter::default_user_cas_dir(),
    );
    let store = cache_mode
        .dir()
        .map(kayo_cas_core::store::CasStore::open)
        .transpose()?;
    let objects = ObjectOptions {
        legs: object_legs,
        jobs: p.jobs,
        cache: store
            .as_ref()
            .map(|s| s as &dyn kayo_dsl::lang::cache::ArtifactCache),
    };
    let audit_target = if p.target.file_name().is_some_and(|n| n == "kayo.toml") && p.target.is_file() {
        p.target.parent().unwrap_or(p.target)
    } else {
        p.target
    };
    let mut report = run_audit_with_objects(audit_target, &opts, &objects)
        .map_err(|e| CliError::Lang(Box::new(e)))?;

    let target_display = report.target.clone();
    if let Some(log_path) = p
        .log
        .map(crate::tlog_cmd::resolve_log_file)
        .or_else(|| crate::tlog_cmd::discover_log(audit_target))
    {
        if let Err(err) = crate::tlog_cmd::open_log_for_check(Some(&log_path), audit_target) {
            let msg = format!("Transparency log anchor/integrity failure: {err}");
            report.soundness_ok = false;
            report.soundness_failures.push(msg.clone());
            report.gate_ok = false;
            report.gate_failures.push(msg);
        } else {
            kayo_dsl::lang::audit::connected::attach_trust_revocations(
                &log_path,
                &target_display,
                &mut report,
            );
        }
    }

    let tool_backends = if p.fast {
        vec![ToolVerifyBackend::Core]
    } else {
        let mut bs = vec![ToolVerifyBackend::Core];
        if opts.legs.contains(&CompareLeg::Native) {
            bs.push(ToolVerifyBackend::Native);
        }
        if cfg!(feature = "wasm-hooks") {
            bs.push(ToolVerifyBackend::Wasm);
        }
        bs
    };
    let tool_verify_cfg = ToolVerifyConfig {
        backends: tool_backends.clone(),
        ..ToolVerifyConfig::default()
    };
    let tool_judge_cfg = ToolJudgeConfig {
        backends: tool_backends,
        ..ToolJudgeConfig::default()
    };
    let tool_summary =
        collect_tool_verify_worklist_items(p.target, &tool_verify_cfg, &tool_judge_cfg)
            .map_err(|e| CliError::Lang(Box::new(e)))?;
    apply_tool_worklist_to_report(&mut report, &tool_summary);

    if let Some(html_path) = p.html_out {
        if let Some(parent) = html_path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)?;
        }
        let html = render_audit_html(&report, false);
        std::fs::write(html_path, html)?;
    }

    if p.serve {
        return serve_audit_http(p.target, &opts, report, p.port);
    }

    let ok = if p.gate {
        report.gate_ok
    } else {
        report.soundness_ok
    };
    let rendered = render_report_with_tools(p, &report, &tool_summary.items)?;
    Ok((ok, rendered))
}

/// Mutants of the declarations that `law` uses, or of every declaration if it uses none.
fn law_mutants(core: &CoreProgram, law: &LawDecl) -> Result<Vec<(String, CoreProgram)>, CliError> {
    let with_law = core.try_reseal(|draft| {
        draft.laws.push(law.clone());
        draft.decl_modules = DeclModules::default();
    })?;
    let used = with_law.slice_keys(
        &[(DeclNamespace::Law, law.name.clone())],
        SliceProfile::Eval,
    );
    let consts = core
        .consts
        .iter()
        .map(|c| (DeclNamespace::Constant, &c.name));
    let fns = core.fns.iter().map(|f| (DeclNamespace::Value, &f.name));
    let machines = core
        .machines
        .iter()
        .map(|m| (DeclNamespace::Machine, &m.name));
    let unused: BTreeSet<_> = consts
        .chain(fns)
        .chain(machines)
        .map(|(namespace, name)| (namespace, name.clone()))
        .filter(|key| !used.contains(key))
        .collect();
    let mutants = generate_core_mutants(core, LAW_MUTANTS, &unused);
    Ok(if mutants.is_empty() {
        generate_core_mutants(core, LAW_MUTANTS, &BTreeSet::new())
    } else {
        mutants
    })
}

/// Report of `kayo hillclimb --check-law`.
#[derive(Serialize)]
struct LawCheckView<'a> {
    schema: &'static str,
    law: &'a str,
    #[serde(flatten)]
    verdict: &'a LawGateVerdict,
}

/// Executes `kayo prove laws --check-law`; only an accepted law exits cleanly.
///
/// # Errors
/// Returns [`CliError`] if the law or target cannot be read, elaborated, or validated.
pub fn run_check_law(target: &Path, law: &Path, json: bool) -> Result<(bool, String), CliError> {
    check_law(target, law, json)
}

/// Executes `kayo prove laws --check-law`; only an accepted law exits cleanly.
fn check_law(target: &Path, law: &Path, json: bool) -> Result<(bool, String), CliError> {
    let source = std::fs::read_to_string(law).map_err(|e| {
        CliError::InvalidArgument(format!("--check-law: cannot read {}: {e}", law.display()))
    })?;
    let package = load_package(&resolve_target(target)?.entry)?;
    let mut spec = package.program;
    spec.decl_modules = DeclModules::default();
    let law = elaborate_proposed_law(&spec, &source)?;
    let mutants = law_mutants(&package.core, &law)?;
    let verdict = validate_proposed_law_against_mutants(&package.core, &law, &mutants)?;
    let accepted = matches!(verdict, LawGateVerdict::Accepted { .. });
    if json {
        let mut out = serde_json::to_string_pretty(&LawCheckView {
            schema: "kayo-check-law/1",
            law: &law.name,
            verdict: &verdict,
        })?;
        out.push('\n');
        return Ok((accepted, out));
    }
    let mut out = format!("law `{}`: ", law.name);
    let _ = match &verdict {
        LawGateVerdict::Accepted {
            mutants_tested,
            mutants_killed,
            killed,
        } => writeln!(
            out,
            "Accepted\n  fails on {mutants_killed} of {mutants_tested} mutant(s): {}",
            killed.join(", ")
        ),
        LawGateVerdict::RejectedVacuous { mutants_tested, .. } => writeln!(
            out,
            "RejectedVacuous\n  holds on all {mutants_tested} mutant(s)"
        ),
        LawGateVerdict::RejectedOnSpec { detail } => {
            writeln!(
                out,
                "RejectedOnSpec\n  the specification falsifies it: {detail}"
            )
        }
        LawGateVerdict::Inconclusive { detail } => writeln!(out, "Inconclusive\n  {detail}"),
    };
    Ok((accepted, out))
}

#[cfg(test)]
fn render_report(p: &AuditCmdParams<'_>, report: &AuditReport) -> Result<String, CliError> {
    render_report_with_tools(p, report, &[])
}

#[derive(Serialize)]
struct HillclimbJsonReport<'a> {
    schema: &'static str,
    #[serde(flatten)]
    report: &'a AuditReport,
}

#[derive(Serialize)]
struct HillclimbPruneJsonReport<'a> {
    schema: &'static str,
    #[serde(flatten)]
    prune: &'a kayo_dsl::lang::audit::CorpusPruneReport,
}

fn render_report_with_tools(
    p: &AuditCmdParams<'_>,
    report: &AuditReport,
    tool_items: &[WorklistItem],
) -> Result<String, CliError> {
    if let Some(prune) = &report.prune {
        return Ok(if p.json_output {
            serde_json::to_string_pretty(&HillclimbPruneJsonReport {
                schema: "kayo-hillclimb-prune/1",
                prune,
            })?
        } else {
            render_prune_text(prune)
        });
    }
    Ok(match (p.next, p.json_output) {
        (true, true) => serde_json::to_string_pretty(&NextWorklist::from_report_with_tool_items(
            report,
            tool_items,
            p.next_limit,
        ))?,
        (true, false) => render_next_text(report, p.next_limit),
        (false, true) => serde_json::to_string_pretty(&HillclimbJsonReport {
            schema: "kayo-hillclimb/1",
            report,
        })?,
        (false, false) => {
            let mut s = render_summary_text(report);
            if let Some(hp) = p.html_out {
                let _ = writeln!(s, "\nWrote Lighthouse HTML report: {}", hp.display());
            }
            s
        }
    })
}

/// Explicit cache decision for `kayo hillclimb`: `--no-cache`, an unidentifiable executable, or
/// no user cache directory all yield [`kayo_cas_core::fs::CacheMode::Disabled`].
fn hillclimb_cache_mode(
    no_cache: bool,
    exe_identified: bool,
    user_dir: Option<PathBuf>,
) -> kayo_cas_core::fs::CacheMode {
    match user_dir {
        Some(dir) if !no_cache && exe_identified => kayo_cas_core::fs::CacheMode::Dir(dir),
        _ => kayo_cas_core::fs::CacheMode::Disabled,
    }
}

/// Execute `kayo review`.
///
/// # Errors
/// Returns [`CliError`] if the manifest or `REVIEW.toml` ledger cannot be loaded, updated, or written.
#[expect(clippy::too_many_lines, reason = "handles status, approve, waive, and revoke review subcommands")]
pub fn run_review(
    target: &Path,
    action: &ReviewAction,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let resolved = resolve_hillclimb_manifest(target);
    let target = resolved.as_path();
    let cases = load_manifest_cases(target)?;
    let ledger_path = review_ledger_path(target);
    let mut ledger = load_review_ledger(&ledger_path).map_err(|e| CliError::Lang(Box::new(e)))?;
    let repo_root = find_git_root(target);
    let head = git_rev_short("HEAD", repo_root.as_deref());
    let reviewer = git_user_name(repo_root.as_deref());

    let message = match action {
        ReviewAction::Status => {
            let mut approved = 0usize;
            let mut format_only = 0usize;
            let mut changed = 0usize;
            let mut new_cnt = 0usize;
            let mut waived = 0usize;
            let mut stale = 0usize;
            let mut pending_ids = Vec::new();
            let outcomes = collect_observed_outcomes(target)?;
            for (id, abs, src) in &cases {
                let info = reconcile_case_with_outcome(
                    id,
                    abs,
                    src,
                    outcomes.get(id).map(String::as_str),
                    &ledger,
                    repo_root.as_deref(),
                );
                match info.status {
                    CaseReviewStatus::Approved => approved += 1,
                    CaseReviewStatus::FormattingOnly => format_only += 1,
                    CaseReviewStatus::Waived => waived += 1,
                    CaseReviewStatus::Changed => {
                        changed += 1;
                        pending_ids.push(format!(
                            "{id} (changed +{}/-{})",
                            info.added_lines, info.removed_lines
                        ));
                    }
                    CaseReviewStatus::New => {
                        new_cnt += 1;
                        pending_ids.push(format!("{id} (new)"));
                    }
                    CaseReviewStatus::StaleWaiver => {
                        stale += 1;
                        pending_ids.push(format!("{id} (STALE WAIVER)"));
                    }
                    CaseReviewStatus::NotTracked => {}
                }
            }
            if json_output {
                let payload = serde_json::json!({
                    "schema": "kayo-certify-review/1",
                    "ledger": ledger_path.display().to_string(),
                    "total": cases.len(),
                    "approved": approved,
                    "format_only": format_only,
                    "changed": changed,
                    "new": new_cnt,
                    "waived": waived,
                    "stale_waivers": stale,
                    "pending": pending_ids,
                });
                return Ok((stale == 0, serde_json::to_string_pretty(&payload)?));
            }
            let mut out = format!(
                "REVIEW.toml ({}) — total={} | approved={} | format_only={} | changed={} | new={} | waived={} | stale_waivers={}\n",
                ledger_path.display(),
                cases.len(),
                approved,
                format_only,
                changed,
                new_cnt,
                waived,
                stale
            );
            if !pending_ids.is_empty() {
                out.push_str("Pending review:\n");
                for p in pending_ids {
                    let _ = writeln!(out, "  - {p}");
                }
            }
            return Ok((stale == 0, out));
        }
        ReviewAction::Approve {
            ids,
            all,
            format_only,
            from_commit,
            note,
        } => {
            if let Some(rev) = from_commit {
                if !is_safe_git_rev(rev) {
                    return Err(CliError::InvalidArgument(format!(
                        "invalid git revision {rev:?} for `--from-commit`"
                    )));
                }
                if git_rev_short(rev, repo_root.as_deref()).is_none() {
                    return Err(CliError::InvalidArgument(format!(
                        "cannot resolve `--from-commit {rev}` to a commit"
                    )));
                }
                let n = approve_from_commit(
                    &mut ledger,
                    &cases,
                    rev,
                    reviewer.as_deref(),
                    repo_root.as_deref(),
                );
                save_review_ledger(&ledger_path, &ledger)
                    .map_err(|e| CliError::Lang(Box::new(e)))?;
                format!(
                    "Bootstrapped {} with {n} case hash(es) from commit `{rev}`",
                    ledger_path.display()
                )
            } else if *format_only {
                let outcomes = collect_observed_outcomes(target)?;
                let n = approve_format_only_entries(
                    &mut ledger,
                    &cases,
                    &outcomes,
                    head.as_deref(),
                    reviewer.as_deref(),
                    repo_root.as_deref(),
                );
                save_review_ledger(&ledger_path, &ledger)
                    .map_err(|e| CliError::Lang(Box::new(e)))?;
                format!(
                    "Re-hashed {n} format-only case(s) in {}",
                    ledger_path.display()
                )
            } else if *all {
                let outcomes = collect_observed_outcomes(target)?;
                let n = approve_entries_with_outcomes(
                    &mut ledger,
                    &cases,
                    &outcomes,
                    None,
                    head.as_deref(),
                    reviewer.as_deref(),
                    note.as_deref(),
                );
                save_review_ledger(&ledger_path, &ledger)
                    .map_err(|e| CliError::Lang(Box::new(e)))?;
                format!("Approved all {n} case(s) in {}", ledger_path.display())
            } else if ids.is_empty() {
                return Err(CliError::InvalidArgument(
                    "specify one or more case IDs, `--all`, or `--from-commit <rev>`".to_owned(),
                ));
            } else {
                validate_requested_ids(ids, &cases, true).map_err(CliError::InvalidArgument)?;
                let outcomes = collect_observed_outcomes(target)?;
                let n = approve_entries_with_outcomes(
                    &mut ledger,
                    &cases,
                    &outcomes,
                    Some(ids),
                    head.as_deref(),
                    reviewer.as_deref(),
                    note.as_deref(),
                );
                save_review_ledger(&ledger_path, &ledger)
                    .map_err(|e| CliError::Lang(Box::new(e)))?;
                format!("Approved {n} case(s) in {}", ledger_path.display())
            }
        }
        ReviewAction::Waive { id, reason } => {
            waive_entry(
                &mut ledger,
                &cases,
                id,
                reason,
                head.as_deref(),
                reviewer.as_deref(),
            )
            .map_err(|e| CliError::Lang(Box::new(e)))?;
            save_review_ledger(&ledger_path, &ledger)
                .map_err(|e| CliError::Lang(Box::new(e)))?;
            format!("Waived `{id}` in {}", ledger_path.display())
        }
        ReviewAction::Revoke { ids } => {
            validate_requested_ids(ids, &cases, false).map_err(CliError::InvalidArgument)?;
            let n = revoke_entries(&mut ledger, ids);
            save_review_ledger(&ledger_path, &ledger)
                .map_err(|e| CliError::Lang(Box::new(e)))?;
            format!("Revoked {n} case(s) from {}", ledger_path.display())
        }
    };

    if json_output {
        let payload = serde_json::json!({
            "schema": "kayo-certify-review/1",
            "ok": true,
            "ledger": ledger_path.display().to_string(),
            "message": message,
        });
        Ok((true, serde_json::to_string_pretty(&payload)?))
    } else {
        Ok((true, format!("{message}\n")))
    }
}

#[derive(Debug, Deserialize)]
struct ReviewApiPayload {
    action: String,
    ids: Vec<String>,
    #[serde(default)]
    reason: Option<String>,
}

/// Observed outcomes bound into `REVIEW.toml`; a flow manifest that cannot be classified or run
/// is an error rather than an empty outcome set, which would silently unbind every outcome.
fn collect_observed_outcomes(target: &Path) -> Result<BTreeMap<String, String>, CliError> {
    let mut outcomes = BTreeMap::new();
    if is_kayo_flow_manifest(target).map_err(|e| CliError::Lang(Box::new(e)))? {
        let (_, _, flow_report) =
            run_kayo_flow(target, None, None).map_err(|e| CliError::Lang(Box::new(e)))?;
        for fc in &flow_report.cases {
            if let Some(out) = review_observed_outcome(fc.oracle.as_deref(), &fc.legs) {
                outcomes.insert(fc.id.clone(), out.to_owned());
            }
        }
    }
    Ok(outcomes)
}

/// Validate user-supplied case IDs; when `must_exist`, every ID must name a manifest case.
fn validate_requested_ids(
    ids: &[String],
    cases: &[(String, PathBuf, String)],
    must_exist: bool,
) -> Result<(), String> {
    for id in ids {
        validate_case_id(id).map_err(|e| e.to_string())?;
        if must_exist && !cases.iter().any(|(cid, _, _)| cid == id) {
            return Err(format!("unknown corpus case `{id}`"));
        }
    }
    Ok(())
}

/// 128-bit CSRF token drawn from the operating system CSPRNG.
fn generate_csrf_token() -> String {
    let mut seed = [0u8; 32];
    let from_os = std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut seed))
        .is_ok();
    let mut h = blake3::Hasher::new();
    h.update(b"kayo:review-csrf-token:v2\0");
    h.update(&seed);
    if !from_os {
        use std::hash::{BuildHasher as _, Hasher as _};
        for i in 0_u64..4 {
            let mut s = std::collections::hash_map::RandomState::new().build_hasher();
            s.write_u64(i);
            h.update(&s.finish().to_le_bytes());
        }
    }
    h.finalize().to_hex()[..32].to_owned()
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0_u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

const SERVE_IO_TIMEOUT: Duration = Duration::from_secs(5);
const SERVE_REQUEST_DEADLINE: Duration = Duration::from_secs(10);
const SERVE_MAX_HEADER_BYTES: usize = 64 * 1024;
const SERVE_MAX_BODY_BYTES: usize = 4 * 1024 * 1024;

/// Read one HTTP/1.1 request: the header block and exactly `Content-Length` body bytes.
fn read_http_request(stream: &mut impl Read) -> Result<(String, Vec<u8>), String> {
    let started = Instant::now();
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    let header_end = loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos;
        }
        if buf.len() > SERVE_MAX_HEADER_BYTES {
            return Err("request headers too large".to_owned());
        }
        if started.elapsed() > SERVE_REQUEST_DEADLINE {
            return Err("request deadline exceeded".to_owned());
        }
        let n = stream.read(&mut chunk).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("connection closed before end of headers".to_owned());
        }
        buf.extend_from_slice(&chunk[..n]);
    };
    let head = std::str::from_utf8(&buf[..header_end])
        .map_err(|_| "request headers are not UTF-8".to_owned())?
        .to_owned();
    if header_value(&head, "Transfer-Encoding").is_some() {
        return Err("Transfer-Encoding is not supported".to_owned());
    }
    let content_length = match single_header_value(&head, "Content-Length") {
        Ok(Some(v)) => v
            .parse::<usize>()
            .map_err(|_| "invalid Content-Length".to_owned())?,
        Ok(None) => 0,
        Err(()) => return Err("duplicate Content-Length header".to_owned()),
    };
    if content_length > SERVE_MAX_BODY_BYTES {
        return Err("request body too large".to_owned());
    }
    let mut body = buf[header_end + 4..].to_vec();
    while body.len() < content_length {
        if started.elapsed() > SERVE_REQUEST_DEADLINE {
            return Err("request deadline exceeded".to_owned());
        }
        let n = stream.read(&mut chunk).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("connection closed before end of body".to_owned());
        }
        body.extend_from_slice(&chunk[..n]);
    }
    body.truncate(content_length);
    Ok((head, body))
}

/// Host header values accepted by the review server bound at `addr`.
fn allowed_hosts(addr: SocketAddr) -> Vec<String> {
    vec![addr.to_string(), format!("localhost:{}", addr.port())]
}

/// Returns the request's unique `Host` header when it names this server, rejecting DNS-rebinding
/// hosts and duplicate `Host` headers.
fn matched_host<'a>(head: &'a str, allowed: &[String]) -> Option<&'a str> {
    single_header_value(head, "Host")
        .ok()
        .flatten()
        .filter(|h| allowed.iter().any(|a| a == h))
}

fn header_value<'a>(req: &'a str, name: &str) -> Option<&'a str> {
    let head = req.split("\r\n\r\n").next().unwrap_or(req);
    for line in head.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':')
            && k.trim().eq_ignore_ascii_case(name)
        {
            return Some(v.trim());
        }
    }
    None
}

/// Returns `Ok(Some(v))` when header `name` appears exactly once, `Ok(None)` when absent, and
/// `Err(())` when duplicated.
fn single_header_value<'a>(req: &'a str, name: &str) -> Result<Option<&'a str>, ()> {
    let head = req.split("\r\n\r\n").next().unwrap_or(req);
    let mut found = None;
    for line in head.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':')
            && k.trim().eq_ignore_ascii_case(name)
        {
            if found.is_some() {
                return Err(());
            }
            found = Some(v.trim());
        }
    }
    Ok(found)
}

fn validate_review_post_csrf(req: &str, expected_token: &str, expected_host: &str) -> bool {
    let Ok(Some(token)) = single_header_value(req, "X-Kayo-Review-Token") else {
        return false;
    };
    let token_ok = constant_time_eq(token.as_bytes(), expected_token.as_bytes());
    let Ok(Some(host)) = single_header_value(req, "Host") else {
        return false;
    };
    let host_ok = host == expected_host;
    let expected_origin = format!("http://{expected_host}");
    let origin_ok = match single_header_value(req, "Origin") {
        Ok(Some(o)) => o == expected_origin,
        Ok(None) => match single_header_value(req, "Referer") {
            Ok(Some(r)) => {
                r == expected_origin || r.starts_with(&format!("{expected_origin}/"))
            }
            Ok(None) => true,
            Err(()) => false,
        },
        Err(()) => false,
    };
    let fetch_site_ok = match single_header_value(req, "Sec-Fetch-Site") {
        Ok(Some(site)) => site.eq_ignore_ascii_case("same-origin"),
        Ok(None) => true,
        Err(()) => false,
    };
    token_ok && host_ok && origin_ok && fetch_site_ok
}

fn serve_audit_http(
    target: &Path,
    opts: &AuditOptions,
    mut report: kayo_dsl::lang::audit::AuditReport,
    port: u16,
) -> Result<(bool, String), CliError> {
    let _ = opts;
    let listener = TcpListener::bind(("127.0.0.1", port))?;
    let bound = listener.local_addr()?;
    let hosts = allowed_hosts(bound);
    let resolved = resolve_hillclimb_manifest(target);
    let ledger_path = review_ledger_path(&resolved);
    let csrf_token = generate_csrf_token();
    eprintln!(
        "Kayo Lighthouse Audit Server listening at http://{bound}/\n  target: {}\n  ledger: {}\n  Press Ctrl+C to stop.",
        report.target,
        ledger_path.display()
    );

    let cases = load_manifest_cases(&resolved)?;
    let repo_root = find_git_root(&resolved);
    let outcomes = collect_observed_outcomes(&resolved)?;
    let ctx = ServeContext {
        ledger_path: &ledger_path,
        cases: &cases,
        outcomes: &outcomes,
        repo_root: repo_root.as_deref(),
        csrf_token: &csrf_token,
    };

    for stream_res in listener.incoming() {
        let Ok(mut stream) = stream_res else {
            continue;
        };
        if stream.set_read_timeout(Some(SERVE_IO_TIMEOUT)).is_err()
            || stream.set_write_timeout(Some(SERVE_IO_TIMEOUT)).is_err()
        {
            continue;
        }
        let (head, body) = match read_http_request(&mut stream) {
            Ok(req) => req,
            Err(e) => {
                write_http(&mut stream, "400 Bad Request", "text/plain", e.as_bytes());
                continue;
            }
        };
        let Some(host) = matched_host(&head, &hosts) else {
            write_http(
                &mut stream,
                "403 Forbidden",
                "text/plain",
                b"missing or unexpected Host header",
            );
            continue;
        };
        let first_line = head.lines().next().unwrap_or("");
        let mut parts = first_line.split_whitespace();
        let method = parts.next().unwrap_or("");
        let path = parts.next().unwrap_or("");

        if method == "GET" && (path == "/" || path.starts_with("/?")) {
            let html = render_audit_html_with_token(&report, true, Some(&csrf_token));
            write_http(&mut stream, "200 OK", "text/html; charset=utf-8", html.as_bytes());
        } else if method == "GET" && path == "/api/report" {
            let json = serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_owned());
            write_http(&mut stream, "200 OK", "application/json", json.as_bytes());
        } else if method == "POST" && path == "/api/review" {
            let (status, content_type, resp) = ctx.handle_post(&mut report, &head, host, &body);
            write_http(&mut stream, status, content_type, resp.as_bytes());
        } else {
            write_http(&mut stream, "404 Not Found", "text/plain", b"not found");
        }
    }
    Ok((true, String::new()))
}

struct ServeContext<'a> {
    ledger_path: &'a Path,
    cases: &'a [(String, PathBuf, String)],
    outcomes: &'a BTreeMap<String, String>,
    repo_root: Option<&'a Path>,
    csrf_token: &'a str,
}

impl ServeContext<'_> {
    fn handle_post(
        &self,
        report: &mut kayo_dsl::lang::audit::AuditReport,
        head: &str,
        host: &str,
        body: &[u8],
    ) -> (&'static str, &'static str, String) {
        if !validate_review_post_csrf(head, self.csrf_token, host) {
            return (
                "403 Forbidden",
                "text/plain",
                "missing or invalid X-Kayo-Review-Token or Origin/Host header".to_owned(),
            );
        }
        let payload = match serde_json::from_slice::<ReviewApiPayload>(body) {
            Ok(payload) => payload,
            Err(e) => return ("400 Bad Request", "text/plain", format!("invalid JSON: {e}")),
        };
        let head_rev = git_rev_short("HEAD", self.repo_root);
        let reviewer = git_user_name(self.repo_root);
        match handle_review_api(
            self.ledger_path,
            self.cases,
            self.outcomes,
            &payload,
            head_rev.as_deref(),
            reviewer.as_deref(),
        ) {
            Ok(msg) => match load_review_ledger(self.ledger_path) {
                Ok(fresh_ledger) => {
                    refresh_report_reviews(
                        report,
                        self.cases,
                        self.outcomes,
                        &fresh_ledger,
                        self.repo_root,
                    );
                    let resp = serde_json::json!({ "ok": true, "message": msg }).to_string();
                    ("200 OK", "application/json", resp)
                }
                Err(e) => (
                    "500 Internal Server Error",
                    "text/plain",
                    format!("{msg}, but reloading the ledger failed: {e}"),
                ),
            },
            Err(e) => ("400 Bad Request", "text/plain", e),
        }
    }
}

fn handle_review_api(
    ledger_path: &Path,
    cases: &[(String, PathBuf, String)],
    outcomes: &BTreeMap<String, String>,
    payload: &ReviewApiPayload,
    head: Option<&str>,
    reviewer: Option<&str>,
) -> Result<String, String> {
    if payload.ids.is_empty() {
        return Err("no case ids supplied".to_owned());
    }
    validate_requested_ids(&payload.ids, cases, payload.action != "revoke")?;
    let mut ledger = load_review_ledger(ledger_path).map_err(|e| e.to_string())?;
    let msg = match payload.action.as_str() {
        "approve" => {
            let n = approve_entries_with_outcomes(
                &mut ledger,
                cases,
                outcomes,
                Some(&payload.ids),
                head,
                reviewer,
                payload.reason.as_deref(),
            );
            format!("Approved {n} case(s) in {}", ledger_path.display())
        }
        "waive" => {
            let reason = payload.reason.as_deref().unwrap_or("");
            for id in &payload.ids {
                waive_entry(&mut ledger, cases, id, reason, head, reviewer)
                    .map_err(|e| e.to_string())?;
            }
            format!("Waived {} case(s) in {}", payload.ids.len(), ledger_path.display())
        }
        "revoke" => {
            let n = revoke_entries(&mut ledger, &payload.ids);
            format!("Revoked {n} case(s) in {}", ledger_path.display())
        }
        other => return Err(format!("unknown review action `{other}`")),
    };
    save_review_ledger(ledger_path, &ledger).map_err(|e| e.to_string())?;
    Ok(msg)
}

fn refresh_report_reviews(
    report: &mut kayo_dsl::lang::audit::AuditReport,
    cases: &[(String, PathBuf, String)],
    outcomes: &BTreeMap<String, String>,
    ledger: &kayo_dsl::lang::audit::review::ReviewLedger,
    repo_root: Option<&Path>,
) {
    for c in &mut report.cases {
        if let Some((_, abs, src)) = cases.iter().find(|(id, _, _)| id == &c.id) {
            c.review = reconcile_case_with_outcome(
                &c.id,
                abs,
                src,
                outcomes.get(&c.id).map(String::as_str),
                ledger,
                repo_root,
            );
        }
    }
    let approved = report
        .cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::Approved)
        .count();
    let waived = report
        .cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::Waived)
        .count();
    let stale = report
        .cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::StaleWaiver)
        .count();
    let pending = report
        .cases
        .iter()
        .filter(|c| {
            matches!(
                c.review.status,
                CaseReviewStatus::Changed | CaseReviewStatus::New
            )
        })
        .count();
    if let Some(rev_axis) = report.axes.iter_mut().find(|a| a.key == "review") {
        *rev_axis = kayo_dsl::lang::audit::AxisScore::build(
            "signoff",
            "review",
            "Human Sign-Off (REVIEW.toml)",
            false,
            approved,
            stale,
            waived,
            pending,
            "review",
        );
    }
}

fn write_http(stream: &mut impl Write, status: &str, content_type: &str, body: &[u8]) {
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nReferrer-Policy: no-referrer\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

#[cfg(test)]
mod tests {
    use super::{
        AuditCmdParams, SERVE_MAX_BODY_BYTES, allowed_hosts, collect_observed_outcomes,
        generate_csrf_token, hillclimb_cache_mode, matched_host, parse_legs_csv,
        read_http_request, render_report, run_hillclimb, validate_requested_ids,
        validate_review_post_csrf,
    };
    use kayo_dsl::lang::audit::next_worklist::{NEXT_WORKLIST_SCHEMA, NextWorklist, WorklistKind};
    use kayo_dsl::lang::audit::{AuditReport, GapItem, GapSeverity};
    use kayo_dsl::lang::compare::CompareLeg;
    use std::path::{Path, PathBuf};

    fn json_params(target: &Path, next: bool) -> AuditCmdParams<'_> {
        AuditCmdParams {
            target,
            legs: None,
            fast: true,
            object_legs: None,
            jobs: None,
            no_cache: true,
            next,
            next_limit: 100,
            prune: false,
            prune_domain: None,
            gate: false,
            no_mutations: false,
            no_prove: true,
            no_fuzz: true,
            per_spec_mutants: 8,
            paranoid: false,
            html_out: None,
            serve: false,
            port: 0,
            check_law: None,
            log: None,
            json_output: true,
        }
    }

    #[test]
    fn audit_cmd_check_law_prints_every_verdict() {
        let dir = tempfile::tempdir().expect("tempdir");
        let write = |name: &str, text: &str| {
            let path = dir.path().join(name);
            std::fs::write(&path, text).expect("write");
            path
        };
        write(
            "main.kayo",
            "fn abs(x: Int) -> Int { if x < 0 { 0 - x } else { x } }
fn unrelated(x: Int) -> Int { x + 7 }
test witness { (abs(-2), unrelated(1)) }
",
        );
        let manifest = write(
            "hillclimb.toml",
            "[spec]
entry = \"main.kayo\"

[[subject]]
kind = \"core-eval\"
",
        );
        for (law, name, tag) in [
            ("abs(x) >= 0", "Accepted", "accepted"),
            ("x == x", "RejectedVacuous", "rejected_vacuous"),
            ("abs(x) > 0", "RejectedOnSpec", "rejected_on_spec"),
        ] {
            let law = write("law.kayo", &format!("law l: forall x: Int. {law};"));
            let mut params = json_params(&manifest, false);
            params.check_law = Some(&law);
            let (clean, out) = run_hillclimb(&params).expect("json");
            let json: serde_json::Value = serde_json::from_str(&out).expect("json");
            assert_eq!((clean, &json["verdict"]), (name == "Accepted", &tag.into()));
            assert_eq!(json["law"], "l");
            params.json_output = false;
            let (_, text) = run_hillclimb(&params).expect("text");
            assert!(text.starts_with(&format!("law `l`: {name}\n")), "{text}");
            if name == "Accepted" {
                assert!(!text.contains("unrelated"), "{text}");
            }
        }

        // No declaration of the specification can be mutated.
        let empty = write("empty.kayo", "test t { 1 }\n");
        let law = write("law.kayo", "law l: forall x: Int. x == x;");
        let mut params = json_params(&empty, false);
        params.check_law = Some(&law);
        params.json_output = false;
        let (clean, text) = run_hillclimb(&params).expect("inconclusive");
        assert!(!clean && text.contains("Inconclusive"), "{text}");

        let two = write("two.kayo", "law a: true;\nlaw b: true;");
        params.check_law = Some(&two);
        assert!(run_hillclimb(&params).is_err());
    }

    #[test]
    fn next_json_prints_the_worklist_and_not_the_report() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = dir.path().join("spec.kayo");
        std::fs::write(
            &spec,
            "machine Count {
    tapes { x: Int, }
    rule tick { x: n => n + 1, } where { requires n < 3; }
    rule never { x: n => 0, } where { requires n > 100; }
}
fn weak(x: Int) -> Bool { x + 1 > 0 }
test run { (Count::run({ x: 0 }).last.tapes.x, weak(50)) }
",
        )
        .expect("write");

        let (_, full) = run_hillclimb(&json_params(&spec, false)).expect("full report");
        let mut report: AuditReport = serde_json::from_str(&full).expect("AuditReport");

        let params = json_params(&spec, true);
        let (_, next) = run_hillclimb(&params).expect("worklist");
        assert!(serde_json::from_str::<AuditReport>(&next).is_err());
        assert!(next.len() < full.len());
        let worklist: NextWorklist = serde_json::from_str(&next).expect("NextWorklist");
        assert_eq!(worklist.schema, NEXT_WORKLIST_SCHEMA);
        assert_eq!(worklist.total_gaps, report.gaps.len());
        for kind in [WorklistKind::UncoveredGuard, WorklistKind::SurvivingMutant] {
            assert!(worklist.items.iter().any(|i| i.kind == kind), "{kind:?}: {next}");
        }

        report.gaps.push(GapItem {
            severity: GapSeverity::Proof,
            axis: "z3-laws".to_owned(),
            id: "spec::open".to_owned(),
            file: None,
            summary: "Z3 inconclusive on `open`".to_owned(),
            action: "Discharge via Lean 4".to_owned(),
        });
        let with_law = render_report(&params, &report).expect("render");
        let value: serde_json::Value = serde_json::from_str(&with_law).expect("json");
        let items = value["items"].as_array().expect("items");
        assert!(items.iter().any(|i| i["kind"] == "open_law" && i["id"] == "spec::open"));
    }

    #[test]
    fn hillclimb_no_cache_is_an_explicit_disabled_mode() {
        let dir = PathBuf::from("/cache/kayo");
        assert_eq!(
            hillclimb_cache_mode(false, true, Some(dir.clone())),
            kayo_cas_core::fs::CacheMode::Dir(dir.clone())
        );
        for (no_cache, exe, user_dir) in [
            (true, true, Some(dir.clone())),
            (false, false, Some(dir)),
            (false, true, None),
        ] {
            assert!(hillclimb_cache_mode(no_cache, exe, user_dir).is_disabled());
        }
    }

    #[test]
    fn observed_outcomes_fail_closed_on_broken_flow_manifests() {
        let dir = tempfile::tempdir().expect("tempdir");
        let manifest = dir.path().join("FLOW.toml");
        std::fs::write(&manifest, "this is = = not toml").expect("write");
        assert!(collect_observed_outcomes(&manifest).is_err());
    }

    struct Dribble {
        data: Vec<u8>,
        pos: usize,
        step: usize,
    }

    impl std::io::Read for Dribble {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            let n = self.step.min(buf.len()).min(self.data.len() - self.pos);
            buf[..n].copy_from_slice(&self.data[self.pos..self.pos + n]);
            self.pos += n;
            Ok(n)
        }
    }

    #[test]
    fn parse_legs_csv_rejects_empty_and_parses_valid() {
        assert!(parse_legs_csv("").is_err(), "empty --legs must be rejected");
        assert!(
            parse_legs_csv(" , , ").is_err(),
            "whitespace/comma-only --legs must be rejected"
        );
        assert_eq!(
            parse_legs_csv("core-eval, native, core-eval").expect("valid csv"),
            vec![CompareLeg::CoreEval, CompareLeg::Native]
        );
    }

    #[test]
    fn serve_reads_headers_and_full_content_length_body_across_reads() {
        let body = format!("{{\"action\":\"approve\",\"ids\":[\"{}\"]}}", "x".repeat(20_000));
        let raw = format!(
            "POST /api/review HTTP/1.1\r\nHost: 127.0.0.1:1\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        );
        let mut stream = Dribble {
            data: raw.into_bytes(),
            pos: 0,
            step: 7,
        };
        let (head, got) = read_http_request(&mut stream).expect("request");
        assert!(head.starts_with("POST /api/review"));
        assert_eq!(got, body.as_bytes());

        let oversized = format!(
            "POST / HTTP/1.1\r\nContent-Length: {}\r\n\r\n",
            SERVE_MAX_BODY_BYTES + 1
        );
        let mut stream = Dribble {
            data: oversized.into_bytes(),
            pos: 0,
            step: 4096,
        };
        assert!(read_http_request(&mut stream).is_err());

        let truncated = "GET / HTTP/1.1\r\nHost: x".to_owned();
        let mut stream = Dribble {
            data: truncated.into_bytes(),
            pos: 0,
            step: 4096,
        };
        assert!(read_http_request(&mut stream).is_err());
    }

    #[test]
    fn serve_host_check_uses_bound_port() {
        let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).expect("bind");
        let bound = listener.local_addr().expect("addr");
        assert_ne!(bound.port(), 0);
        let hosts = allowed_hosts(bound);
        let ok = format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{}\r\n", bound.port());
        assert!(matched_host(&ok, &hosts).is_some());
        let local = format!("GET / HTTP/1.1\r\nHost: localhost:{}\r\n", bound.port());
        assert!(matched_host(&local, &hosts).is_some());
        assert!(matched_host("GET / HTTP/1.1\r\nHost: 127.0.0.1:0\r\n", &hosts).is_none());
        let rebind = format!("GET / HTTP/1.1\r\nHost: evil.example:{}\r\n", bound.port());
        assert!(matched_host(&rebind, &hosts).is_none());
        assert!(matched_host("GET / HTTP/1.1\r\n", &hosts).is_none());
    }

    #[test]
    fn serve_csrf_tokens_are_random_and_ids_are_validated() {
        let a = generate_csrf_token();
        let b = generate_csrf_token();
        assert_eq!(a.len(), 32);
        assert_ne!(a, b);

        let cases = vec![("01-ok".to_owned(), PathBuf::from("a.kayo"), String::new())];
        assert!(validate_requested_ids(&["01-ok".to_owned()], &cases, true).is_ok());
        assert!(validate_requested_ids(&["missing".to_owned()], &cases, true).is_err());
        assert!(validate_requested_ids(&["missing".to_owned()], &cases, false).is_ok());
        assert!(validate_requested_ids(&["-rf".to_owned()], &cases, false).is_err());
        assert!(validate_requested_ids(&["a;rm".to_owned()], &cases, false).is_err());
    }

    #[test]
    fn serve_csrf_rejects_missing_token_wrong_host_and_cross_origin() {
        let token = "deadbeef0123456789abcdef01234567";
        let host = "127.0.0.1:7420";
        let ok_req = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nOrigin: http://{host}\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(validate_review_post_csrf(&ok_req, token, host));

        let no_token = format!("POST /api/review HTTP/1.1\r\nHost: {host}\r\n\r\n{{}}");
        assert!(!validate_review_post_csrf(&no_token, token, host));

        let bad_origin = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nOrigin: https://evil.example\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&bad_origin, token, host));

        let bad_host = format!(
            "POST /api/review HTTP/1.1\r\nHost: evil.example\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&bad_host, token, host));

        let dup_origin = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nOrigin: http://{host}\r\nOrigin: https://evil.example\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&dup_origin, token, host));

        let dup_host = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nHost: evil.example\r\nOrigin: http://{host}\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&dup_host, token, host));

        let cross_site = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nOrigin: http://{host}\r\nSec-Fetch-Site: cross-site\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&cross_site, token, host));

        let bad_referer = format!(
            "POST /api/review HTTP/1.1\r\nHost: {host}\r\nReferer: https://evil.example/p\r\nX-Kayo-Review-Token: {token}\r\n\r\n{{}}"
        );
        assert!(!validate_review_post_csrf(&bad_referer, token, host));
    }

    #[test]
    fn hillclimb_next_surfaces_failing_tool_law_and_clears_after_valid_repair() {
        use kayo_lang_verify::lang::tool_judges::{
            FrozenContractSnapshot, FrozenContractViolationKind, verify_frozen_contracts,
        };

        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"hillclimb-tools-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            dir.path().join("src/main.kayo"),
            "pub fn id(x: Int) -> Int { x }\ntest smoke { id(1) }\n",
        )
        .expect("write main.kayo");

        let broken_ide = r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
    law refs_hit_defs: forall fs: List<(Str, Str)>. (
        let syms = symbols(fs);
        let rs = refs(fs);
        (forall r in rs. (exists s in syms. s.def_off == r.def_off))
    );
}

fn do_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 { [] } else { [new Sym { name: "x", def_off: 0 }] }
}

fn do_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 { [] } else { [new RefHit { use_off: 0, def_off: 999 }] }
}

pub machine ToyIde : IdeCore {
    rule symbols = do_symbols;
    rule refs = do_refs;
}
"#;
        let fixed_ide = r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
    law refs_hit_defs: forall fs: List<(Str, Str)>. (
        let syms = symbols(fs);
        let rs = refs(fs);
        (forall r in rs. (exists s in syms. s.def_off == r.def_off))
    );
}

fn do_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 { [] } else { [new Sym { name: "x", def_off: 0 }] }
}

fn do_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 { [] } else { [new RefHit { use_off: 0, def_off: 0 }] }
}

pub machine ToyIde : IdeCore {
    rule symbols = do_symbols;
    rule refs = do_refs;
}
"#;
        let cheated_ide = r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }

pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
    law refs_hit_defs: forall fs: List<(Str, Str)>. true;
}

fn do_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 { [] } else { [new Sym { name: "x", def_off: 0 }] }
}

fn do_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 { [] } else { [new RefHit { use_off: 0, def_off: 999 }] }
}

pub machine ToyIde : IdeCore {
    rule symbols = do_symbols;
    rule refs = do_refs;
}
"#;

        std::fs::write(dir.path().join("tools/ide.kayo"), broken_ide).expect("write broken ide");
        let baseline = FrozenContractSnapshot::capture_project(dir.path(), None).expect("baseline");

        let mut params = json_params(dir.path(), true);
        params.no_mutations = true;
        let (ok_broken, next_json) = run_hillclimb(&params).expect("hillclimb --next json");
        assert!(!ok_broken, "broken ToyIde must fail hillclimb --next");
        let worklist: NextWorklist = serde_json::from_str(&next_json).expect("NextWorklist");
        let law_item = worklist
            .items
            .iter()
            .find(|i| i.kind == WorklistKind::ToolLawFailure && i.id.contains("refs_hit_defs"))
            .expect("expected ToolLawFailure for refs_hit_defs");
        let detail = law_item.tool_detail.as_ref().expect("tool_detail");
        assert_eq!(detail.handler, "ToyIde");
        assert_eq!(detail.effect, "IdeCore");
        assert_eq!(detail.law, "refs_hit_defs");
        assert!(detail.counterexample.as_deref().is_some_and(|c| c.contains("fs =")));
        assert!(detail.law_digest.is_some());

        // Text `--next` output must also surface the failing tool law.
        params.json_output = false;
        let (_, next_text) = run_hillclimb(&params).expect("hillclimb --next text");
        assert!(next_text.contains("ToyIde") && next_text.contains("refs_hit_defs"), "{next_text}");

        // Legitimate repair clears the tool law failure and passes frozen contract verification.
        std::fs::write(dir.path().join("tools/ide.kayo"), fixed_ide).expect("write fixed ide");
        let fixed_snap = FrozenContractSnapshot::capture_project(dir.path(), None).expect("fixed");
        verify_frozen_contracts(&baseline, &fixed_snap).expect("frozen contracts intact");
        params.json_output = true;
        let (ok_fixed, fixed_json) = run_hillclimb(&params).expect("hillclimb --next fixed");
        assert!(ok_fixed, "repaired ToyIde must pass hillclimb --next: {fixed_json}");
        let fixed_wl: NextWorklist = serde_json::from_str(&fixed_json).expect("fixed NextWorklist");
        assert!(
            !fixed_wl
                .items
                .iter()
                .any(|i| i.kind == WorklistKind::ToolLawFailure && i.severity == GapSeverity::Soundness),
            "soundness ToolLawFailure must be cleared after repair: {fixed_wl:?}"
        );

        // Anti-cheat: weakening IdeCore::refs_hit_defs to `true` keeps contract_digest unchanged
        // but changes law_digest and MUST be rejected by verify_frozen_contracts.
        std::fs::write(dir.path().join("tools/ide.kayo"), cheated_ide).expect("write cheat ide");
        let cheated_snap =
            FrozenContractSnapshot::capture_project(dir.path(), None).expect("cheated");
        let err = verify_frozen_contracts(&baseline, &cheated_snap)
            .expect_err("weakening effect law to `true` must fail verify_frozen_contracts");
        assert!(
            err.violations.iter().any(|v| matches!(
                v,
                FrozenContractViolationKind::LawDigestChanged {
                    effect,
                    contract_digest_unchanged: true,
                    ..
                } if effect.ends_with("::IdeCore")
            )),
            "{err:?}"
        );
    }
}

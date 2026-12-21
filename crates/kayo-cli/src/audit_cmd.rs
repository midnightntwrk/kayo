//! CLI implementation for `kayo hillclimb` (Lighthouse scorecard, `--next`, `--gate`, `--html`,
//! `--serve`) and `kayo review` (`REVIEW.toml` content-hashed sign-off ledger).

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};

use clap::Subcommand;
use kayo_dsl::lang::audit::html::{render_audit_html, render_audit_html_with_token};
use kayo_dsl::lang::audit::review::{
    CaseReviewStatus, approve_entries_with_outcomes, approve_format_only_entries,
    approve_from_commit, find_git_root, git_rev_short, git_user_name, load_review_ledger,
    reconcile_case, reconcile_case_with_outcome, review_ledger_path, revoke_entries,
    save_review_ledger, waive_entry,
};
use kayo_dsl::lang::audit::{
    AuditOptions, LegsSource, ObjectOptions, render_next_text, render_summary_text,
    run_audit_with_objects,
};
use kayo_dsl::lang::compare::{CompareLeg, load_kayo_cases};
use kayo_dsl::lang::flow::{
    is_kayo_flow_manifest, prepare_kayo_flow, resolve_hillclimb_manifest, run_kayo_flow,
};
use serde::Deserialize;

use crate::CliError;

/// Subcommands for `kayo review <FLOW.toml>`.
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
        /// and `outcome_blake3` remained bit-identical (`FMT-6`).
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
    /// Emit compact prioritized agent worklist (`--next`).
    pub next: bool,
    /// Maximum gaps displayed by `--next`.
    pub next_limit: usize,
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
    if is_kayo_flow_manifest(target) {
        let (manifest, loaded) =
            prepare_kayo_flow(target, None).map_err(|e| CliError::Lang(Box::new(e)))?;
        let base_dir = target.parent().unwrap_or_else(|| Path::new("."));
        let mut out = Vec::with_capacity(manifest.program.len());
        for p in &manifest.program {
            let (abs, src) = if manifest.spec.driver == "source" {
                p.review_source(base_dir)
                    .map_err(|e| CliError::Lang(Box::new(e)))?
            } else {
                let abs = base_dir.join(&p.file);
                let src = std::fs::read_to_string(&abs).unwrap_or_default();
                (abs, src)
            };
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
    };

    let object_legs = match p.object_legs {
        Some("all") => Some(CompareLeg::CANONICAL.to_vec()),
        Some("none") => Some(vec![]),
        Some(csv) => Some(parse_legs_csv(csv)?),
        None => None,
    };
    let store = if p.no_cache || kayo_check::current_exe_digest().is_none() {
        None
    } else {
        crate::cache_adapter::default_user_cas_dir()
            .map(crate::cache_adapter::CasArtifactCache::open)
            .transpose()
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?
    };
    let objects = ObjectOptions {
        legs: object_legs,
        jobs: p.jobs,
        cache: store
            .as_ref()
            .map(|s| s as &dyn kayo_dsl::lang::cache::ArtifactCache),
    };
    let report = run_audit_with_objects(p.target, &opts, &objects)
        .map_err(|e| CliError::Lang(Box::new(e)))?;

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
    let rendered = if p.json_output {
        serde_json::to_string_pretty(&report)?
    } else if p.next {
        render_next_text(&report, p.next_limit)
    } else {
        let mut s = render_summary_text(&report);
        if let Some(hp) = p.html_out {
            use std::fmt::Write as _;
            let _ = writeln!(s, "\nWrote Lighthouse HTML report: {}", hp.display());
        }
        s
    };
    Ok((ok, rendered))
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
            for (id, abs, src) in &cases {
                let info = reconcile_case(id, abs, src, &ledger, repo_root.as_deref());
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
                }
            }
            if json_output {
                let payload = serde_json::json!({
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
                use std::fmt::Write as _;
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
                let outcomes = collect_observed_outcomes(target);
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
                let outcomes = collect_observed_outcomes(target);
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
                let outcomes = collect_observed_outcomes(target);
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
            let n = revoke_entries(&mut ledger, ids);
            save_review_ledger(&ledger_path, &ledger)
                .map_err(|e| CliError::Lang(Box::new(e)))?;
            format!("Revoked {n} case(s) from {}", ledger_path.display())
        }
    };

    if json_output {
        let payload = serde_json::json!({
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

fn collect_observed_outcomes(target: &Path) -> BTreeMap<String, String> {
    let mut outcomes = BTreeMap::new();
    if is_kayo_flow_manifest(target)
        && let Ok((_, _, flow_report)) = run_kayo_flow(target, None, None)
    {
        for fc in &flow_report.cases {
            if let Some(out) = fc
                .oracle
                .as_deref()
                .or_else(|| fc.legs.get("core-eval").map(String::as_str))
            {
                outcomes.insert(fc.id.clone(), out.to_owned());
            }
        }
    }
    outcomes
}

fn generate_csrf_token() -> String {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0_u128, |d| d.as_nanos());
    let mut h = blake3::Hasher::new();
    h.update(b"kayo:review-csrf-token:v1\0");
    h.update(&std::process::id().to_le_bytes());
    h.update(&now.to_le_bytes());
    let addr = (&raw const now) as usize;
    h.update(&addr.to_le_bytes());
    h.finalize().to_hex()[..32].to_owned()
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

fn validate_review_post_csrf(req: &str, expected_token: &str, expected_host: &str) -> bool {
    let token_ok = header_value(req, "X-Kayo-Review-Token") == Some(expected_token);
    let host_ok = header_value(req, "Host").is_some_and(|h| h == expected_host);
    let origin_ok =
        header_value(req, "Origin").is_none_or(|o| o == format!("http://{expected_host}"));
    token_ok && host_ok && origin_ok
}

fn serve_audit_http(
    target: &Path,
    opts: &AuditOptions,
    mut report: kayo_dsl::lang::audit::AuditReport,
    port: u16,
) -> Result<(bool, String), CliError> {
    let addr = format!("127.0.0.1:{port}");
    let listener = TcpListener::bind(&addr)?;
    let resolved = resolve_hillclimb_manifest(target);
    let ledger_path = review_ledger_path(&resolved);
    let csrf_token = generate_csrf_token();
    eprintln!(
        "Kayo Lighthouse Audit Server listening at http://{addr}/\n  target: {}\n  ledger: {}\n  Press Ctrl+C to stop.",
        report.target,
        ledger_path.display()
    );

    let cases = load_manifest_cases(&resolved)?;
    let repo_root = find_git_root(&resolved);

    for stream_res in listener.incoming() {
        let Ok(mut stream) = stream_res else {
            continue;
        };
        let mut buf = vec![0u8; 64 * 1024];
        let Ok(n) = stream.read(&mut buf) else {
            continue;
        };
        if n == 0 {
            continue;
        }
        let req = String::from_utf8_lossy(&buf[..n]);
        let first_line = req.lines().next().unwrap_or("");
        let mut parts = first_line.split_whitespace();
        let method = parts.next().unwrap_or("GET");
        let path = parts.next().unwrap_or("/");

        if method == "GET" && (path == "/" || path.starts_with("/?")) {
            let body = render_audit_html_with_token(&report, true, Some(&csrf_token));
            write_http(&mut stream, "200 OK", "text/html; charset=utf-8", body.as_bytes());
        } else if method == "GET" && path == "/api/report" {
            let body = serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_owned());
            write_http(&mut stream, "200 OK", "application/json", body.as_bytes());
        } else if method == "POST" && path == "/api/review" {
            if !validate_review_post_csrf(&req, &csrf_token, &addr) {
                write_http(
                    &mut stream,
                    "403 Forbidden",
                    "text/plain",
                    b"missing or invalid X-Kayo-Review-Token or Origin/Host header",
                );
                continue;
            }
            let body_str = req.split("\r\n\r\n").nth(1).unwrap_or("");
            match serde_json::from_str::<ReviewApiPayload>(body_str) {
                Ok(payload) => {
                    let head = git_rev_short("HEAD", repo_root.as_deref());
                    let reviewer = git_user_name(repo_root.as_deref());
                    let outcomes: BTreeMap<String, String> = report
                        .cases
                        .iter()
                        .filter(|c| !c.outcome_summary.is_empty())
                        .map(|c| (c.id.clone(), c.outcome_summary.clone()))
                        .collect();
                    let res = handle_review_api(
                        &ledger_path,
                        &cases,
                        &outcomes,
                        &payload,
                        head.as_deref(),
                        reviewer.as_deref(),
                    );
                    match res {
                        Ok(msg) => {
                            if let Ok(fresh_ledger) = load_review_ledger(&ledger_path) {
                                refresh_report_reviews(
                                    &mut report,
                                    &cases,
                                    &outcomes,
                                    &fresh_ledger,
                                    repo_root.as_deref(),
                                );
                            }
                            let _ = opts;
                            let resp = serde_json::json!({ "ok": true, "message": msg }).to_string();
                            write_http(&mut stream, "200 OK", "application/json", resp.as_bytes());
                        }
                        Err(e) => {
                            write_http(&mut stream, "400 Bad Request", "text/plain", e.as_bytes());
                        }
                    }
                }
                Err(e) => {
                    write_http(
                        &mut stream,
                        "400 Bad Request",
                        "text/plain",
                        format!("invalid JSON: {e}").as_bytes(),
                    );
                }
            }
        } else {
            write_http(&mut stream, "404 Not Found", "text/plain", b"not found");
        }
    }
    Ok((true, String::new()))
}

fn handle_review_api(
    ledger_path: &Path,
    cases: &[(String, PathBuf, String)],
    outcomes: &BTreeMap<String, String>,
    payload: &ReviewApiPayload,
    head: Option<&str>,
    reviewer: Option<&str>,
) -> Result<String, String> {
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
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

#[cfg(test)]
mod tests {
    use super::{parse_legs_csv, validate_review_post_csrf};
    use kayo_dsl::lang::compare::CompareLeg;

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
    }
}

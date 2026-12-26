#![forbid(unsafe_code)]
//! First-principles, table-first, zero-lies HTML audit console for [`AuditReport`].
//!
//! Design principles:
//! - Typographic clarity over decoration: neutral surfaces, hairline rules, zero neon borders,
//!   zero SVG donut rings, zero `fail 0 waived 0 uncov 0` spam.
//! - Unmistakable left-aligned headlines for every check and every kind of coverage.
//! - Zero hardcoded language concepts: group filter chips, comparator rows, requirements, and
//!   rule coverage rows are rendered purely from structured [`AuditReport`] data.
//! - Zero rounding lies: exact fractions + strictly floored percentages; color reserved strictly
//!   for actual failures (red), waivers/deficits (amber), and diffs.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::lang::audit::review::CaseReviewStatus;
use crate::lang::audit::{
    AuditReport, AxisScore, AxisStatus, CaseAuditEntry, CaseKind, GapSeverity, LegCellStatus,
    LegRunStatus, PlanSource, PropertyRelation, SubjectRow,
};
use crate::lang::backend::lean::obligations::Check;
use crate::lang::compare::CompareLeg;

/// Corpora with at most this many cases render every case as a full card.
const FULL_CORPUS_CASES: usize = 500;
/// Full-card limit of a larger corpus.
const MAX_FULL_CARDS: usize = 500;
/// Limit on the rendered bytes of the full cards of a larger corpus.
const MAX_CARD_BYTES: usize = 3 * 1024 * 1024 / 2;
/// Length limit of the free text in one compact row.
const COMPACT_TEXT_CHARS: usize = 120;

/// Render a self-contained, table-first zero-lies HTML audit report.
#[must_use]
pub fn render_audit_html(report: &AuditReport, serve_mode: bool) -> String {
    render_audit_html_with_token(report, serve_mode, None)
}

/// Render a self-contained, table-first zero-lies HTML audit report with an optional per-session
/// CSRF token for `--serve` mode.
#[must_use]
#[expect(clippy::too_many_lines, reason = "self-contained single-file HTML audit console")]
pub fn render_audit_html_with_token(
    report: &AuditReport,
    serve_mode: bool,
    csrf_token: Option<&str>,
) -> String {
    let mut out = String::with_capacity(64 * 1024);

    let needs_review_count = report
        .cases
        .iter()
        .filter(|c| {
            matches!(
                c.review.status,
                CaseReviewStatus::New | CaseReviewStatus::Changed | CaseReviewStatus::StaleWaiver
            )
        })
        .count();
    let waived_count = report
        .cases
        .iter()
        .filter(|c| {
            matches!(
                c.review.status,
                CaseReviewStatus::Waived | CaseReviewStatus::StaleWaiver
            )
        })
        .count();

    // Collect distinct case groups dynamically from data (ZERO hardcoded categories!)
    let mut groups: BTreeMap<&str, (&str, usize)> = BTreeMap::new();
    for c in &report.cases {
        groups
            .entry(c.group_key.as_str())
            .and_modify(|(_, n)| *n += 1)
            .or_insert((c.group_label.as_str(), 1));
    }

    let head_badge = report.git_head.as_deref().unwrap_or("untracked");
    let mode_lbl = if serve_mode {
        "live server · clicks update REVIEW.toml"
    } else {
        "static snapshot · clicks copy review CLI command"
    };

    out.push_str("<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\" />\n");
    let _ = writeln!(
        out,
        "<title>Kayo Audit — {} ({head_badge})</title>",
        esc(&report.title)
    );
    out.push_str("<style>\n");
    out.push_str(CSS);
    out.push_str("\n</style>\n</head>\n<body>\n");

    let extra_gate_count = report
        .gate_failures
        .iter()
        .filter(|msg| !report.soundness_failures.contains(*msg))
        .count();
    let total_blockers = report.soundness_failures.len() + extra_gate_count;
    let blockers_anchor = if total_blockers > 0 {
        " data-anchor=\"sec-blockers\""
    } else {
        ""
    };

    // Crisp neutral top bar — page always opens directly on title, legs, and status pills.
    out.push_str("<header>\n  <div class=\"container hdr-row\">\n    <div>\n");
    let _ = writeln!(out, "      <h1>{}</h1>", esc(&report.title));
    let _ = write!(
        out,
        "      <div class=\"meta-line\">flow <code>{}</code> &middot; projection <code>{}</code> &middot; commit <code>{}</code> &middot; sign-off ledger <code>{}</code>",
        esc(&report.target),
        esc(&report.projection_label),
        esc(head_badge),
        esc(&report.review_ledger_path)
    );
    if let Some(t) = &report.phase_timings_ms {
        let _ = write!(out, " &middot; elapsed <code>{}</code>", format_duration_ms(t.total_ms));
    }
    if report.cache_hits > 0 || report.cache_misses > 0 {
        let _ = write!(
            out,
            " &middot; CAS <code>{} hit / {} miss</code>",
            report.cache_hits, report.cache_misses
        );
    }
    let _ = writeln!(
        out,
        " &middot; <span class=\"mode-txt\">{mode_lbl}</span></div>"
    );
    out.push_str("<div class=\"leg-badges\">");
    for leg in &report.canonical_legs {
        let Some(row) = report.subjects.iter().find(|row| row.name == leg.name) else {
            continue;
        };
        let name = esc(&leg.name);
        match &leg.run_status {
            LegRunStatus::NotRun(reason) => {
                let _ = write!(
                    out,
                    "<span class=\"tag leg-notrun\">{name}: NOT RUN ({})</span>",
                    esc(&reason.to_string())
                );
            }
            LegRunStatus::Ran => {
                let class = if row.does_not_hold > 0 || row.inconclusive > 0 {
                    "leg-fail"
                } else if row.gaps + row.waived > 0 || leg.domain == 0 {
                    "c-warn"
                } else {
                    "leg-ok"
                };
                let _ = write!(
                    out,
                    "<span class=\"tag {class}\">{name} {}/{}</span>",
                    leg.holds, leg.domain
                );
            }
        }
    }
    out.push_str("</div></div>\n    <div class=\"hdr-status\">\n");
    if report.soundness_ok {
        out.push_str("      <span class=\"tag ok\">soundness: ok</span>\n");
    } else {
        let cnt = if report.soundness_failures.is_empty() {
            String::new()
        } else {
            format!(" ({})", report.soundness_failures.len())
        };
        let _ = writeln!(
            out,
            "      <button type=\"button\" class=\"tag fail hdr-jump\" data-jump=\"gaps\"{blockers_anchor}>soundness: fail{cnt}</button>"
        );
    }
    if report.gate_ok {
        out.push_str("      <span class=\"tag ok\">gate: pass</span>\n");
    } else {
        let cnt = if total_blockers == 0 {
            String::new()
        } else {
            format!(" ({total_blockers})")
        };
        let _ = writeln!(
            out,
            "      <button type=\"button\" class=\"tag fail hdr-jump\" data-jump=\"gaps\"{blockers_anchor}>gate: fail{cnt}</button>"
        );
    }
    out.push_str("    </div>\n  </div>\n</header>\n");

    out.push_str("<main class=\"container\">\n");

    // Unified Scorecard Table (first-principles typographic ledger!)
    render_scorecard_table(&mut out, report);

    // Compact collapsible Soundness & Gate Blockers strip (replaces above-header banners)
    render_blockers_strip(&mut out, report);

    // Compact collapsible Execution Plan & Phase Timings strip
    render_execution_strip(&mut out, report);

    // Compact collapsible CAS Exploratory Campaigns freshness strip (when applicable)
    render_campaigns_strip(&mut out, report);

    // Pick initial tab from first principles: surface failures/gaps before empty review banners.
    let initial_panel = if !report.soundness_ok || !report.gate_ok {
        "gaps"
    } else if needs_review_count > 0 {
        "review"
    } else if !report.gaps.is_empty() {
        "gaps"
    } else {
        "all-cases"
    };

    // Navigation Tabs
    out.push_str("<nav class=\"tabs\">\n");
    let tab_cls = |panel: &str| if panel == initial_panel { "tab active" } else { "tab" };
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"gaps\">Worklist <span class=\"cnt\">{}</span></button>",
        tab_cls("gaps"),
        report.gaps.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"review\">Needs Review <span class=\"cnt\" id=\"needs-rev-n\">{needs_review_count}</span></button>",
        tab_cls("review")
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"all-cases\">All Cases <span class=\"cnt\">{}</span></button>",
        tab_cls("all-cases"),
        report.cases.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"coverage\">Coverage <span class=\"cnt\">{}r · {}ob</span></button>",
        tab_cls("coverage"),
        report.coverage.rules.len(),
        report.coverage.obligations.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"mutations\">Mutations <span class=\"cnt\">{}/{}</span></button>",
        tab_cls("mutations"),
        report.mutations.killed, report.mutations.total
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"proofs\">Formal Proofs <span class=\"cnt\">{} laws · Lean {} · {}g</span></button>",
        tab_cls("proofs"),
        report.proofs.laws_total,
        if report.proofs.lean_status == LegRunStatus::Ran {
            "ran"
        } else {
            "off"
        },
        report.proofs.grammars.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"{}\" data-panel=\"waivers\">Waivers <span class=\"cnt\">{}</span></button>",
        tab_cls("waivers"),
        waived_count + report.coverage.waivers.len() + report.orphan_review_ids.len()
    );
    out.push_str("</nav>\n");

    // Panel: Worklist (Gaps, Digest/Transform Invariants, Grammar Cross-Leg Parity)
    render_worklist_panel(&mut out, report);

    // Panel: Needs Review / All Cases
    let status_counts = case_status_counts(&report.cases);
    out.push_str("<section class=\"panel\" id=\"panel-cases\">\n");
    out.push_str("  <div class=\"toolbar\">\n    <div class=\"group-chips\" id=\"case-groups\">\n");
    out.push_str("      <button class=\"chip active\" data-group=\"all\">All groups</button>\n");
    for (gkey, (glabel, count)) in &groups {
        let _ = writeln!(
            out,
            "      <button class=\"chip\" data-group=\"{}\">{} <span class=\"muted\">({count})</span></button>",
            esc(gkey),
            esc(glabel)
        );
    }
    out.push_str("    </div>\n");
    let status_buckets = [
        ("fail", "Failing", status_counts.failed),
        ("gap", "Declared gaps", status_counts.gaps),
        ("waived", "Waived", status_counts.waived),
        ("holds", "Holds", status_counts.holds),
    ];
    if status_buckets.iter().filter(|(_, _, c)| *c > 0).count() > 1 {
        out.push_str("    <div class=\"group-chips\" id=\"case-statuses\">\n");
        out.push_str("      <button class=\"chip active\" data-status=\"all\">All determinations</button>\n");
        for (key, label, count) in status_buckets {
            if count > 0 {
                let _ = writeln!(
                    out,
                    "      <button class=\"chip\" data-status=\"{key}\">{label} <span class=\"muted\">({count})</span></button>"
                );
            }
        }
        out.push_str("    </div>\n");
    }
    out.push_str("    <div class=\"toolbar-actions\">\n");
    out.push_str("      <input class=\"search\" id=\"case-search\" type=\"search\" placeholder=\"Filter id, path, result, hash...\" />\n");
    out.push_str("      <button class=\"btn\" id=\"toggle-all-source\">Expand source</button>\n");
    out.push_str("      <button class=\"btn approve-all\" id=\"approve-visible-btn\">Approve visible</button>\n");
    out.push_str("    </div>\n  </div>\n");

    let untracked = report
        .cases
        .iter()
        .filter(|c| c.review.status == CaseReviewStatus::NotTracked)
        .count();
    let signed_off = if untracked == 0 {
        "All corpus cases are signed off at their current BLAKE3 content hashes.".to_owned()
    } else {
        format!("No case awaits sign-off; {untracked} cases are outside <code>[review].domain</code>.")
    };
    let _ = writeln!(
        out,
        "  <div id=\"empty-review-banner\" class=\"empty-note hidden\">{signed_off}</div>"
    );
    render_cases(&mut out, &report.cases, serve_mode);
    out.push_str("</section>\n");

    // Panel: Coverage (Dynamic Rules + Declared Requirements + Observed Refusals)
    render_coverage_panel(&mut out, report);

    // Panel: Mutations, Kills & Properties
    render_mutations_panel(&mut out, report);

    // Panel: Z3 Proofs (Laws + Rule Overlaps + Arithmetic Bounds)
    render_proofs_panel(&mut out, report);

    // Panel: Waivers
    render_waivers_panel(&mut out, report);

    out.push_str("</main>\n<div id=\"toast\" class=\"toast hidden\"></div>\n");
    out.push_str("<script>\n");
    let _ = writeln!(out, "const SERVE_MODE = {};", if serve_mode { "true" } else { "false" });
    let _ = writeln!(
        out,
        "const REVIEW_CSRF_TOKEN = {};",
        script_json_string(csrf_token.unwrap_or(""))
    );
    let _ = writeln!(
        out,
        "const TARGET_MANIFEST = {};",
        script_json_string(&report.target)
    );
    let _ = writeln!(
        out,
        "const INITIAL_PANEL = {};",
        script_json_string(initial_panel)
    );
    out.push_str(JS);
    out.push_str("\n</script>\n</body>\n</html>\n");
    out
}

#[expect(clippy::too_many_lines, reason = "renders the 4-section scorecard table with subject, property, and coverage sub-rows")]
fn render_scorecard_table(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"scorecard\">\n");
    out.push_str("  <table class=\"score-tbl\">\n");
    out.push_str("    <thead>\n      <tr><th>Dimension</th><th class=\"num\">Exact</th><th class=\"num\">Rate</th><th class=\"bar-col\">Progress</th><th>Breakdown &amp; Deficits</th></tr>\n    </thead>\n    <tbody>\n");

    let sections: &[(&str, &str)] = &[
        ("checks", "Checks & Projections (Subjects)"),
        ("coverage", "Coverage & Mutations"),
        ("proofs", "Formal Proofs (by Obligation Kind & Prover)"),
        ("signoff", "Sign-Off & Waivers"),
    ];

    for &(sec_key, sec_title) in sections {
        let rows: Vec<&AxisScore> = report
            .axes
            .iter()
            .filter(|a| a.section == sec_key)
            .collect();
        let has_refusal_row =
            sec_key == "coverage" && !report.coverage.static_refusal_codes.is_empty();
        if rows.is_empty() && !has_refusal_row {
            continue;
        }
        let _ = writeln!(
            out,
            "      <tr class=\"sec-hdr\"><td colspan=\"5\">{}</td></tr>",
            esc(sec_title)
        );
        for ax in rows {
            render_axis_row(out, ax, report);
            // Expand structured per-subject sub-rows right under Subject Checks
            if ax.key == "checks" {
                for subj in &report.subjects {
                    render_subject_subrow(out, subj);
                }
            }
            // Place Observed Refusal Codes right under Declared Obligations (where `refusals = [...]` matches)
            if ax.key == "declared-obligations"
                && (!report.coverage.static_refusal_codes.is_empty()
                    || !report.coverage.runtime_refusal_codes.is_empty())
            {
                let tip = help_icon(
                    "Informational inventory (not a projection or pass/fail gate): distinct static and runtime refusal codes triggered across the corpus (e.g. `linear-field-borrow`, `int-overflow`), matched against `[[obligation]] refusals = [...]`.",
                );
                let _ = writeln!(
                    out,
                    "      <tr class=\"sub-row\" data-jump=\"coverage\"><td class=\"indent\">Observed Refusal Codes {tip}</td><td class=\"num mono\">{} static · {} runtime</td><td class=\"num muted\">info</td><td></td><td class=\"muted\">distinct negative error codes exercised across corpus</td></tr>",
                    report.coverage.static_refusal_codes.len(),
                    report.coverage.runtime_refusal_codes.len()
                );
            }
            // Expand user-declared [[property]] sub-rows right under Declared Properties
            if ax.key == "properties" {
                for prop in &report.properties {
                    let rel_lbl = match prop.relation {
                        PropertyRelation::EquivalentOutputs => "equivalent_outputs",
                        PropertyRelation::DistinctOutputs => "distinct_outputs",
                        PropertyRelation::FixedPoint => "fixed_point",
                    };
                    let deficit = if prop.holds {
                        format!(
                            "{rel_lbl} across {} case(s) · Holds",
                            prop.cases.len()
                        )
                    } else {
                        format!(
                            "<span class=\"{}\">{}</span>",
                            if prop.waived { "c-warn" } else { "c-fail" },
                            esc(&prop.failures.join("; "))
                        )
                    };
                    let tip_text = if prop.description.is_empty() {
                        format!("User-declared `[[property]]` ({rel_lbl}) over: {}", prop.cases.join(", "))
                    } else {
                        prop.description.clone()
                    };
                    let tip = help_icon(&tip_text);
                    let _ = writeln!(
                        out,
                        "      <tr class=\"sub-row\" data-jump=\"mutations\"><td class=\"indent\"><code>{}</code> {tip}</td><td class=\"num mono\">{} cases</td><td class=\"num mono\">{}</td><td></td><td>{deficit}</td></tr>",
                        esc(&prop.name),
                        prop.cases.len(),
                        if prop.holds {
                            "<span class=\"c-ok\">Holds</span>"
                        } else if prop.xpass {
                            "<span class=\"c-fail\">XPass</span>"
                        } else if prop.waived {
                            "<span class=\"c-warn\">Waived</span>"
                        } else {
                            "<span class=\"c-fail\">DoesNotHold</span>"
                        }
                    );
                }
            }
        }
        // If there were no Declared Obligations rows, still surface Observed Refusal Codes in Coverage
        if sec_key == "coverage"
            && !report.axes.iter().any(|a| a.key == "declared-obligations")
            && (!report.coverage.static_refusal_codes.is_empty()
                || !report.coverage.runtime_refusal_codes.is_empty())
        {
            let tip = help_icon(
                "Informational inventory (not a projection or pass/fail gate): distinct static and runtime refusal codes triggered across the corpus.",
            );
            let _ = writeln!(
                out,
                "      <tr class=\"sub-row\" data-jump=\"coverage\"><td class=\"indent\">Observed Refusal Codes {tip}</td><td class=\"num mono\">{} static · {} runtime</td><td class=\"num muted\">info</td><td></td><td class=\"muted\">distinct negative error codes exercised across corpus</td></tr>",
                report.coverage.static_refusal_codes.len(),
                report.coverage.runtime_refusal_codes.len()
            );
        }
        if sec_key == "coverage"
            && let Some(cur) = &report.curated_mutations
            && !cur.executed
        {
            let tip = help_icon(
                "Hand-authored misunderstanding catalog in sibling `MUTATIONS.toml` (each `[[mutation]]` entry is a specific semantic bug the corpus should kill).",
            );
            let detail = if cur.executed {
                format!(
                    "{}/{} killed ({} survived)",
                    cur.killed,
                    cur.total,
                    cur.survived.len()
                )
            } else {
                format!("{} declared mutations in <code>{}</code>", cur.total, esc(&cur.path))
            };
            let _ = writeln!(
                out,
                "      <tr class=\"sub-row\" data-jump=\"mutations\"><td class=\"indent\">Curated <code>MUTATIONS.toml</code> {tip}</td><td class=\"num mono\">{}</td><td class=\"num muted\">{}</td><td></td><td class=\"muted\">{detail}</td></tr>",
                cur.total,
                if cur.executed { "ran" } else { "catalog" }
            );
        }
    }

    out.push_str("    </tbody>\n  </table>\n</section>\n");
}

#[expect(clippy::too_many_lines, reason = "maps each axis key to its honest nonzero deficit labels")]
fn render_axis_row(out: &mut String, ax: &AxisScore, report: &AuditReport) {
    let cls = match ax.status {
        AxisStatus::Pass => "ok",
        AxisStatus::PassWithWaivers | AxisStatus::Warn => "warn",
        AxisStatus::Fail => "fail",
    };
    let width_pct = format!("{}.{}", ax.floor_pct_tenths / 10, ax.floor_pct_tenths % 10);

    // Build honest, nonzero-only deficit summary (NEVER `fail 0 waived 0 uncov 0` spam!)
    let mut parts: Vec<String> = Vec::new();
    if ax.failed > 0 {
        let lbl = match ax.key.as_str() {
            "z3-laws" => "refuted",
            "lean-proof-package" => "failed audit",
            "z3-overlaps" => "overlapping",
            "review" => "stale waivers",
            "transforms" => "invariant failures",
            "mutations" => "inconclusive",
            "spec-properties" => "violated",
            "campaigns" => "findings",
            "crash-dst"
            | "refinement-adequacy"
            | "grammar-tooling"
            | "grammar-gen-parity"
            | "fmt-metamorphic"
            | "fmt-2d" => "failed",
            _ => "DoesNotHold",
        };
        parts.push(format!("<span class=\"c-fail\">{} {lbl}</span>", ax.failed));
    }
    if ax.gaps > 0 {
        parts.push(format!("<span class=\"c-warn\">{} declared gaps</span>", ax.gaps));
    }
    if ax.waived > 0 {
        parts.push(format!("<span class=\"c-warn\">{} waived</span>", ax.waived));
    }
    if ax.uncovered > 0 {
        if ax.key == "review" {
            let ch = report
                .cases
                .iter()
                .filter(|c| c.review.status == CaseReviewStatus::Changed)
                .count();
            let nw = report
                .cases
                .iter()
                .filter(|c| c.review.status == CaseReviewStatus::New)
                .count();
            if ch > 0 {
                parts.push(format!("<span class=\"c-warn\">{ch} changed</span>"));
            }
            if nw > 0 {
                parts.push(format!("<span class=\"c-info\">{nw} new</span>"));
            }
        } else {
            let lbl = match ax.key.as_str() {
                "mutations" | "curated-mutations" => "survived",
                "canonical-legs" => "NOT RUN",
                "spec-self-tests" => "not run",
                "rule-obligations" | "grammar-obligations" => "unreached (0 hits)",
                "declared-obligations" => "unreached",
                "semantic-depth-coverage"
                | "compiler-diagnostics"
                | "fmt-completeness"
                | "fmt-2d"
                | "fmt-lr" => "uncovered",
                "grammar-gen-parity" => "skipped / unprobed",
                "campaigns" => "stale / never run",
                "crash-dst" => "without a verdict",
                "z3-laws" | "z3-overlaps" | "fmt-metamorphic" => "inconclusive",
                "lean-proof-package" => "advisory / unverified",
                key if key.starts_with("lean-") => "pending kernel audit",
                "grammar-unambiguity" => "conflicts / advisory",
                "z3-bounds" => "possible overflow",
                _ => "Inconclusive",
            };
            parts.push(format!("<span class=\"c-warn\">{} {lbl}</span>", ax.uncovered));
        }
    }
    if ax.key == "semantic-depth-coverage" && !report.coverage.proved_dead_branches.is_empty() {
        parts.push(format!(
            "<span class=\"c-ok\">{} proved-dead [Z3]</span>",
            report.coverage.proved_dead_branches.len()
        ));
    }
    let breakdown = if ax.key == "lean-proof-package" && ax.total == 0 {
        "<span class=\"muted\">No package theorems reported</span>".to_owned()
    } else if parts.is_empty() {
        "<span class=\"muted\">Holds · 0 deficits</span>".to_owned()
    } else {
        parts.join(" &middot; ")
    };

    let tip = help_icon(axis_help(&ax.key));
    let anchor = axis_anchor(&ax.key).map_or_else(String::new, |id| format!(" data-anchor=\"{id}\""));
    let _ = writeln!(
        out,
        "      <tr class=\"axis-row\" data-jump=\"{}\"{anchor}>",
        esc(&ax.drill_tab)
    );
    let _ = writeln!(
        out,
        "        <td class=\"dim-name\">{} {tip}</td>",
        esc(&ax.label)
    );
    let _ = writeln!(
        out,
        "        <td class=\"num mono\"><strong>{}</strong> / {}</td>",
        ax.passed, ax.total
    );
    let _ = writeln!(
        out,
        "        <td class=\"num mono c-{cls}\">{}</td>",
        esc(&ax.pct_display)
    );
    let _ = writeln!(
        out,
        "        <td><div class=\"bar\"><div class=\"bar-fill {cls}\" style=\"width:{width_pct}%\"></div></div></td>"
    );
    let _ = writeln!(out, "        <td>{breakdown}</td>");
    out.push_str("      </tr>\n");
}

fn axis_anchor(key: &str) -> Option<&'static str> {
    match key {
        "transforms" => Some("sec-transforms"),
        "grammar-gen-parity" => Some("sec-grammar-fuzz"),
        "crash-dst" => Some("sec-crash-dst"),
        "campaigns" => Some("sec-campaigns"),
        "refinement-adequacy" => Some("sec-refinement-adequacy"),
        "rule-obligations" => Some("sec-rules"),
        "grammar-obligations" => Some("sec-grammar-prod"),
        "declared-obligations" => Some("sec-obligations"),
        "semantic-depth-coverage" => Some("sec-semantic-cov"),
        "fmt-completeness" | "fmt-2d" | "fmt-lr" | "fmt-metamorphic" => Some("sec-fmt"),
        "compiler-diagnostics" => Some("sec-compiler-diag"),
        "properties" => Some("sec-properties"),
        "cross-checks" => Some("sec-cross-checks"),
        k if k.starts_with("check:") => Some("sec-cross-checks"),
        "curated-mutations" => Some("sec-curated-mut"),
        "mutations" => Some("sec-auto-mut"),
        "spec-properties" => Some("sec-spec-props"),
        "z3-laws" => Some("sec-z3-laws"),
        "z3-overlaps" => Some("sec-z3-overlaps"),
        "z3-bounds" => Some("sec-z3-bounds"),
        "lean-proof-package" => Some("sec-lean-pkg"),
        k if k.starts_with("lean-") => Some("sec-lean-theorems"),
        "grammar-unambiguity" => Some("sec-grammars"),
        _ => None,
    }
}

fn help_icon(text: &str) -> String {
    format!(
        "<span class=\"help-wrap\" tabindex=\"0\" role=\"button\" aria-label=\"Explain this check\"><span class=\"help-q\">?</span><span class=\"help-pop\">{}</span></span>",
        esc(text)
    )
}

fn axis_help(key: &str) -> &'static str {
    match key {
        "canonical-legs" => {
            "Shows how many of the five canonical legs ran and agreed on the corpus. Skipped legs leave a coverage gap."
        }
        "spec-self-tests" => {
            "Runs every test declared by the specification on all five legs independently of the corpus selection."
        }
        "object-legs" => {
            "Compares object-language backend subjects (CoreEval, Native, Lean, KORE-Lean) configured with `role = \"object\"`."
        }
        "checks" => "Runs every corpus case across the reference specification and each implementation subject under the flow's projection (e.g. `result (end)` or `WasmResult`). Every subject in domain must produce the exact same projected result (`Holds`).",
        "properties" => "User-declared cross-case metamorphic `[[property]]` checks from `hillclimb.toml` (`equivalent_outputs`, `distinct_outputs`, or `fixed_point` across a named group of cases under a projection).",
        "cross-checks" => "Domain-scoped cross-projection `[[check]]` assertions from `hillclimb.toml` comparing projected outcomes across two or more `[[projection]]` entries on every in-domain case.",
        k if k.starts_with("check:") => "Domain-scoped cross-projection `[[check]]` assertion from `hillclimb.toml` comparing projected outcomes across two or more `[[projection]]` entries on every in-domain case.",
        "grammar-tooling" => "Validates emitted TextMate and Tree-sitter tooling artifacts against Purdom-generated grammar sentences.",
        "grammar-gen-parity" => "Fuzzes generated grammar inputs across CoreEval and compiled subjects (Native/Lean) checking parse, unparse, highlight, and driver evaluation parity.",
        "crash-dst" => "Crashes the implementation of every `refinement` with a `crash` clause at every step, including during recovery, and checks that the recovered state refines the specification. Counts are crash images; `Sampled` coverage means that a bound left faults out.",
        "campaigns" => "Checks content-addressed CAS receipts for gated exploratory campaigns declared under `[hillclimb.campaigns]` (`fuzz`, `cliffs`, `crash_dst`, `refine`) at the current World-1 semantic digest.",
        "refinement-adequacy" => "Runs in-process refinement adequacy gates (`Q0`, `Q1`, `Q4`, `Q5`, `Q6`) for every `refinement` declared by the specification.",
        "transforms" => "Checks canonical Core-IR content-addressing digest stability and per-case blast-radius dependency witnesses (`CaseDepSet`).",
        "fmt-metamorphic" => "Runs universal metamorphic formatter operators (idempotence, trivia/comment attachment, token-preservation) across the formatter corpus.",
        "rule-obligations" => "Counts how many `machine` `rule`s and spec functions actually fired dynamically during `core-eval`. Any 0-hit entry is an unreached obligation (dead or untested spec code).",
        "grammar-obligations" => "Counts how many user-declared `grammar` productions actually reduced dynamically while parsing corpus inputs during `core-eval`. Any 0-hit production is an untested syntax form.",
        "declared-obligations" => "Checks explicit `[[obligation]]` entries declared in `hillclimb.toml` (required corpus cases, static/runtime refusal codes, fired rules, queries, or `[[fmt_pattern]]` hits).",
        "compiler-diagnostics" => "Checks that every static refusal code registered in `DIAGNOSTIC_CATALOG` is exercised by at least one holding corpus case.",
        "semantic-depth-coverage" => "Tracks dense semantic obligations over sealed World-1 IR: function/rule branches, depth-2 rule windows and call/effect/syntax edges, grammar slots/negatives, lexer boundaries, and guard MC/DC.",
        "fmt-completeness" => "5-axis formatter & lint completeness: constructs, layout slots/directives, token-boundary spacing pairs, positive+negative lint checks, and formatter mutation kills.",
        "fmt-2d" => "2D formatter completeness over trivia shapes, `(directive, trivia)` cells, and multi-character token merge hazards.",
        "fmt-lr" => "Coverage of positive precedence/associativity-resolved `LR(1)` conflict cells in the grammar.",
        "curated-mutations" => "Curated spec misunderstandings from sibling `MUTATIONS.toml`, applied in-memory to `[spec]` and checked against the full `hillclimb.toml` corpus (killed = at least one corpus case catches the spec bug).",
        "mutations" => "Automatically injects small bugs into `[spec]`'s surface `.kayo` AST and Core-IR (`+`→`-`, drop `requires`, swap `if`, flip `Bool`), re-elaborates, and checks whether the corpus catches them. Killed = outcome changed; Survived = corpus blind spot.",
        "z3-laws" => "Translates every `law name: forall ...` in your `.kayo` files to SMT-LIB2 and asks Z3 for a counterexample across ALL inputs. `proved` = `unsat`; `refuted` = core-eval-confirmed counterexample (hard soundness failure); `inconclusive` = outside SMT fragment (checked by Rust law search / Lean 4).",
        "z3-overlaps" => "Checks pairs of autonomous `machine` rules whose guards aren't syntactically disjoint by asking Z3 whether `guard_A ∧ guard_B` is satisfiable (preventing non-deterministic ambiguity).",
        "lean-roundtrips" => "Generated mapping theorems check decoding after encoding within the stated domain.",
        "lean-canonical" => "Generated mapping theorems check canonical re-encoding after decoding within the stated domain.",
        "lean-readonly-input" | "lean-readonly-step" | "lean-readonly-star" => "Generated theorems proving `readonly` tapes remain unchanged across callable rules, single autonomous steps, and multi-step runs.",
        "lean-step-complete" => "Generated step completeness theorems relate the step relation back to autonomous execution.",
        "lean-determinism" => "Generated theorems proving autonomous machine execution is deterministic.",
        "spec-properties" => "Only gated specification assertions contribute to this score. The proof panel also lists advisory measurements.",
        "lean-proof-package" => "Named package theorems checked by the Lean kernel. Advisory names have no verification credit.",
        "lean-fuel-mono" => "Increasing the fuel budget preserves a completed evaluation.",
        "lean-step-sound" => "Generated step soundness theorems relate successful autonomous execution to the step relation.",
        "grammar-unambiguity" => "Formal grammar class check on every `grammar` block: `LL(1)` and precedence-resolved `LR(1)` mathematically prove unambiguity. When conflicts exist, bounded search looks for a concrete shortest ambiguous token sequence. Advisory by default; set `[hillclimb] grammar_class = \"lr1\"` or `\"ll1\"` in `hillclimb.toml` to enforce.",
        "z3-bounds" => "Advisory check on every checked fixed-width `+`/`-`/`*` inside `machine` rules: `safe` means Z3 proved overflow/underflow unreachable under the rule's guards; warnings show extreme inputs that trigger runtime overflow refusal.",
        "review" => "Reconciles every corpus file's BLAKE3 content identity against `REVIEW.toml`. Unchanged signed-off files stay `approved`; edited files become `changed` with inline diffs vs their signed-off commit; edited waivers become `stale waiver` soundness failures.",
        k if k.starts_with("fmt:") => "Checks canonical formatting projection parity and fixed-point behavior across corpus cases.",
        _ => "Measured check in this Kayo flow audit report.",
    }
}

fn render_subject_subrow(out: &mut String, subj: &SubjectRow) {
    if let LegRunStatus::NotRun(reason) = &subj.run_status {
        let _ = writeln!(
            out,
            "      <tr class=\"sub-row\" data-jump=\"all-cases\"><td class=\"indent\"><code>{}</code></td><td class=\"num mono\">—</td><td class=\"num mono c-warn\">NOT RUN</td><td></td><td><span class=\"c-warn\">NOT RUN — {}</span></td></tr>",
            esc(&subj.name),
            esc(&reason.to_string())
        );
        return;
    }
    let holds = subj.runtime_holds + subj.static_refusal_holds;
    let domain = subj.runtime_domain + subj.static_refusal_domain;
    let mut notes = Vec::new();
    notes.push(esc(&subj.kind));
    if subj.runtime_domain > 0 {
        notes.push(format!("runtime {}/{}", subj.runtime_holds, subj.runtime_domain));
    }
    if subj.static_refusal_domain > 0 {
        notes.push(format!(
            "static refusal {}/{}",
            subj.static_refusal_holds, subj.static_refusal_domain
        ));
    }
    if subj.outside_domain > 0 {
        notes.push(format!("domain: {domain}/{}", domain + subj.outside_domain));
    }
    if subj.gaps > 0 {
        notes.push(format!("<span class=\"c-warn\">{} declared gaps</span>", subj.gaps));
    }
    if subj.waived > 0 {
        notes.push(format!("<span class=\"c-warn\">{} waived</span>", subj.waived));
    }
    if subj.inconclusive > 0 {
        notes.push(format!("<span class=\"c-fail\">{} Inconclusive</span>", subj.inconclusive));
    }
    if subj.does_not_hold > 0 {
        notes.push(format!("<span class=\"c-fail\">{} DoesNotHold</span>", subj.does_not_hold));
    }
    for (b, cnt) in &subj.blockers {
        notes.push(format!("<span class=\"c-fail\">blocker:{}:{}</span>", esc(b), cnt));
    }

    let rate = if domain == 0 {
        "—".to_owned()
    } else {
        super::format_floor_pct(super::compute_floor_pct_tenths(holds, domain))
    };
    let cls = if subj.does_not_hold > 0 || subj.inconclusive > 0 {
        "c-fail"
    } else if subj.gaps + subj.waived > 0 {
        "c-warn"
    } else {
        "muted"
    };
    let _ = writeln!(
        out,
        "      <tr class=\"sub-row\" data-jump=\"all-cases\"><td class=\"indent\"><code>{}</code></td><td class=\"num mono\">{holds} / {domain}</td><td class=\"num mono {cls}\">{rate}</td><td></td><td class=\"muted\">{}</td></tr>",
        esc(&subj.name),
        notes.join(" &middot; ")
    );
}

/// Full cards by case index.
///
/// A corpus above [`FULL_CORPUS_CASES`] omits passing cases outside `[review].domain`, and admits
/// the others in the order failing, pinned, awaiting sign-off, signed off until a limit is reached.
fn full_cards(cases: &[CaseAuditEntry], serve_mode: bool) -> BTreeMap<usize, String> {
    let render = |case| {
        let mut card = String::new();
        render_case_card(&mut card, case, serve_mode);
        card
    };
    if cases.len() <= FULL_CORPUS_CASES {
        return cases.iter().map(render).enumerate().collect();
    }
    let mut ranked: Vec<(usize, usize)> = cases
        .iter()
        .enumerate()
        .filter_map(|(index, case)| {
            let rank = match case.determination_kind() {
                CaseKind::Failed | CaseKind::Incomplete | CaseKind::XPass => 0,
                CaseKind::Gap | CaseKind::Waived => 1,
                _ if needs_review(case) => 2,
                _ if case.review.status == CaseReviewStatus::NotTracked => return None,
                _ => 3,
            };
            Some((rank, index))
        })
        .collect();
    ranked.sort_unstable();
    let mut budget = MAX_CARD_BYTES;
    let mut full = BTreeMap::new();
    for (_, index) in ranked {
        if full.len() == MAX_FULL_CARDS {
            break;
        }
        // Rendering never shrinks the source, so an oversized one needs no trial.
        if cases[index].source.len() > budget {
            continue;
        }
        let card = render(&cases[index]);
        if let Some(rest) = budget.checked_sub(card.len()) {
            budget = rest;
            full.insert(index, card);
        }
    }
    full
}

fn render_cases(out: &mut String, cases: &[CaseAuditEntry], serve_mode: bool) {
    let full = full_cards(cases, serve_mode);
    out.push_str("  <div class=\"cards\" id=\"cards\">\n");
    for card in full.values() {
        out.push_str(card);
    }
    out.push_str("  </div>\n");
    if full.len() == cases.len() {
        return;
    }
    let _ = writeln!(
        out,
        "  <p class=\"muted\">{} cases are listed without source. Sign them off with <code>kayo review</code>.</p>",
        cases.len() - full.len()
    );
    out.push_str("  <table class=\"data-tbl\" id=\"case-rows\"><thead><tr><th>Case</th><th>Result</th><th>Legs</th><th>Review</th></tr></thead><tbody>\n");
    for (index, case) in cases.iter().enumerate() {
        if !full.contains_key(&index) {
            render_case_row(out, case);
        }
    }
    out.push_str("  </tbody></table>\n");
}

/// The first [`COMPACT_TEXT_CHARS`] characters of `text`, escaped.
fn clipped(text: &str) -> String {
    match text.char_indices().nth(COMPACT_TEXT_CHARS) {
        Some((end, _)) => format!("{}…", esc(&text[..end])),
        None => esc(text),
    }
}

fn format_duration_ms(ms: u64) -> String {
    if ms < 1_000 {
        format!("{ms} ms")
    } else if ms < 60_000 {
        format!("{}.{} s", ms / 1_000, (ms % 1_000) / 100)
    } else {
        format!("{}m {}s", ms / 60_000, (ms % 60_000) / 1_000)
    }
}

const fn plan_source_label(src: PlanSource) -> &'static str {
    match src {
        PlanSource::Cli => "cli",
        PlanSource::Fast => "fast",
        PlanSource::Manifest => "manifest",
        PlanSource::Default => "default",
    }
}

fn format_leg_list(legs: &[CompareLeg]) -> String {
    if legs.is_empty() {
        "none".to_owned()
    } else {
        legs.iter()
            .map(|l| l.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    }
}

fn render_blockers_strip(out: &mut String, report: &AuditReport) {
    if report.soundness_ok && report.gate_ok {
        return;
    }
    let extra_gate: Vec<&str> = report
        .gate_failures
        .iter()
        .filter(|msg| !report.soundness_failures.contains(*msg))
        .map(String::as_str)
        .collect();
    let total = report.soundness_failures.len() + extra_gate.len();
    if total == 0 {
        return;
    }
    let gap_summaries: std::collections::BTreeSet<&str> =
        report.gaps.iter().map(|g| g.summary.as_str()).collect();
    let mut rows: Vec<(&'static str, &'static str, &str, bool)> = Vec::with_capacity(total);
    for msg in &report.soundness_failures {
        rows.push((
            "SOUNDNESS",
            "rev-fail",
            msg.as_str(),
            gap_summaries.contains(msg.as_str()),
        ));
    }
    for msg in &extra_gate {
        rows.push(("GATE", "rev-warn", *msg, gap_summaries.contains(*msg)));
    }
    // Surface policy-only blockers not already present in the Worklist first.
    rows.sort_by_key(|(_, _, _, in_worklist)| *in_worklist);
    let policy_only = rows.iter().filter(|(_, _, _, in_w)| !*in_w).count();

    let mut summary_parts = Vec::new();
    if !report.soundness_failures.is_empty() {
        let n = report.soundness_failures.len();
        summary_parts.push(format!("{n} soundness"));
    }
    if !extra_gate.is_empty() {
        let n = extra_gate.len();
        summary_parts.push(format!(
            "{n} gate policy{}",
            if n == 1 { "" } else { " items" }
        ));
    }
    if policy_only == 0 {
        summary_parts.push("all tracked in Worklist below".to_owned());
    } else if policy_only < total {
        summary_parts.push(format!("{policy_only} policy-only"));
    }
    let heading = if !report.soundness_ok && !extra_gate.is_empty() {
        "Soundness &amp; Gate Blockers"
    } else if !report.soundness_ok {
        "Soundness Blockers"
    } else {
        "Gate Blockers"
    };

    let mut body = String::from(
        "<table class=\"data-tbl\"><thead><tr><th>Kind</th><th>Blocker</th><th>Tracked</th></tr></thead><tbody>\n",
    );
    for (kind, cls, msg, in_worklist) in rows {
        let where_lbl = if in_worklist {
            "<span class=\"muted sm\">Worklist</span>"
        } else {
            "<span class=\"c-warn sm\">Policy only</span>"
        };
        let _ = writeln!(
            body,
            "  <tr><td><span class=\"rev-tag {cls}\">{kind}</span></td><td>{}</td><td>{where_lbl}</td></tr>",
            esc(msg)
        );
    }
    body.push_str("</tbody></table>\n");

    let tone = if report.soundness_ok {
        FoldTone::Warn
    } else {
        FoldTone::Fail
    };
    render_fold_bar_with_id(
        out,
        Some("sec-blockers"),
        tone,
        total,
        &format!("{heading} · {}", esc(&summary_parts.join(" · "))),
        &body,
    );
}

#[expect(clippy::too_many_lines, reason = "renders compact execution plan and phase timing telemetry strip")]
fn render_execution_strip(out: &mut String, report: &AuditReport) {
    if report.plan.is_none()
        && report.phase_timings_ms.is_none()
        && report.cache_hits == 0
        && report.cache_misses == 0
    {
        return;
    }
    let mut summary_parts = Vec::new();
    if let Some(plan) = &report.plan {
        summary_parts.push(format!(
            "subjects: {} ({})",
            format_leg_list(&plan.subject_legs.value),
            plan_source_label(plan.subject_legs.source)
        ));
        if !plan.object_legs.value.is_empty() {
            summary_parts.push(format!("objects: {}", format_leg_list(&plan.object_legs.value)));
        }
        let mut flags = Vec::new();
        flags.push(if plan.z3_proofs.value { "Z3:on" } else { "Z3:off" });
        flags.push(if plan.law_search.value {
            "law-search:on"
        } else {
            "law-search:off"
        });
        flags.push(if plan.mutations.value {
            "mutations:on"
        } else {
            "mutations:off"
        });
        flags.push(if plan.lean_live.value {
            "lean-live:on"
        } else {
            "lean-live:off"
        });
        summary_parts.push(flags.join(" · "));
        if !plan.unmet_manifest_requirements.is_empty() {
            summary_parts.push(format!(
                "{} unmet manifest req(s)",
                plan.unmet_manifest_requirements.len()
            ));
        }
    }
    if let Some(t) = &report.phase_timings_ms {
        summary_parts.push(format!("elapsed {}", format_duration_ms(t.total_ms)));
    }
    if report.cache_hits > 0 || report.cache_misses > 0 {
        summary_parts.push(format!(
            "CAS {} hit / {} miss",
            report.cache_hits, report.cache_misses
        ));
    }

    let mut body = String::new();
    if let Some(plan) = &report.plan {
        if !plan.unmet_manifest_requirements.is_empty() {
            body.push_str("<div class=\"fail-box\"><div class=\"fail-hdr\">Unmet manifest requirements (switched off on CLI)</div><ul>");
            for req in &plan.unmet_manifest_requirements {
                let _ = writeln!(body, "<li><code>{}</code></li>", esc(req));
            }
            body.push_str("</ul></div>");
        }
        body.push_str("<table class=\"data-tbl\"><thead><tr><th>Execution Axis</th><th>Effective Value</th><th>Source</th></tr></thead><tbody>");
        let rows: [(&str, String, PlanSource); 7] = [
            (
                "Subject legs",
                format_leg_list(&plan.subject_legs.value),
                plan.subject_legs.source,
            ),
            (
                "Object legs",
                format_leg_list(&plan.object_legs.value),
                plan.object_legs.source,
            ),
            (
                "Grammar parity legs",
                format_leg_list(&plan.fuzz_legs.value),
                plan.fuzz_legs.source,
            ),
            (
                "Live Lean verification",
                if plan.lean_live.value { "enabled" } else { "disabled" }.to_owned(),
                plan.lean_live.source,
            ),
            (
                "Z3 proofs (laws, overlaps, bounds)",
                if plan.z3_proofs.value { "enabled" } else { "disabled" }.to_owned(),
                plan.z3_proofs.source,
            ),
            (
                "In-process Rust law search",
                if plan.law_search.value { "enabled" } else { "disabled" }.to_owned(),
                plan.law_search.source,
            ),
            (
                "Mutation campaigns",
                if plan.mutations.value { "enabled" } else { "disabled" }.to_owned(),
                plan.mutations.source,
            ),
        ];
        for (label, val, src) in rows {
            let _ = writeln!(
                body,
                "<tr><td>{label}</td><td><code>{}</code></td><td class=\"mono muted\">{}</td></tr>",
                esc(&val),
                plan_source_label(src)
            );
        }
        body.push_str("</tbody></table>");
    }
    if let Some(t) = &report.phase_timings_ms {
        body.push_str("<table class=\"data-tbl\"><thead><tr><th>Audit Phase</th><th class=\"num\">Duration</th><th class=\"num\">Share</th></tr></thead><tbody>");
        let phases = [
            ("Flow, subjects &amp; reporting", t.flow_ms),
            ("Coverage &amp; obligations", t.coverage_ms),
            ("Curated mutations (MUTATIONS.toml)", t.curated_mutations_ms),
            ("Auto mutations (AST + Core-IR)", t.auto_mutations_ms),
            ("Grammar cross-leg parity", t.fuzz_ms),
            ("Proofs (main-thread + wait)", t.proofs_ms),
            ("Formatter &amp; lint completeness", t.fmt_ms),
        ];
        for (label, ms) in phases {
            let pct = if t.total_ms > 0 {
                let tenths = (u128::from(ms) * 1000) / u128::from(t.total_ms);
                format!("{}.{}%", tenths / 10, tenths % 10)
            } else {
                "—".to_owned()
            };
            let _ = writeln!(
                body,
                "<tr><td>{label}</td><td class=\"num mono\">{}</td><td class=\"num mono muted\">{pct}</td></tr>",
                format_duration_ms(ms)
            );
        }
        let _ = writeln!(
            body,
            "<tr><td><strong>Total wall time</strong></td><td class=\"num mono\"><strong>{}</strong></td><td class=\"num mono\">100%</td></tr>",
            format_duration_ms(t.total_ms)
        );
        if t.proof_worker_ms > 0 {
            let _ = writeln!(
                body,
                "<tr><td class=\"muted\">Concurrent Lean audit worker (overlaps phases)</td><td class=\"num mono muted\">{}</td><td class=\"num muted\">overlap</td></tr>",
                format_duration_ms(t.proof_worker_ms)
            );
        }
        body.push_str("</tbody></table>");
    }
    let tone = if report
        .plan
        .as_ref()
        .is_some_and(|p| !p.unmet_manifest_requirements.is_empty())
    {
        FoldTone::Warn
    } else {
        FoldTone::Info
    };
    let row_cnt = usize::from(report.plan.is_some()) * 7
        + usize::from(report.phase_timings_ms.is_some()) * 8;
    render_fold_bar(
        out,
        tone,
        row_cnt,
        &format!("Execution Plan &amp; Timings · {}", esc(&summary_parts.join(" · "))),
        &body,
    );
}

fn campaign_status_badge(row: &crate::lang::campaign::CampaignFreshnessRow) -> (&'static str, String) {
    use crate::lang::campaign::{CampaignFreshness, CampaignStaleReason, CampaignStatus};
    match row.freshness {
        CampaignFreshness::NeverRun => ("muted", "never run".to_owned()),
        CampaignFreshness::Stale => match row.stale_reason {
            Some(CampaignStaleReason::ToolchainChanged) => {
                ("rev-warn", "stale (toolchain changed)".to_owned())
            }
            Some(CampaignStaleReason::SpecChanged) | None => {
                ("rev-warn", "stale (spec changed)".to_owned())
            }
        },
        CampaignFreshness::Fresh => match row.receipt.as_ref().map(|r| &r.status) {
            Some(CampaignStatus::Clean) => ("rev-ok", "fresh · clean".to_owned()),
            Some(CampaignStatus::Findings { count }) => {
                ("rev-fail", format!("fresh · {count} finding(s)"))
            }
            Some(CampaignStatus::Inconclusive) | None => {
                ("rev-warn", "fresh · inconclusive".to_owned())
            }
        },
    }
}

fn render_campaigns_table(out: &mut String, rows: &[crate::lang::campaign::CampaignFreshnessRow]) {
    out.push_str("<table class=\"data-tbl\"><thead><tr><th>Campaign</th><th>Policy</th><th>Freshness</th><th>Last Run / Violations</th><th>Command</th></tr></thead><tbody>\n");
    for row in rows {
        let (badge_cls, badge_lbl) = campaign_status_badge(row);
        let (pol_cls, pol_lbl) = if !row.gated {
            ("rev-info", "ADVISORY")
        } else if row.holds {
            ("rev-ok", "GATED: PASS")
        } else {
            ("rev-fail", "GATED: FAIL")
        };
        let mut detail = row.receipt.as_ref().map_or_else(
            || format!("<span class=\"muted\">{}</span>", esc(&row.applicable_reason)),
            |r| {
                let norm = crate::lang::campaign::normalize_world1_digest(&r.spec_world1_digest);
                let short = &norm[..norm.len().min(12)];
                let mut d = format!(
                    "{} <span class=\"mono sm muted\">(world1 {short})</span>",
                    esc(&r.summary)
                );
                let preview_cls = match r.status {
                    crate::lang::campaign::CampaignStatus::Findings { .. } => "c-fail sm mono",
                    _ => "sm mono muted",
                };
                for item in &r.findings_preview {
                    let _ = write!(d, "<div class=\"{preview_cls}\">&bull; {}</div>", esc(item));
                }
                d
            },
        );
        for v in &row.violations {
            let _ = write!(detail, "<div class=\"c-fail sm\">{}</div>", esc(v));
        }
        let _ = writeln!(
            out,
            "  <tr><td><strong>{}</strong><div class=\"sm muted\">{}</div></td><td><span class=\"rev-tag {pol_cls}\">{pol_lbl}</span></td><td><span class=\"rev-tag {badge_cls}\">{}</span></td><td>{detail}</td><td><code>{}</code></td></tr>",
            esc(row.kind.label()),
            esc(&row.applicable_reason),
            esc(&badge_lbl),
            esc(&row.command_hint)
        );
    }
    out.push_str("</tbody></table>\n");
}

fn render_campaigns_strip(out: &mut String, report: &AuditReport) {
    if report.campaigns.is_empty() {
        return;
    }
    let parts: Vec<String> = report
        .campaigns
        .iter()
        .map(|row| {
            let (_, lbl) = campaign_status_badge(row);
            format!("{}: {lbl}", row.kind.as_str())
        })
        .collect();
    let tone = if report.campaigns.iter().any(|r| {
        (r.gated && !r.holds)
            || (r.freshness == crate::lang::campaign::CampaignFreshness::Fresh
                && matches!(
                    r.receipt.as_ref().map(|rc| &rc.status),
                    Some(
                        crate::lang::campaign::CampaignStatus::Findings { .. }
                            | crate::lang::campaign::CampaignStatus::Inconclusive
                    )
                ))
    }) {
        FoldTone::Warn
    } else if report.campaigns.iter().all(|r| {
        r.freshness == crate::lang::campaign::CampaignFreshness::Fresh
            && r.holds
            && matches!(
                r.receipt.as_ref().map(|rc| &rc.status),
                Some(crate::lang::campaign::CampaignStatus::Clean)
            )
    }) {
        FoldTone::Ok
    } else {
        FoldTone::Info
    };
    let mut tbl = String::new();
    render_campaigns_table(&mut tbl, &report.campaigns);
    render_fold_bar(
        out,
        tone,
        report.campaigns.len(),
        &format!("Exploratory Campaigns (CAS Freshness) · {}", esc(&parts.join(" · "))),
        &tbl,
    );
}

const fn gap_severity_meta(sev: GapSeverity) -> (&'static str, &'static str, &'static str) {
    match sev {
        GapSeverity::Soundness => ("soundness", "SOUNDNESS", "rev-fail"),
        GapSeverity::Gap => ("gap", "GAP", "rev-warn"),
        GapSeverity::Proof => ("proof", "PROOF", "rev-warn"),
        GapSeverity::Mutation => ("mutation", "MUTATION", "rev-warn"),
        GapSeverity::Coverage => ("coverage", "COVERAGE", "rev-info"),
        GapSeverity::Hygiene => ("hygiene", "HYGIENE", "muted"),
        GapSeverity::Review => ("review", "REVIEW", "rev-info"),
    }
}

fn anchor_exists_in_report(anchor: &str, report: &AuditReport) -> bool {
    match anchor {
        "sec-transforms" => report.transforms.is_some(),
        "sec-grammar-fuzz" => report.grammar_fuzz.is_some(),
        "sec-crash-dst" => report.crash_dst.is_some(),
        "sec-campaigns" => !report.campaigns.is_empty(),
        "sec-refinement-adequacy" => !report.refinement_adequacy.is_empty(),
        "sec-grammar-prod" => !report.coverage.grammar_productions.is_empty(),
        "sec-obligations" => !report.coverage.obligations.is_empty(),
        "sec-semantic-cov" => report.coverage.rich.is_some(),
        "sec-fmt" => report.fmt_completeness.is_some(),
        "sec-compiler-diag" => report
            .axes
            .iter()
            .any(|a| a.key == "compiler-diagnostics" && a.passed < a.total),
        "sec-properties" => !report.properties.is_empty(),
        "sec-cross-checks" => !report.checks.is_empty(),
        "sec-curated-mut" => report.curated_mutations.is_some(),
        "sec-lean-pkg" => report.proofs.lean_proof_package.is_some(),
        "sec-rules"
        | "sec-auto-mut"
        | "sec-spec-props"
        | "sec-z3-laws"
        | "sec-z3-overlaps"
        | "sec-z3-bounds"
        | "sec-lean-theorems"
        | "sec-grammars" => true,
        _ => false,
    }
}

fn worklist_jump_target(axis: &str, report: &AuditReport) -> Option<(&'static str, Option<&'static str>)> {
    let panel: &'static str = match axis {
        "transforms" | "grammar-gen-parity" | "crash-dst" | "campaigns" => "gaps",
        "review" => "review",
        "checks" | "canonical-legs" | "self-tests" => "all-cases",
        "rule-obligations"
        | "grammar-obligations"
        | "declared-obligations"
        | "semantic-depth-coverage"
        | "fmt-completeness"
        | "fmt-2d"
        | "fmt-lr"
        | "fmt-metamorphic"
        | "compiler-diagnostics" => "coverage",
        "mutations" | "curated-mutations" | "properties" | "cross-checks" => "mutations",
        a if a.starts_with("check:") => "mutations",
        "refinement-adequacy"
        | "spec-properties"
        | "z3-laws"
        | "z3-overlaps"
        | "z3-bounds"
        | "lean-proof-package"
        | "grammar-unambiguity" => "proofs",
        a if a.starts_with("lean-") => "proofs",
        a if a.starts_with("fmt:") => "all-cases",
        _ => return None,
    };
    let anchor = axis_anchor(axis).filter(|a| anchor_exists_in_report(a, report));
    if panel == "gaps" && anchor.is_none() {
        return None;
    }
    Some((panel, anchor))
}

#[expect(clippy::too_many_lines, reason = "renders prioritized gap worklist, transform invariants, and grammar parity details")]
fn render_worklist_panel(out: &mut String, report: &AuditReport) {
    const MAX_WORKLIST_ROWS: usize = 500;
    out.push_str("<section class=\"panel hidden\" id=\"panel-gaps\">\n");

    let mut sev_counts: BTreeMap<GapSeverity, usize> = BTreeMap::new();
    for g in &report.gaps {
        *sev_counts.entry(g.severity).or_default() += 1;
    }

    let _ = writeln!(
        out,
        "  <h2>Prioritized Actionable Worklist — {} gap{}</h2>",
        report.gaps.len(),
        if report.gaps.len() == 1 { "" } else { "s" }
    );
    if report.gaps.is_empty() {
        out.push_str("  <p class=\"empty-note\">No remaining gaps in this audit report.</p>\n");
    } else {
        out.push_str("  <div class=\"toolbar\">\n    <div class=\"group-chips\" id=\"gap-severities\">\n");
        let _ = writeln!(
            out,
            "      <button class=\"chip active\" data-sev=\"all\">All <span class=\"muted\">({})</span></button>",
            report.gaps.len()
        );
        for sev in [
            GapSeverity::Soundness,
            GapSeverity::Gap,
            GapSeverity::Proof,
            GapSeverity::Mutation,
            GapSeverity::Coverage,
            GapSeverity::Hygiene,
            GapSeverity::Review,
        ] {
            if let Some(&cnt) = sev_counts.get(&sev) {
                let (key, lbl, _) = gap_severity_meta(sev);
                let _ = writeln!(
                    out,
                    "      <button class=\"chip\" data-sev=\"{key}\">{lbl} <span class=\"muted\">({cnt})</span></button>"
                );
            }
        }
        out.push_str("    </div>\n    <div class=\"toolbar-actions\">\n");
        out.push_str("      <input class=\"search\" id=\"gap-search\" type=\"search\" placeholder=\"Filter axis, id, file, action...\" />\n");
        out.push_str("    </div>\n  </div>\n");

        if report.gaps.len() > MAX_WORKLIST_ROWS {
            let _ = writeln!(
                out,
                "  <p class=\"muted\">Showing the top {MAX_WORKLIST_ROWS} of {} gaps in severity/dominator order. Run <code>kayo hillclimb {} --next --json</code> for the full machine-readable worklist.</p>",
                report.gaps.len(),
                esc(&report.target)
            );
        }
        out.push_str("  <table class=\"data-tbl\" id=\"gap-tbl\"><thead><tr><th class=\"num\">#</th><th>Severity</th><th>Axis</th><th>Target</th><th>Summary &amp; Next Action</th></tr></thead><tbody>\n");
        for (idx, g) in report.gaps.iter().take(MAX_WORKLIST_ROWS).enumerate() {
            let (sev_key, sev_lbl, sev_cls) = gap_severity_meta(g.severity);
            let file_html = g
                .file
                .as_deref()
                .map_or_else(String::new, |f| format!("<div class=\"mono sm muted\">{}</div>", esc(f)));
            let (row_cls, jump_attrs) = match worklist_jump_target(&g.axis, report) {
                Some((panel, Some(anchor))) => (
                    "gap-row jumpable",
                    format!(" data-jump=\"{panel}\" data-anchor=\"{anchor}\""),
                ),
                Some((panel, None)) => ("gap-row jumpable", format!(" data-jump=\"{panel}\"")),
                None => ("gap-row", String::new()),
            };
            let _ = writeln!(
                out,
                "    <tr class=\"{row_cls}\" data-sev=\"{sev_key}\"{jump_attrs}><td class=\"num mono muted\">{}</td><td><span class=\"rev-tag {sev_cls}\">{sev_lbl}</span></td><td><code>{}</code></td><td><code>{}</code>{file_html}</td><td><div>{}</div><div class=\"sm muted\">&rarr; {}</div></td></tr>",
                idx + 1,
                esc(&g.axis),
                esc(&g.id),
                esc(&g.summary),
                esc(&g.action)
            );
        }
        out.push_str("  </tbody></table>\n");
    }

    // Digest & Blast-Radius Invariants (`report.transforms`)
    if let Some(tf) = &report.transforms {
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-transforms\">Digest &amp; Blast-Radius Invariants — {} / {} passed</h2>",
            tf.checks_passed, tf.checks_total
        );
        let _ = writeln!(
            out,
            "  <p class=\"muted\">World-1 declarations hashed: <strong>{}</strong> &middot; per-case <code>CaseDepSet</code> witnesses recorded: <strong>{}</strong></p>",
            tf.world1_decls_hashed, tf.case_depsets_recorded
        );
        if !tf.failures.is_empty() {
            let _ = writeln!(
                out,
                "  <div class=\"fail-box\"><div class=\"fail-hdr\">&#10007; Invariant Failures ({})</div><ul>",
                tf.failures.len()
            );
            for f in &tf.failures {
                let _ = writeln!(out, "    <li><code>{}</code></li>", esc(f));
            }
            out.push_str("  </ul></div>\n");
        }
    }

    // Grammar Cross-Leg Parity (`report.grammar_fuzz`)
    if let Some(gf) = &report.grammar_fuzz {
        let rate_str = gf
            .finished_rate()
            .map_or_else(|| "—".to_owned(), |r| format!("{:.1}%", r * 100.0));
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-grammar-fuzz\">Grammar Cross-Leg Parity — {} / {} passed ({} skipped · finished rate {rate_str})</h2>",
            gf.passed,
            gf.total_probes,
            gf.skipped_probes
        );
        if !gf.grammars_checked.is_empty() {
            let _ = writeln!(
                out,
                "  <p class=\"muted\">Grammars checked: <code>{}</code></p>",
                esc(&gf.grammars_checked.join(", "))
            );
        }
        if !gf.legs.is_empty() {
            out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Subject Leg</th><th class=\"num\">Attempted</th><th class=\"num\">Finished</th><th class=\"num\">Refused</th><th class=\"num\">Skipped</th><th class=\"num\">Unfinished</th></tr></thead><tbody>\n");
            for (leg, cnt) in &gf.legs {
                let unf_cls = if cnt.unfinished > 0 { "c-warn" } else { "muted" };
                let _ = writeln!(
                    out,
                    "    <tr><td><code>{}</code></td><td class=\"num mono\">{}</td><td class=\"num mono c-ok\">{}</td><td class=\"num mono\">{}</td><td class=\"num mono muted\">{}</td><td class=\"num mono {unf_cls}\">{}</td></tr>",
                    esc(leg),
                    cnt.attempted,
                    cnt.finished,
                    cnt.refused,
                    cnt.skipped,
                    cnt.unfinished
                );
            }
            out.push_str("  </tbody></table>\n");
        }
        if !gf.skipped.is_empty() {
            out.push_str("  <div class=\"warn-box\"><div class=\"warn-hdr\">&#9888; Ungraded Grammar / Leg Combinations</div><ul>\n");
            for s in &gf.skipped {
                let _ = writeln!(out, "    <li>{}</li>", esc(s));
            }
            out.push_str("  </ul></div>\n");
        }
        if !gf.failures.is_empty() {
            let _ = writeln!(
                out,
                "  <div class=\"fail-box\"><div class=\"fail-hdr\">&#10007; Grammar Parity Counterexamples ({})</div><ul>",
                gf.failures.len()
            );
            for f in &gf.failures {
                let _ = writeln!(out, "    <li><code>{}</code></li>", esc(f));
            }
            out.push_str("  </ul></div>\n");
        }
    }

    if let Some(cd) = &report.crash_dst {
        render_crash_dst(out, cd);
    }

    // Exploratory Campaigns CAS Freshness (`report.campaigns`)
    if !report.campaigns.is_empty() {
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-campaigns\">Exploratory Campaigns (CAS Freshness) — {} applicable</h2>",
            report.campaigns.len()
        );
        render_campaigns_table(out, &report.campaigns);
    }

    out.push_str("</section>\n");
}

fn render_crash_dst(out: &mut String, cd: &super::connected::CrashDstAuditSummary) {
    let status_cls = |status: &str| match status {
        "passed" => "c-ok",
        "failed" => "c-fail",
        _ => "c-warn",
    };
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-crash-dst\">Crash Refinement DST — <span class=\"{}\">{}</span> ({} / {} crash image(s) passed · {} undecided · {})</h2>",
        status_cls(&cd.status),
        esc(&cd.status),
        cd.passed_images,
        cd.images_checked,
        cd.undecided_images,
        esc(&cd.coverage)
    );
    out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Refinement</th><th>Status</th><th>Fault coverage</th><th class=\"num\">Schedules</th><th class=\"num\">Images passed</th><th class=\"num\">Undecided</th><th class=\"num\">Depth 1</th><th class=\"num\">Depth 2+</th></tr></thead><tbody>\n");
    for r in &cd.refinements {
        let _ = writeln!(
            out,
            "    <tr><td><code>{}</code> : <code>{}</code> =&gt; <code>{}</code></td><td class=\"{}\">{}</td><td>{}</td><td class=\"num mono\">{}</td><td class=\"num mono\">{} / {}</td><td class=\"num mono\">{}</td><td class=\"num mono\">{}</td><td class=\"num mono\">{}</td></tr>",
            esc(&r.refinement),
            esc(&r.impl_machine),
            esc(&r.spec_machine),
            status_cls(&r.status),
            esc(&r.status),
            esc(&r.coverage),
            r.traces_checked,
            r.passed_images,
            r.images_checked,
            r.undecided_images,
            r.depth1_images,
            r.depth2_images
        );
    }
    out.push_str("  </tbody></table>\n");
    if cd.failed_images > 0 {
        let _ = writeln!(
            out,
            "  <div class=\"fail-box\"><div class=\"fail-hdr\">&#10007; Failing Crash Images ({})</div><table class=\"data-tbl tbl-fail\"><thead><tr><th>Refinement</th><th class=\"num\">Depth</th><th>Crash after</th><th>Faults</th><th>Diagnosis</th><th>Observed</th></tr></thead><tbody>",
            cd.failed_images
        );
        for r in &cd.refinements {
            for f in &r.failures {
                let detail = if f.barriers.len() > 1 {
                    let mut list = format!("{} barriers, all required:<ol>", f.barriers.len());
                    for barrier in &f.barriers {
                        let _ = write!(list, "<li>{}</li>", esc(barrier));
                    }
                    list.push_str("</ol>");
                    list
                } else {
                    esc(&f.detail)
                };
                let _ = writeln!(
                    out,
                    "    <tr><td><code>{}</code></td><td class=\"num mono\">{}</td><td><code>{}</code> (step {})</td><td><code>{}</code></td><td><strong class=\"c-fail\">{}</strong>: {detail}</td><td>{}</td></tr>",
                    esc(&r.refinement),
                    f.depth,
                    esc(&f.crash_rule),
                    f.crash_step_index,
                    esc(&f.faults.join(", ")),
                    esc(&f.diagnosis),
                    esc(&f.observed_mismatch)
                );
            }
        }
        out.push_str("  </tbody></table></div>\n");
    }
    if cd.refinements.iter().any(|r| !r.notes.is_empty()) {
        out.push_str("  <div class=\"warn-box\"><div class=\"warn-hdr\">&#9888; Not Checked</div><ul>\n");
        for r in &cd.refinements {
            for n in &r.notes {
                let _ = writeln!(out, "    <li><code>{}</code>: {}</li>", esc(&r.refinement), esc(n));
            }
        }
        out.push_str("  </ul></div>\n");
    }
}

#[derive(Default)]
struct CaseStatusCounts {
    failed: usize,
    gaps: usize,
    waived: usize,
    holds: usize,
}

fn case_status_key(c: &CaseAuditEntry) -> &'static str {
    match c.determination_kind() {
        CaseKind::Failed | CaseKind::Incomplete | CaseKind::XPass => "fail",
        CaseKind::Gap => "gap",
        CaseKind::Waived => "waived",
        CaseKind::Holds | CaseKind::Skipped => "holds",
    }
}

fn case_status_counts(cases: &[CaseAuditEntry]) -> CaseStatusCounts {
    let mut out = CaseStatusCounts::default();
    for c in cases {
        match case_status_key(c) {
            "fail" => out.failed += 1,
            "gap" => out.gaps += 1,
            "waived" => out.waived += 1,
            _ => out.holds += 1,
        }
    }
    out
}

/// Summary row without source; the filter script searches its text.
fn render_case_row(out: &mut String, c: &CaseAuditEntry) {
    let (_, rev_lbl, rev_cls) = review_labels(c.review.status);
    let mut legs: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (name, cell) in &c.legs {
        if !matches!(
            cell.status,
            LegCellStatus::NotApplicable | LegCellStatus::NotRun
        ) {
            legs.entry(leg_status_label(cell.status).1)
                .or_default()
                .push(name);
        }
    }
    let legs: Vec<String> = legs
        .iter()
        .map(|(label, names)| format!("{}: {label}", esc(&names.join(", "))))
        .collect();
    let review = if c.review.status == CaseReviewStatus::NotTracked {
        String::new()
    } else {
        format!(
            "<span class=\"rev-tag {rev_cls}\">{rev_lbl}</span> <small>{}</small>",
            esc(&c.review.short_hash)
        )
    };
    let _ = writeln!(
        out,
        "<tr class=\"case-row\" data-group=\"{}\" data-status=\"{}\"{}><td><code>{}</code> <small>{}</small> {}</td><td{}><code>{}</code></td><td>{}</td><td>{review}</td></tr>",
        esc(&c.group_key),
        case_status_key(c),
        if needs_review(c) { " data-needs-review=\"1\"" } else { "" },
        esc(&c.id),
        esc(&c.path),
        clipped(&c.description),
        if c.parity_ok { "" } else { " class=\"c-fail\"" },
        clipped(&c.outcome_summary),
        legs.join("; ")
    );
}

const fn needs_review(c: &CaseAuditEntry) -> bool {
    matches!(
        c.review.status,
        CaseReviewStatus::New | CaseReviewStatus::Changed | CaseReviewStatus::StaleWaiver
    )
}

/// `(key, label, CSS class)` of a review status.
const fn review_labels(status: CaseReviewStatus) -> (&'static str, &'static str, &'static str) {
    match status {
        CaseReviewStatus::Approved => ("approved", "approved", "rev-ok"),
        CaseReviewStatus::FormattingOnly => ("format-only", "format-only", "rev-ok"),
        CaseReviewStatus::Waived => ("waived", "waived", "rev-warn"),
        CaseReviewStatus::Changed => ("changed", "changed", "rev-warn"),
        CaseReviewStatus::StaleWaiver => ("stale-waiver", "stale waiver", "rev-fail"),
        CaseReviewStatus::New => ("new", "new", "rev-info"),
        CaseReviewStatus::NotTracked => ("not-tracked", "not tracked", ""),
    }
}

/// `(CSS class, label)` of a leg status.
const fn leg_status_label(status: LegCellStatus) -> (&'static str, &'static str) {
    match status {
        LegCellStatus::Agree => ("leg-ok", "agree"),
        LegCellStatus::StaticRefusalAgree => ("leg-ok", "static refusal"),
        LegCellStatus::Gap => ("c-warn", "declared gap"),
        LegCellStatus::NotApplicable => ("muted", "n/a"),
        LegCellStatus::NotRun => ("leg-notrun", "NOT RUN"),
        LegCellStatus::Error => ("leg-fail", "error"),
        LegCellStatus::SoundnessFault => ("leg-fail", "soundness fault"),
        LegCellStatus::Disagree => ("leg-fail", "disagree"),
        LegCellStatus::Incomplete => ("c-warn", "incomplete"),
    }
}

#[expect(clippy::too_many_lines, reason = "renders single case card with inline diff, legs, dynamic rules, and review controls")]
fn render_case_card(out: &mut String, c: &CaseAuditEntry, serve_mode: bool) {
    let (rev_key, rev_lbl, rev_cls) = review_labels(c.review.status);
    let tracked = c.review.status != CaseReviewStatus::NotTracked;
    let delta_stat = match c.review.status {
        CaseReviewStatus::Changed | CaseReviewStatus::StaleWaiver => {
            format!(" +{}/-{}", c.review.added_lines, c.review.removed_lines)
        }
        CaseReviewStatus::FormattingOnly => {
            format!(" fmt +{}/-{}", c.review.added_lines, c.review.removed_lines)
        }
        CaseReviewStatus::New => format!(" +{}", c.review.added_lines),
        CaseReviewStatus::Approved
        | CaseReviewStatus::Waived
        | CaseReviewStatus::NotTracked => String::new(),
    };
    let has_diff = c.review.diff.as_deref().is_some_and(|d| !d.is_empty());
    let search_blob = format!(
        "{} {} {} {} {} {}",
        c.id, c.path, c.group_label, c.description, c.outcome_summary, c.review.short_hash
    )
    .to_lowercase();

    let _ = writeln!(
        out,
        "    <article class=\"card\" data-id=\"{}\" data-group=\"{}\" data-status=\"{}\" data-review=\"{rev_key}\" data-needs-review=\"{}\" data-search=\"{}\">",
        esc(&c.id),
        esc(&c.group_key),
        case_status_key(c),
        u8::from(needs_review(c)),
        esc(&search_blob)
    );
    out.push_str("      <div class=\"card-head\">\n        <div class=\"card-left\">\n");
    out.push_str("          <div class=\"card-title-row\">\n");
    let _ = writeln!(out, "            <span class=\"rev-tag {rev_cls}\">{rev_lbl}{delta_stat}</span>");
    let _ = writeln!(out, "            <h3>{}</h3>", esc(&c.id));
    if tracked {
        let _ = writeln!(
            out,
            "            <span class=\"mono muted sm\" title=\"BLAKE3: {}\">#{}</span>",
            esc(&c.review.blake3),
            esc(&c.review.short_hash)
        );
    }
    if let Some(commit) = &c.review.approved_commit {
        let _ = writeln!(
            out,
            "            <span class=\"mono muted sm\">vs {}</span>",
            esc(commit)
        );
    }
    out.push_str("          </div>\n");
    if !c.description.is_empty() {
        let _ = writeln!(out, "          <p class=\"card-desc\">{}</p>", esc(&c.description));
    }
    if let Some(reason) = &c.review.reason {
        let _ = writeln!(
            out,
            "          <p class=\"waiver-note\">Waiver/note: {}</p>",
            esc(reason)
        );
    }
    out.push_str("        </div>\n        <div class=\"card-right\">\n          <div class=\"btn-row\">\n");
    if has_diff {
        out.push_str("            <button class=\"btn toggle-view\" data-mode=\"diff\">Full source</button>\n");
    }
    let approve_lbl = if c.review.status == CaseReviewStatus::Approved {
        "Approved"
    } else if serve_mode {
        "Approve"
    } else {
        "Copy approve"
    };
    if tracked {
        let _ = writeln!(
            out,
            "            <button class=\"btn approve-btn {}\" data-id=\"{}\">{approve_lbl}</button>",
            if c.review.status == CaseReviewStatus::Approved { "is-approved" } else { "approve-all" },
            esc(&c.id)
        );
        let _ = writeln!(
            out,
            "            <button class=\"btn waive-btn\" data-id=\"{}\">Waive</button>",
            esc(&c.id)
        );
    }
    if matches!(c.review.status, CaseReviewStatus::Approved | CaseReviewStatus::Waived) {
        let _ = writeln!(
            out,
            "            <button class=\"btn revoke-btn\" data-id=\"{}\">Revoke</button>",
            esc(&c.id)
        );
    }
    out.push_str("          </div>\n        </div>\n      </div>\n");

    if let Some(diff_txt) = &c.review.diff
        && !diff_txt.is_empty()
    {
        let _ = writeln!(
            out,
            "      <pre class=\"code diff-view\"><code>{}</code></pre>",
            render_diff_html(diff_txt)
        );
    }
    let full_cls = if has_diff {
        "code full-view hidden"
    } else {
        "code full-view"
    };
    if tracked || !c.source.is_empty() {
        let _ = writeln!(
            out,
            "      <pre class=\"{full_cls}\"><code>{}</code></pre>",
            highlight_kayo(&c.source)
        );
    }

    if let Some(cell) = c.legs.get("object:z3") {
        let (class, label) = if cell.status == LegCellStatus::Agree {
            ("leg-ok", "OK")
        } else {
            ("leg-fail", "Mismatch")
        };
        let _ = writeln!(
            out,
            "<details><summary class=\"{class}\">Z3 · {label}</summary><pre>{} {}</pre></details>",
            esc(cell.detail.as_deref().unwrap_or_default()),
            esc(cell.output.as_deref().unwrap_or_default())
        );
    }
    // Concise factual footer: outcome · comparators · mutations · path
    let canonical = CompareLeg::CANONICAL.map(CompareLeg::as_str);
    let others = c
        .legs
        .keys()
        .map(String::as_str)
        .filter(|name| !canonical.contains(name) && *name != "object:z3");
    let leg_summary: Vec<String> = canonical
        .into_iter()
        .chain(others)
        .filter_map(|name| {
            let cell = c.legs.get(name)?;
            let (class, label) = leg_status_label(cell.status);
            let detail = cell
                .detail
                .as_deref()
                .map_or_else(String::new, |d| format!(" — {}", esc(d)));
            Some(format!(
                "<span class=\"tag {class}\">{}: {label}{detail}</span>",
                esc(name)
            ))
        })
        .collect();

    out.push_str("      <div class=\"card-foot\">\n");
    let _ = writeln!(
        out,
        "        <div><span class=\"muted\">Result:</span> <code class=\"{}\">{}</code></div>",
        if c.parity_ok { "" } else { "c-fail" },
        esc(&c.outcome_summary)
    );
    let _ = writeln!(
        out,
        "        <div class=\"foot-right\">{}</div>",
        leg_summary.join(" &middot; ")
    );
    if !c.rule_hits.is_empty() {
        let top: Vec<String> = c
            .rule_hits
            .iter()
            .take(12)
            .map(|(r, h)| format!("{r} ({h})"))
            .collect();
        let _ = writeln!(
            out,
            "        <div class=\"mono sm muted\" title=\"{}\">{} rule(s) hit</div>",
            esc(&top.join(", ")),
            c.rule_hits.len()
        );
    }
    if !c.mutants_killed.is_empty() || !c.mutants_survived.is_empty() {
        let mut mparts = Vec::new();
        if !c.mutants_killed.is_empty() {
            mparts.push(format!(
                "<span class=\"muted\" title=\"{}\">{} mutant(s) killed</span>",
                esc(&c.mutants_killed.join(", ")),
                c.mutants_killed.len()
            ));
        }
        for s in &c.mutants_survived {
            mparts.push(format!("<span class=\"c-warn\">survived: {}</span>", esc(s)));
        }
        let _ = writeln!(out, "        <div class=\"mono sm\">{}</div>", mparts.join(" &middot; "));
    }
    let _ = writeln!(
        out,
        "        <div class=\"mono sm muted\">{}</div>",
        esc(&c.path)
    );
    out.push_str("      </div>\n    </article>\n");
}

fn optional_code_cell(show: bool, val: &str) -> String {
    if show {
        format!("<td><code>{}</code></td>", esc(val))
    } else {
        String::new()
    }
}

#[derive(Clone, Copy)]
enum FoldTone {
    /// All items inside passed / were killed / were reached (subtle green check).
    Ok,
    /// Informational reference list (neutral, no pass/fail claim).
    Info,
    /// Advisory warning list (subtle amber indicator).
    Warn,
    /// Blocking failure list (subtle red indicator).
    Fail,
}

fn render_fold_bar(
    out: &mut String,
    tone: FoldTone,
    row_count: usize,
    summary_label: &str,
    table_html: &str,
) {
    render_fold_bar_with_id(out, None, tone, row_count, summary_label, table_html);
}

fn render_fold_bar_with_id(
    out: &mut String,
    id: Option<&str>,
    tone: FoldTone,
    row_count: usize,
    summary_label: &str,
    table_html: &str,
) {
    let (cls, icon) = match tone {
        FoldTone::Ok => ("fold-ok", "<span class=\"fold-ico c-ok\">&#10003;</span>"),
        FoldTone::Info => ("fold-info", ""),
        FoldTone::Warn => ("fold-warn", "<span class=\"fold-ico c-warn\">&#9888;</span>"),
        FoldTone::Fail => ("fold-fail", "<span class=\"fold-ico c-fail\">&#10005;</span>"),
    };
    let id_attr = id.map_or_else(String::new, |i| format!(" id=\"{i}\""));
    let hint = if row_count == 1 {
        "Show 1 row".to_owned()
    } else {
        format!("Show all {row_count} rows")
    };
    let _ = writeln!(
        out,
        "  <details class=\"fold-bar {cls}\"{id_attr}><summary>{icon}<span class=\"fold-title\">{summary_label}</span><span class=\"fold-hint\">{hint}</span></summary>\n{table_html}  </details>"
    );
}

fn render_corpus_minimization_section(
    out: &mut String,
    cm: &super::patterns::CorpusMinimizationSummary,
) {
    let _ = writeln!(
        out,
        "  <h2>Corpus Minimization &amp; Unique-Witness Attribution ({}/{} spanning cases)</h2>",
        cm.minimal_spanning_cases.len(),
        cm.total_holding_cases
    );
    let mut body = String::new();
    let _ = writeln!(
        body,
        "  <p class=\"muted\">Minimal greedy spanning subset: <strong>{}/{}</strong> holding cases cover all <strong>{}</strong> witnessed obligations ({} load-bearing unique-witness cases, {} subsumed / zero-marginal cases).</p>",
        cm.minimal_spanning_cases.len(),
        cm.total_holding_cases,
        cm.total_covered_obligations,
        cm.unique_witness_cases.len(),
        cm.zero_marginal_cases.len()
    );
    if !cm.unique_witness_cases.is_empty() {
        body.push_str(
            "  <table class=\"data-tbl\"><thead><tr><th>Load-Bearing Case</th><th class=\"num\">Unique Obligations</th><th>Sample Sole-Witnessed Obligations</th></tr></thead><tbody>\n",
        );
        for uw in cm.unique_witness_cases.iter().take(40) {
            let sample: Vec<&str> = uw
                .unique_obligations
                .iter()
                .take(4)
                .map(String::as_str)
                .collect();
            let suffix = if uw.unique_obligations.len() > 4 {
                format!(", … (+{})", uw.unique_obligations.len() - 4)
            } else {
                String::new()
            };
            let _ = writeln!(
                body,
                "    <tr><td><code>{}</code></td><td class=\"num mono\">{}</td><td><code>{}{}</code></td></tr>",
                esc(&uw.case_id),
                uw.unique_obligations.len(),
                esc(&sample.join(", ")),
                esc(&suffix)
            );
        }
        body.push_str("  </tbody></table>\n");
    }
    if !cm.zero_marginal_cases.is_empty() {
        let preview: Vec<&str> = cm
            .zero_marginal_cases
            .iter()
            .take(30)
            .map(String::as_str)
            .collect();
        let suffix = if cm.zero_marginal_cases.len() > 30 {
            format!(", … (+{} more)", cm.zero_marginal_cases.len() - 30)
        } else {
            String::new()
        };
        let _ = writeln!(
            body,
            "  <p class=\"muted\">Subsumed (0-marginal) cases: <code>{}{}</code></p>",
            esc(&preview.join(", ")),
            esc(&suffix)
        );
    }
    render_fold_bar(
        out,
        FoldTone::Info,
        cm.minimal_spanning_cases.len(),
        &format!(
            "Corpus Minimization: {}/{} spanning cases | {} unique-witness | {} zero-marginal",
            cm.minimal_spanning_cases.len(),
            cm.total_holding_cases,
            cm.unique_witness_cases.len(),
            cm.zero_marginal_cases.len()
        ),
        &body,
    );
}

#[expect(clippy::too_many_lines, reason = "renders uncovered semantic obligations and hit breakdown")]
fn render_rich_coverage_section(
    out: &mut String,
    rich: &crate::lang::coverage::RichCaseCoverage,
    uncovered: &[String],
    proved_dead: &[String],
) {
    let mut fn_branches = 0usize;
    let mut rule_branches = 0usize;
    let mut prim_ok = 0usize;
    let mut prim_trap = 0usize;
    for k in rich.branch_hits.keys() {
        if k.starts_with("fn_if::") || k.starts_with("fn_arm::") {
            fn_branches += 1;
        } else if k.starts_with("if::rule::") || k.starts_with("arm::rule::") {
            rule_branches += 1;
        } else if k.starts_with("prim::") && k.ends_with("::ok") {
            prim_ok += 1;
        } else if k.starts_with("prim::") && k.ends_with("::trap") {
            prim_trap += 1;
        }
    }
    let rows: [(&str, usize, &str); 14] = [
        ("World-1 functions", rich.fn_hits.len(), "distinct functions executed"),
        ("Function branches (fn_if / fn_arm)", fn_branches, "intra-function branch sites hit"),
        ("Rule-body branches (if::rule / arm::rule)", rule_branches, "rule-body branch sites hit"),
        ("Guarded primitive outcomes (prim::..::ok)", prim_ok, "guarded primitives completing cleanly"),
        ("Guarded primitive traps (prim::..::trap)", prim_trap, "guarded primitive boundary/trap outcomes hit"),
        ("Effect operations", rich.effect_op_hits.len(), "distinct effect ops invoked"),
        ("Pool & bits! patterns", rich.pool_hits.len() + rich.bits_hits.len(), "pool cardinality and bits! arms hit"),
        ("Depth-2 rule windows", rich.rule_windows_hit.len(), "consecutive Machine::r1->r2 transitions"),
        ("Depth-2 call edges", rich.call_edges_hit.len(), "World-1 caller->callee edges"),
        ("Depth-2 effect edges", rich.effect_edges_hit.len(), "rule->effect-op invocation edges"),
        ("Depth-2 syntax paths", rich.syntax_paths_hit.len(), "grammar parent->child nesting pairs"),
        ("Slot-aware syntax pairs", rich.syntax_slots_hit.len(), "parent#slot->child Tribble pairs"),
        ("Grammar & lexer negatives", rich.grammar_negatives_hit.len() + rich.lexer_boundaries_hit.len(), "LR non-assoc/error, lex_prefix, and DFA boundaries"),
        ("Guard MC/DC vectors", rich.guard_mcdc_vectors.len(), "guards with recorded predicate evaluation vectors"),
    ];
    let active_rows: Vec<_> = rows.into_iter().filter(|(_, n, _)| *n > 0).collect();
    if active_rows.is_empty() && uncovered.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-semantic-cov\">Semantic Depth, Branch &amp; Primitive Coverage{}</h2>",
        if uncovered.is_empty() {
            String::new()
        } else {
            format!(" · <span class=\"c-warn\">{} uncovered</span>", uncovered.len())
        }
    );
    if !uncovered.is_empty() {
        let mut by_cat: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for id in uncovered {
            let cat = id.split("::").next().unwrap_or("other");
            by_cat.entry(cat).or_default().push(id.as_str());
        }
        let mut utbl = String::from(
            "  <table class=\"data-tbl tbl-warn\"><thead><tr><th>Category</th><th class=\"num\">Uncovered</th><th>Sample Uncovered Obligation IDs</th></tr></thead><tbody>\n",
        );
        for (cat, ids) in &by_cat {
            let sample: Vec<&str> = ids.iter().copied().take(8).collect();
            let suffix = if ids.len() > 8 {
                format!(", … (+{} more)", ids.len() - 8)
            } else {
                String::new()
            };
            let _ = writeln!(
                utbl,
                "    <tr><td><code>{}</code></td><td class=\"num mono c-warn\">{}</td><td><code>{}{}</code></td></tr>",
                esc(cat),
                ids.len(),
                esc(&sample.join(", ")),
                esc(&suffix)
            );
        }
        utbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Warn,
            uncovered.len(),
            &format!(
                "Uncovered Semantic Obligations ({} across {} categories)",
                uncovered.len(),
                by_cat.len()
            ),
            &utbl,
        );
    }
    if !proved_dead.is_empty() {
        let mut dtbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Branch ID</th><th>Evidence</th></tr></thead><tbody>\n",
        );
        for bid in proved_dead {
            let _ = writeln!(
                dtbl,
                "    <tr><td><code>{}</code></td><td class=\"mono c-ok\">proved unreachable (Z3 unsat)</td></tr>",
                esc(bid)
            );
        }
        dtbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Ok,
            proved_dead.len(),
            &format!("Proved-Dead Branches [Z3 unsat] ({})", proved_dead.len()),
            &dtbl,
        );
    }
    if !active_rows.is_empty() {
        let mut tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Semantic Dimension</th><th class=\"num\">Distinct Hit</th><th>Notes</th></tr></thead><tbody>\n",
        );
        for (label, count, note) in &active_rows {
            let _ = writeln!(
                tbl,
                "    <tr><td>{}</td><td class=\"num mono c-ok\">{}</td><td class=\"muted\">{}</td></tr>",
                esc(label),
                count,
                esc(note)
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Info,
            active_rows.len(),
            &format!(
                "Semantic Coverage Breakdown ({} active dimensions · {} branch/prim sites · {} call edges)",
                active_rows.len(),
                rich.branch_hits.len(),
                rich.call_edges_hit.len()
            ),
            &tbl,
        );
    }
}

#[expect(clippy::too_many_lines, reason = "renders all 10 formatter axes with failure and inconclusive boxes")]
fn render_fmt_completeness_section(out: &mut String, fc: &super::FmtCompletenessSummary) {
    let meta_details: Vec<String> = fc
        .metamorphic_failures
        .iter()
        .chain(&fc.metamorphic_inconclusive)
        .cloned()
        .collect();
    let rows: [(&str, usize, usize, &[String]); 10] = [
        ("Axis 1 · Constructs / Productions", fc.constructs_hit, fc.constructs_total, &fc.missing_constructs),
        ("Axis 2 · Layout Slots / Directives", fc.slots_hit, fc.slots_total, &fc.missing_slots),
        ("Axis 3 · Token-Boundary Spacing Pairs", fc.pairs_hit, fc.pairs_total, &fc.missing_pairs),
        ("Axis 4 · Two-Sided Lint Checks", fc.lint_checks_passed, fc.lint_checks_total, &fc.missing_lint_checks),
        ("Axis 5 · Formatter Mutant Kills", fc.mutants_killed, fc.mutants_total, &fc.survived_mutants),
        ("Axis 6 · Trivia Shapes", fc.trivia_shapes_hit, fc.trivia_shapes_total, &fc.missing_trivia_shapes),
        ("Axis 7 · Directive × Trivia 2D Cells", fc.directive_trivia_hit, fc.directive_trivia_total, &fc.missing_directive_trivia),
        ("Axis 8 · Resolved LR(1) Conflicts", fc.lr_conflicts_hit, fc.lr_conflicts_total, &fc.missing_lr_conflicts),
        ("Axis 9 · Formable Merge Hazards", fc.merge_hazards_hit, fc.merge_hazards_total, &fc.missing_merge_hazards),
        ("Axis 10 · Universal Metamorphic Operators", fc.metamorphic_passed, fc.metamorphic_total, &meta_details),
    ];
    if rows.iter().all(|(_, _, total, _)| *total == 0) {
        return;
    }
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-fmt\">Formatter &amp; Grammar Completeness ({}) — {} dirty-to-clean case{}</h2>",
        esc(&fc.mode),
        fc.dirty_transform_cases,
        if fc.dirty_transform_cases == 1 { "" } else { "s" }
    );
    if !fc.metamorphic_failures.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"fail-box\"><div class=\"fail-hdr\">&#10007; Failing Metamorphic Formatter Operators ({})</div><ul>",
            fc.metamorphic_failures.len()
        );
        for fail in &fc.metamorphic_failures {
            let _ = writeln!(out, "    <li><code>{}</code></li>", esc(fail));
        }
        out.push_str("  </ul></div>\n");
    }
    if !fc.metamorphic_inconclusive.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\"><div class=\"warn-hdr\">&#9888; Inconclusive Metamorphic Formatter Operators — 0 Probes ({})</div><ul>",
            fc.metamorphic_inconclusive.len()
        );
        for inc in &fc.metamorphic_inconclusive {
            let _ = writeln!(out, "    <li><code>{}</code></li>", esc(inc));
        }
        out.push_str("  </ul></div>\n");
    }
    out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Dimension</th><th class=\"num\">Hit</th><th class=\"num\">Total</th><th>Status</th><th>Missing / Surviving Items</th></tr></thead><tbody>\n");
    for (idx, (label, hit, total, missing)) in rows.iter().enumerate() {
        if *total == 0 {
            continue;
        }
        let is_metamorphic = idx == 9;
        let has_meta_fail = is_metamorphic && !fc.metamorphic_failures.is_empty();
        let cls = if *hit >= *total {
            "c-ok"
        } else if has_meta_fail {
            "c-fail"
        } else {
            "c-warn"
        };
        let status = if *hit >= *total {
            "complete"
        } else if has_meta_fail {
            "failed"
        } else if is_metamorphic {
            "inconclusive"
        } else {
            "gaps remaining"
        };
        let detail = if missing.is_empty() {
            "<span class=\"muted\">—</span>".to_owned()
        } else {
            let shown: Vec<&str> = missing.iter().take(6).map(String::as_str).collect();
            let suffix = if missing.len() > 6 {
                format!(", … (+{} more)", missing.len() - 6)
            } else {
                String::new()
            };
            format!("<code>{}{}</code>", esc(&shown.join(", ")), esc(&suffix))
        };
        let _ = writeln!(
            out,
            "    <tr><td>{}</td><td class=\"num mono {cls}\">{hit}</td><td class=\"num mono\">{total}</td><td class=\"mono nowrap {cls}\">{status}</td><td>{detail}</td></tr>",
            esc(label)
        );
    }
    out.push_str("  </tbody></table>\n");
    if !fc.lr_conflict_skeletons.is_empty() {
        let mut skel_tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Uncovered LR(1) Conflict</th><th>Minimal BFS Token Skeleton</th></tr></thead><tbody>\n",
        );
        for (k, skel) in fc.lr_conflict_skeletons.iter().take(25) {
            let _ = writeln!(
                skel_tbl,
                "    <tr><td><code>{}</code></td><td><code>{}</code></td></tr>",
                esc(k),
                esc(skel)
            );
        }
        skel_tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Warn,
            fc.lr_conflict_skeletons.len(),
            &format!(
                "Synthesized LALR(1) Conflict Token Skeletons ({} shown)",
                fc.lr_conflict_skeletons.len().min(25)
            ),
            &skel_tbl,
        );
    }
}

fn render_prune_section(out: &mut String, prune: &super::CorpusPruneReport) {
    let _ = writeln!(
        out,
        "  <h2>Domain-Scoped Corpus Pruning (domain: <code>{}</code>) — {} zero-marginal candidate{}</h2>",
        esc(&prune.domain),
        prune.zero_marginal_cases.len(),
        if prune.zero_marginal_cases.len() == 1 { "" } else { "s" }
    );
    let _ = writeln!(
        out,
        "  <p class=\"muted\">Spanning subset: <strong>{}/{}</strong> holding cases covering <strong>{}</strong> obligations ({} outside coverage domain).</p>",
        prune.minimal_spanning_cases.len(),
        prune.total_holding_cases,
        prune.total_covered_obligations,
        prune.outside_coverage
    );
    if !prune.uncollected_evidence.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\"><div class=\"warn-hdr\">&#9888; Uncollected Evidence Caveat</div><p style=\"padding:8px 12px;margin:0\">Zero-marginal candidates may still witness: <code>{}</code></p></div>",
            esc(&prune.uncollected_evidence.join(", "))
        );
    }
    if !prune.zero_marginal_cases.is_empty() {
        let mut tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Candidate Case</th><th>Path</th><th>Corpus</th></tr></thead><tbody>\n",
        );
        for cand in prune.zero_marginal_cases.iter().take(100) {
            let _ = writeln!(
                tbl,
                "    <tr><td><code>{}</code></td><td class=\"mono sm muted\">{}</td><td><code>{}</code></td></tr>",
                esc(&cand.case_id),
                esc(&cand.path),
                esc(cand.corpus.as_deref().unwrap_or("explicit"))
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Info,
            prune.zero_marginal_cases.len(),
            &format!("Zero-Marginal Pruning Candidates ({})", prune.zero_marginal_cases.len()),
            &tbl,
        );
    }
}

#[expect(clippy::too_many_lines, reason = "renders coverage panel with uniform deficit-first and collapsible passing tables")]
fn render_coverage_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-coverage\">\n");

    // 1. Dynamic Rule & Step Obligations (0-hit warnings FIRST!)
    let show_scope = report.mode == "kayo-corpus";
    let dead: Vec<_> = report.coverage.rules.iter().filter(|r| r.hits == 0).collect();
    let hit: Vec<_> = report.coverage.rules.iter().filter(|r| r.hits > 0).collect();
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-rules\">Rule &amp; Step Obligations — {} / {} reached{}</h2>",
        hit.len(),
        report.coverage.rules.len(),
        if dead.is_empty() {
            String::new()
        } else {
            format!(" · <span class=\"c-warn\">{} unreached</span>", dead.len())
        }
    );
    if dead.is_empty() {
        out.push_str("  <p class=\"muted\">All tracked rule and function obligations were dynamically reached (0 unreached).</p>\n");
    } else {
        let scope_hdr = if show_scope { "<th>Scope</th>" } else { "" };
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Unreached (0-Hit) Rule &amp; Step Obligations <span class=\"mono sm\">({} warning{})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead><tr>{scope_hdr}<th>Obligation</th><th>Status</th><th class=\"num\">Hits</th></tr></thead><tbody>",
            dead.len(),
            if dead.len() == 1 { "" } else { "s" }
        );
        for r in &dead {
            let cell = optional_code_cell(show_scope, &r.scope);
            let _ = writeln!(
                out,
                "      <tr>{cell}<td><code>{}</code></td><td class=\"mono c-warn\">unreached</td><td class=\"num mono c-warn\">0</td></tr>",
                esc(&r.rule)
            );
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !hit.is_empty() {
        let scope_hdr = if show_scope { "<th>Scope</th>" } else { "" };
        let mut tbl = format!(
            "  <table class=\"data-tbl\"><thead><tr>{scope_hdr}<th>Rule / Step</th><th class=\"num\">Hits</th></tr></thead><tbody>\n"
        );
        for r in &hit {
            let cell = optional_code_cell(show_scope, &r.scope);
            let _ = writeln!(
                tbl,
                "    <tr>{cell}<td><code>{}</code></td><td class=\"num mono\">{}</td></tr>",
                esc(&r.rule),
                r.hits
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Ok,
            hit.len(),
            &format!("Executed Rules &amp; Steps ({} reached)", hit.len()),
            &tbl,
        );
    }

    // 1b. Per-Production Grammar Coverage (0-hit warnings FIRST!)
    if !report.coverage.grammar_productions.is_empty() {
        let g_dead: Vec<_> = report
            .coverage
            .grammar_productions
            .iter()
            .filter(|r| r.hits == 0)
            .collect();
        let g_hit: Vec<_> = report
            .coverage
            .grammar_productions
            .iter()
            .filter(|r| r.hits > 0)
            .collect();
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-grammar-prod\">Grammar Productions — {} / {} reached{}</h2>",
            g_hit.len(),
            report.coverage.grammar_productions.len(),
            if g_dead.is_empty() {
                String::new()
            } else {
                format!(" · <span class=\"c-warn\">{} unreached</span>", g_dead.len())
            }
        );
        if g_dead.is_empty() {
            out.push_str("  <p class=\"muted\">All declared grammar productions were dynamically reduced by the corpus (0 unreached).</p>\n");
        } else {
            let scope_hdr = if show_scope { "<th>Scope</th>" } else { "" };
            let _ = writeln!(
                out,
                "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Unreached (0-Hit) Grammar Productions <span class=\"mono sm\">({} warning{})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead><tr>{scope_hdr}<th>Production</th><th>Status</th><th class=\"num\">Hits</th></tr></thead><tbody>",
                g_dead.len(),
                if g_dead.len() == 1 { "" } else { "s" }
            );
            for r in &g_dead {
                let cell = optional_code_cell(show_scope, &r.scope);
                let _ = writeln!(
                    out,
                    "      <tr>{cell}<td><code>{}</code></td><td class=\"mono c-warn\">unreached</td><td class=\"num mono c-warn\">0</td></tr>",
                    esc(&r.rule)
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !g_hit.is_empty() {
            let scope_hdr = if show_scope { "<th>Scope</th>" } else { "" };
            let mut tbl = format!(
                "  <table class=\"data-tbl\"><thead><tr>{scope_hdr}<th>Production</th><th class=\"num\">Hits</th></tr></thead><tbody>\n"
            );
            for r in &g_hit {
                let cell = optional_code_cell(show_scope, &r.scope);
                let _ = writeln!(
                    tbl,
                    "    <tr>{cell}<td><code>{}</code></td><td class=\"num mono\">{}</td></tr>",
                    esc(&r.rule),
                    r.hits
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                g_hit.len(),
                &format!("Executed Grammar Productions ({} reached)", g_hit.len()),
                &tbl,
            );
        }
    }

    // 2. Declared Obligations (`FLOW.toml`) — unreached first (fail box), reached folded if > FOLD_THRESHOLD
    if !report.coverage.obligations.is_empty() {
        let mut unreached: Vec<_> = report
            .coverage
            .obligations
            .iter()
            .filter(|o| !o.reached)
            .collect();
        let mut reached: Vec<_> = report
            .coverage
            .obligations
            .iter()
            .filter(|o| o.reached)
            .collect();
        unreached.sort_by_key(|o| (o.category.as_str(), o.id.as_str()));
        reached.sort_by_key(|o| (o.category.as_str(), o.id.as_str()));
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-obligations\">Declared Obligations (hillclimb.toml) — {} / {} reached</h2>",
            reached.len(),
            report.coverage.obligations.len()
        );
        let format_ob_desc = |o: &super::ObligationRow| {
            let mut s = esc(&o.description);
            if let Some(fb) = &o.found_by {
                let _ = write!(s, " <span class=\"tag sm\">found by {}</span>", esc(fb));
            }
            if let Some(rat) = &o.rationale {
                let _ = write!(s, "<div class=\"sm muted\">{}</div>", esc(rat));
            }
            s
        };
        if !unreached.is_empty() {
            let _ = writeln!(
                out,
                "  <div class=\"fail-box\">\n    <div class=\"fail-hdr\">&#10007; Unreached Declared Obligations <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-fail\"><thead><tr><th>Category</th><th>Obligation</th><th>Description</th><th>Status</th><th>Missing</th></tr></thead><tbody>",
                unreached.len()
            );
            for o in &unreached {
                let _ = writeln!(
                    out,
                    "      <tr><td>{}</td><td><code>{}</code></td><td>{}</td><td class=\"c-fail mono\">unreached</td><td><code>{}</code></td></tr>",
                    esc(&o.category),
                    esc(&o.id),
                    format_ob_desc(o),
                    esc(&o.missing.join(", "))
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !reached.is_empty() {
            let mut tbl = String::from(
                "  <table class=\"data-tbl\"><thead><tr><th>Category</th><th>Obligation</th><th>Description</th><th>Status</th><th>Witness</th></tr></thead><tbody>\n",
            );
            for o in &reached {
                let _ = writeln!(
                    tbl,
                    "    <tr><td>{}</td><td><code>{}</code></td><td>{}</td><td class=\"c-ok mono\">reached</td><td><code>{}</code></td></tr>",
                    esc(&o.category),
                    esc(&o.id),
                    format_ob_desc(o),
                    esc(&o.matched.join(", "))
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                reached.len(),
                &format!("Reached Declared Obligations ({} passing)", reached.len()),
                &tbl,
            );
        }
    }

    // 2a. Semantic Depth, Rule-Body & Primitive Branch Coverage (`RichCaseCoverage`)
    if let Some(rich) = report.coverage.rich.as_deref() {
        render_rich_coverage_section(
            out,
            rich,
            &report.coverage.uncovered_semantic,
            &report.coverage.proved_dead_branches,
        );
    }

    // 2b. Complete 10-Axis Formatter & Grammar Completeness + LALR(1) Conflict Skeletons
    if let Some(fc) = &report.fmt_completeness {
        render_fmt_completeness_section(out, fc);
    }

    // 2b2. Compiler Diagnostics Catalog (`DIAGNOSTIC_CATALOG` gaps when enabled)
    if report.axes.iter().any(|a| a.key == "compiler-diagnostics") {
        let missing_codes: Vec<&'static str> = crate::lang::diagnostics::static_refusal_codes()
            .filter(|code| {
                report
                    .coverage
                    .static_refusal_codes
                    .get(*code)
                    .or_else(|| report.coverage.runtime_refusal_codes.get(*code))
                    .is_none_or(Vec::is_empty)
            })
            .collect();
        if !missing_codes.is_empty() {
            let _ = writeln!(
                out,
                "  <div id=\"sec-compiler-diag\" class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Unexercised Compiler Diagnostics ({})</div>\n    <p style=\"padding:8px 12px;margin:0\"><code>{}</code></p>\n  </div>",
                missing_codes.len(),
                esc(&missing_codes.join(", "))
            );
        }
    }

    // 2c. `Obligation × Leg` Differential Blind Spots
    if !report.coverage.obligation_leg_blind_spots.is_empty() {
        let spots = &report.coverage.obligation_leg_blind_spots;
        let _ = writeln!(
            out,
            "  <h2>Differential Coverage Blind Spots (Obligation × Leg) — {}</h2>",
            spots.len()
        );
        let mut tbl = String::from(
            "  <table class=\"data-tbl tbl-warn\"><thead><tr><th>Obligation</th><th>Uncovered Leg(s)</th><th>Reference Witness Cases</th></tr></thead><tbody>\n",
        );
        for s in spots.iter().take(50) {
            let _ = writeln!(
                tbl,
                "    <tr><td><code>{}</code></td><td class=\"mono c-warn\">{}</td><td><code>{}</code></td></tr>",
                esc(&s.obligation_id),
                esc(&s.uncovered_legs.join(", ")),
                esc(&s.witness_cases.join(", "))
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Warn,
            spots.len(),
            &format!("Differential Leg Blind Spots ({} obligations)", spots.len()),
            &tbl,
        );
    }

    // 2d. Zero-Cost Corpus Minimization & Unique-Witness Attribution
    if let Some(cm) = &report.coverage.corpus_minimization
        && cm.total_holding_cases > 0
        && cm.total_covered_obligations > 0
    {
        render_corpus_minimization_section(out, cm);
    }

    // 2e. Domain-Scoped Corpus Pruning Report (`--prune`)
    if let Some(prune) = &report.prune {
        render_prune_section(out, prune);
    }

    // 3. Observed Static & Runtime Refusal Codes (informational inventory)
    if !report.coverage.static_refusal_codes.is_empty() {
        let n = report.coverage.static_refusal_codes.len();
        let _ = writeln!(out, "  <h2>Observed Static Refusal Codes ({n})</h2>");
        let mut tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Refusal Code</th><th class=\"num\">Cases</th><th>Corpus Entries</th></tr></thead><tbody>\n",
        );
        for (code, list) in &report.coverage.static_refusal_codes {
            let _ = writeln!(
                tbl,
                "    <tr><td><code>{}</code></td><td class=\"num mono\">{}</td><td><code>{}</code></td></tr>",
                esc(code),
                list.len(),
                esc(&list.join(", "))
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Info,
            n,
            &format!("Observed Static Refusal Codes ({n} distinct codes)"),
            &tbl,
        );
    }
    if !report.coverage.runtime_refusal_codes.is_empty() {
        let n = report.coverage.runtime_refusal_codes.len();
        let _ = writeln!(out, "  <h2>Observed Runtime Refusal Codes ({n})</h2>");
        let mut tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Refusal Code</th><th class=\"num\">Cases</th><th>Corpus Entries</th></tr></thead><tbody>\n",
        );
        for (code, list) in &report.coverage.runtime_refusal_codes {
            let _ = writeln!(
                tbl,
                "    <tr><td><code>{}</code></td><td class=\"num mono\">{}</td><td><code>{}</code></td></tr>",
                esc(code),
                list.len(),
                esc(&list.join(", "))
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Info,
            n,
            &format!("Observed Runtime Refusal Codes ({n} distinct codes)"),
            &tbl,
        );
    }
    out.push_str("</section>\n");
}

fn parse_auto_mutant_tag(raw_mutant: &str) -> (String, String, String) {
    let (target, op) = match raw_mutant.rsplit_once('.') {
        Some((t, o)) => (t.replace('.', "::"), o.to_owned()),
        None => ("spec".to_owned(), raw_mutant.to_owned()),
    };
    let clean = op
        .split_once('#')
        .map_or(op.as_str(), |(base, _)| base)
        .split_once('[')
        .map_or(op.as_str(), |(base, _)| base);
    let clean = clean.split_once('#').map_or(clean, |(base, _)| base);
    let desc = match clean {
        "flip-bool" => "Flip Bool literal (true <-> false)".to_owned(),
        "swap-if" => "Swap if / else branches".to_owned(),
        "swap-state-if" => "Swap conditional machine state transition".to_owned(),
        "drop-requires" => "Drop `requires` precondition/guard".to_owned(),
        "flip-add" | "add-to-sub" | "binop-Add-to-Sub" => "Replace `+` with `-`".to_owned(),
        "flip-sub" | "sub-to-add" | "binop-Sub-to-Add" => "Replace `-` with `+`".to_owned(),
        "flip-mul" | "mul-to-add" | "binop-Mul-to-Add" => "Replace `*` with `+`".to_owned(),
        "flip-eq" | "eq-to-ne" | "binop-Eq-to-Ne" => "Invert `==` to `!=`".to_owned(),
        "flip-ne" | "ne-to-eq" | "binop-Ne-to-Eq" => "Invert `!=` to `==`".to_owned(),
        "flip-lt" | "lt-to-le" | "binop-Lt-to-Le" => "Weaken `<` to `<=`".to_owned(),
        "binop-Lt-to-Gt" => "Flip `<` to `>`".to_owned(),
        "flip-le" | "le-to-lt" | "binop-Le-to-Lt" => "Strengthen `<=` to `<`".to_owned(),
        "flip-gt" | "gt-to-ge" | "binop-Gt-to-Ge" => "Weaken `>` to `>=`".to_owned(),
        "binop-Gt-to-Lt" => "Flip `>` to `<`".to_owned(),
        "flip-ge" | "ge-to-gt" | "binop-Ge-to-Gt" => "Strengthen `>=` to `>`".to_owned(),
        "flip-and" | "and-to-or" | "binop-And-to-Or" => "Replace `&&` with `||`".to_owned(),
        "flip-or" | "or-to-and" | "binop-Or-to-And" => "Replace `||` with `&&`".to_owned(),
        "drop-rule" => "Remove a machine rule".to_owned(),
        "drop-step" => "Remove a compose step".to_owned(),
        s if s.starts_with("drop-requires-") => "Drop `requires` precondition/guard".to_owned(),
        s if s.starts_with("binop-") => {
            if let Some((lhs, rhs)) = s.trim_start_matches("binop-").split_once("-to-") {
                format!("Replace binary operator `{lhs}` with `{rhs}`")
            } else {
                "Mutate binary operator".to_owned()
            }
        }
        s if s.starts_with("prec-swap-") => "Swap grammar operator precedence".to_owned(),
        s if s.starts_with("assoc-flip-") => "Flip grammar operator associativity".to_owned(),
        s if s.starts_with("drop-rule-") => "Drop grammar production rule".to_owned(),
        _ if raw_mutant.starts_with("grammar.") => "Mutate grammar rule or token item".to_owned(),
        _ => "Automatic surface-AST / Core-IR mutation".to_owned(),
    };
    (target, op, desc)
}

#[expect(
    clippy::too_many_lines,
    reason = "renders failing, waived, and holding cross-projection check tables"
)]
fn render_cross_checks_section(out: &mut String, report: &AuditReport) {
    if report.checks.is_empty() {
        return;
    }
    let failing_checks: Vec<_> = report.checks.iter().filter(|c| !c.is_clean()).collect();
    let waived_checks: Vec<_> = report
        .checks
        .iter()
        .filter(|c| c.waived && c.soundness_faults == 0)
        .collect();
    let holding_checks: Vec<_> = report
        .checks
        .iter()
        .filter(|c| c.is_clean() && !c.waived)
        .collect();
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-cross-checks\">Cross-Projection Checks (hillclimb.toml) — {} / {} holds{}</h2>",
        holding_checks.len(),
        report.checks.len(),
        if waived_checks.is_empty() {
            String::new()
        } else {
            format!(" · {} waived", waived_checks.len())
        }
    );
    let format_tally = |c: &crate::lang::flow::CrossProjectionCheckResult| {
        let mut parts = vec![format!("{}/{} holds", c.holds, c.total)];
        if c.does_not_hold > 0 {
            parts.push(format!("{} fail", c.does_not_hold));
        }
        if c.inconclusive > 0 {
            parts.push(format!("{} inconclusive", c.inconclusive));
        }
        if c.soundness_faults > 0 {
            parts.push(format!("{} soundness fault", c.soundness_faults));
        }
        if c.gaps > 0 {
            parts.push(format!("{} gaps", c.gaps));
        }
        if c.case_waived > 0 {
            parts.push(format!("{} case-waived", c.case_waived));
        }
        if c.skipped > 0 {
            parts.push(format!("{} skipped", c.skipped));
        }
        parts.join(" · ")
    };
    let format_witnesses = |c: &crate::lang::flow::CrossProjectionCheckResult| {
        let mut items: Vec<String> = c
            .witnesses
            .iter()
            .take(10)
            .map(|w| format!("{}: {}", w.case_id, w.detail))
            .collect();
        if c.witnesses.len() > 10 {
            items.push(format!("(+{} more)", c.witnesses.len() - 10));
        }
        items.join("; ")
    };
    if !failing_checks.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"fail-box\">\n    <div class=\"fail-hdr\">&#10007; Failing Cross-Projection Checks <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-fail\"><thead><tr><th>Check</th><th>Description</th><th>Relation</th><th>Projections</th><th>Tally</th><th>Determination</th><th>Witnesses</th></tr></thead><tbody>",
            failing_checks.len()
        );
        for c in &failing_checks {
            let det = if c.soundness_faults > 0 {
                "SoundnessFault"
            } else if c.xpass {
                "XPass (stale waive)"
            } else if c.does_not_hold > 0 {
                "DoesNotHold"
            } else {
                "Inconclusive"
            };
            let wit = if c.xpass {
                format!(
                    "waive ({}) is stale — all {} case(s) hold",
                    c.waive.as_deref().unwrap_or(""),
                    c.holds
                )
            } else {
                format_witnesses(c)
            };
            let _ = writeln!(
                out,
                "      <tr><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td><code>{}</code></td><td class=\"mono\">{}</td><td class=\"mono c-fail\">{det}</td><td>{}</td></tr>",
                esc(&c.name),
                esc(&c.description),
                esc(c.relation.as_str()),
                esc(&c.projections.join(", ")),
                esc(&format_tally(c)),
                esc(&wit)
            );
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !waived_checks.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Waived Cross-Projection Checks <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead><tr><th>Check</th><th>Description</th><th>Relation</th><th>Projections</th><th>Tally</th><th>Waiver / Witnesses</th></tr></thead><tbody>",
            waived_checks.len()
        );
        for c in &waived_checks {
            let note = match c.waive.as_deref() {
                Some(reason) if !c.witnesses.is_empty() => {
                    format!("{reason} ({})", format_witnesses(c))
                }
                Some(reason) => reason.to_owned(),
                None => format_witnesses(c),
            };
            let _ = writeln!(
                out,
                "      <tr><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td><code>{}</code></td><td class=\"mono\">{}</td><td>{}</td></tr>",
                esc(&c.name),
                esc(&c.description),
                esc(c.relation.as_str()),
                esc(&c.projections.join(", ")),
                esc(&format_tally(c)),
                esc(&note)
            );
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !holding_checks.is_empty() {
        let mut tbl = String::from(
            "  <table class=\"data-tbl\"><thead><tr><th>Check</th><th>Description</th><th>Relation</th><th>Projections</th><th>Tally</th><th>Determination</th></tr></thead><tbody>\n",
        );
        for c in &holding_checks {
            let _ = writeln!(
                tbl,
                "    <tr><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td><code>{}</code></td><td class=\"mono\">{}</td><td class=\"mono c-ok\">Holds</td></tr>",
                esc(&c.name),
                esc(&c.description),
                esc(c.relation.as_str()),
                esc(&c.projections.join(", ")),
                esc(&format_tally(c))
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Ok,
            holding_checks.len(),
            &format!(
                "Holding Cross-Projection Checks ({} holds)",
                holding_checks.len()
            ),
            &tbl,
        );
    }
}

#[expect(clippy::too_many_lines, reason = "renders cross-projection checks, properties, curated MUTATIONS.toml results, and AST/Core-IR mutant kills")]
fn render_mutations_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-mutations\">\n");

    // 0. Domain-Scoped Cross-Projection Checks (`[[check]]`)
    render_cross_checks_section(out, report);

    // 1. User-Declared Metamorphic Properties (if any)
    if !report.properties.is_empty() {
        let failing_props: Vec<_> = report
            .properties
            .iter()
            .filter(|p| !p.holds && !p.waived)
            .collect();
        let waived_props: Vec<_> = report
            .properties
            .iter()
            .filter(|p| !p.holds && p.waived)
            .collect();
        let holding_props: Vec<_> = report.properties.iter().filter(|p| p.holds).collect();
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-properties\">Declared Metamorphic Properties (hillclimb.toml) — {} / {} holds{}</h2>",
            holding_props.len(),
            report.properties.len(),
            if waived_props.is_empty() {
                String::new()
            } else {
                format!(" · {} waived", waived_props.len())
            }
        );
        if !failing_props.is_empty() {
            let _ = writeln!(
                out,
                "  <div class=\"fail-box\">\n    <div class=\"fail-hdr\">&#10007; Failing Metamorphic Properties <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-fail\"><thead><tr><th>Property</th><th>Description</th><th>Relation</th><th>Cases</th><th>Determination</th><th>Witnesses</th></tr></thead><tbody>",
                failing_props.len()
            );
            for p in &failing_props {
                let rel = match p.relation {
                    PropertyRelation::EquivalentOutputs => "equivalent_outputs",
                    PropertyRelation::DistinctOutputs => "distinct_outputs",
                    PropertyRelation::FixedPoint => "fixed_point",
                };
                let det = if p.xpass { "XPass (stale waive)" } else { "DoesNotHold" };
                let _ = writeln!(
                    out,
                    "      <tr><td><code>{}</code></td><td>{}</td><td><code>{rel}</code></td><td><code>{}</code></td><td class=\"mono c-fail\">{det}</td><td>{}</td></tr>",
                    esc(&p.name),
                    esc(&p.description),
                    esc(&p.cases.join(", ")),
                    esc(&p.failures.join("; "))
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !waived_props.is_empty() {
            let _ = writeln!(
                out,
                "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Waived Metamorphic Properties <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead><tr><th>Property</th><th>Description</th><th>Relation</th><th>Cases</th><th>Detail</th></tr></thead><tbody>",
                waived_props.len()
            );
            for p in &waived_props {
                let rel = match p.relation {
                    PropertyRelation::EquivalentOutputs => "equivalent_outputs",
                    PropertyRelation::DistinctOutputs => "distinct_outputs",
                    PropertyRelation::FixedPoint => "fixed_point",
                };
                let _ = writeln!(
                    out,
                    "      <tr><td><code>{}</code></td><td>{}</td><td><code>{rel}</code></td><td><code>{}</code></td><td>{}</td></tr>",
                    esc(&p.name),
                    esc(&p.description),
                    esc(&p.cases.join(", ")),
                    esc(&p.failures.join("; "))
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !holding_props.is_empty() {
            let mut tbl = String::from(
                "  <table class=\"data-tbl\"><thead><tr><th>Property</th><th>Description</th><th>Relation</th><th>Cases</th><th>Determination</th></tr></thead><tbody>\n",
            );
            for p in &holding_props {
                let rel = match p.relation {
                    PropertyRelation::EquivalentOutputs => "equivalent_outputs",
                    PropertyRelation::DistinctOutputs => "distinct_outputs",
                    PropertyRelation::FixedPoint => "fixed_point",
                };
                let _ = writeln!(
                    tbl,
                    "    <tr><td><code>{}</code></td><td>{}</td><td><code>{rel}</code></td><td><code>{}</code></td><td class=\"mono c-ok\">Holds</td></tr>",
                    esc(&p.name),
                    esc(&p.description),
                    esc(&p.cases.join(", "))
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                holding_props.len(),
                &format!("Holding Metamorphic Properties ({} holds)", holding_props.len()),
                &tbl,
            );
        }
    }

    // 2. Curated Spec Misunderstandings (`MUTATIONS.toml`)
    if let Some(cur) = &report.curated_mutations
        && cur.executed
    {
        let survived: Vec<_> = cur.entries.iter().filter(|e| !e.holds).collect();
        let holding: Vec<_> = cur.entries.iter().filter(|e| e.holds).collect();
        let _ = writeln!(
            out,
            "  <h2 id=\"sec-curated-mut\">Spec Misunderstandings (MUTATIONS.toml) — {} / {} holding ({} killed, {} survived)</h2>",
            holding.len(),
            cur.total,
            cur.killed,
            cur.survived.len()
        );
        if survived.is_empty() {
            out.push_str("  <p class=\"muted\">0 surviving spec misunderstandings.</p>\n");
        } else {
            let _ = writeln!(
                out,
                "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Survivors and expectation failures <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead><tr><th class=\"num\">#</th><th>Mutation ID</th><th>Description</th><th>Status</th></tr></thead><tbody>",
                survived.len()
            );
            for (i, e) in survived.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "      <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td>{}</td><td class=\"mono c-warn\">{}</td></tr>",
                    i + 1,
                    esc(&e.id),
                    esc(&e.description),
                    esc(&e.status)
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !holding.is_empty() {
            let mut tbl = String::from(
                "  <table class=\"data-tbl\"><thead><tr><th class=\"num\">#</th><th>Mutation ID</th><th>Description</th><th>Status</th><th>Killed By</th></tr></thead><tbody>\n",
            );
            for (i, e) in holding.iter().enumerate() {
                let _ = writeln!(
                    tbl,
                    "    <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td>{}</td><td class=\"mono c-ok\">{}</td><td><code>{}</code></td></tr>",
                    i + 1,
                    esc(&e.id),
                    esc(&e.description),
                    esc(&e.status),
                    esc(e.killer_case.as_deref().unwrap_or("—"))
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                holding.len(),
                &format!("Holding Spec Misunderstandings ({} holding)", holding.len()),
                &tbl,
            );
        }
    }

    // 3. Surface + Core-IR Mutants (Survivors FIRST!)
    let is_spec_flow = report.mode == "spec-flow";
    let mut_extra = if !report.mutations.coverage_lies.is_empty() || !report.mutations.unreached.is_empty() {
        format!(
            " · {} coverage lies · {} unreached",
            report.mutations.coverage_lies.len(),
            report.mutations.unreached.len()
        )
    } else {
        String::new()
    };
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-auto-mut\">Mutant Kills (Surface AST + Core-IR) — {} / {} killed ({} survived{mut_extra})</h2>",
        report.mutations.killed,
        report.mutations.total,
        report.mutations.survived.len()
    );
    if let Some(dom) = &report.mutations.dominator_summary
        && (dom.dynamic_dominators > 0 || dom.surviving_dominators > 0)
    {
        let total = dom.total_killed + dom.surviving_dominators;
        let _ = writeln!(
            out,
            "  <p class=\"muted\">Ammann/Kurtz dominators (combined curated + auto): <strong>{}/{} killed</strong> &middot; {} dynamic dominators ({} subsumed, {} complete) &middot; min killing suite {} &middot; {} surviving</p>",
            dom.total_killed,
            total,
            dom.dynamic_dominators,
            dom.dynamic_subsumed,
            dom.complete_matrix_mutants,
            dom.minimal_killing_suite_size,
            dom.surviving_dominators,
        );
    }
    for (id, detail) in &report.mutations.inconclusive {
        let _ = writeln!(
            out,
            "  <p>Inconclusive mutation <code>{}</code> {}</p>",
            esc(id),
            esc(detail)
        );
    }
    if report.mutations.survived.is_empty() {
        out.push_str("  <p class=\"muted\">0 surviving semantic mutants.</p>\n");
    } else {
        let hdr = if is_spec_flow {
            "<tr><th class=\"num\">#</th><th>Spec Target</th><th>Mutation</th><th>Description</th><th>Status</th></tr>"
        } else {
            "<tr><th class=\"num\">#</th><th>Case</th><th>Target</th><th>Mutation</th><th>Description</th><th>Status</th></tr>"
        };
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Surviving Mutants (Test Blind Spots) <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl tbl-warn\"><thead>{hdr}</thead><tbody>",
            report.mutations.survived.len()
        );
        for (i, tag) in report.mutations.survived.iter().enumerate() {
            let (cid, m) = tag.split_once("::").unwrap_or((tag.as_str(), ""));
            let (target, op, desc) = parse_auto_mutant_tag(m);
            let (status_cls, status_lbl) = if report.mutations.coverage_lies.contains(tag) {
                ("c-fail", "coverage lie")
            } else if report.mutations.unreached.contains(tag) {
                ("c-warn", "unreached")
            } else {
                ("c-warn", "survived")
            };
            if is_spec_flow {
                let _ = writeln!(
                    out,
                    "      <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td class=\"mono {status_cls}\">{status_lbl}</td></tr>",
                    i + 1,
                    esc(&target),
                    esc(&op),
                    esc(&desc)
                );
            } else {
                let _ = writeln!(
                    out,
                    "      <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td class=\"mono {status_cls}\">{status_lbl}</td></tr>",
                    i + 1,
                    esc(cid),
                    esc(&target),
                    esc(&op),
                    esc(&desc)
                );
            }
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !report.mutations.killed_tags.is_empty() {
        let mut tbl = if is_spec_flow {
            String::from(
                "  <table class=\"data-tbl\"><thead><tr><th class=\"num\">#</th><th>Spec Target</th><th>Mutation</th><th>Description</th><th>Status</th><th>Killed By</th></tr></thead><tbody>\n",
            )
        } else {
            String::from(
                "  <table class=\"data-tbl\"><thead><tr><th class=\"num\">#</th><th>Case</th><th>Target</th><th>Mutation</th><th>Description</th><th>Status</th></tr></thead><tbody>\n",
            )
        };
        for (i, tag) in report.mutations.killed_tags.iter().enumerate() {
            let (cid, m) = tag.split_once("::").unwrap_or((tag.as_str(), ""));
            let (target, op, desc) = parse_auto_mutant_tag(m);
            if is_spec_flow {
                let killer = report
                    .mutations
                    .killed_by
                    .get(i)
                    .and_then(|o| o.as_deref())
                    .unwrap_or("—");
                let _ = writeln!(
                    tbl,
                    "    <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td class=\"mono c-ok\">killed</td><td><code>{}</code></td></tr>",
                    i + 1,
                    esc(&target),
                    esc(&op),
                    esc(&desc),
                    esc(killer)
                );
            } else {
                let _ = writeln!(
                    tbl,
                    "    <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td class=\"mono c-ok\">killed</td></tr>",
                    i + 1,
                    esc(cid),
                    esc(&target),
                    esc(&op),
                    esc(&desc)
                );
            }
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Ok,
            report.mutations.killed_tags.len(),
            &format!("Killed Mutants ({} killed)", report.mutations.killed_tags.len()),
            &tbl,
        );
    }
    out.push_str("</section>\n");
}

fn render_assertions(out: &mut String, report: &AuditReport) {
    out.push_str("<h2 id=\"sec-spec-props\">Spec Property Assertions</h2>");
    if report.spec_properties.is_empty() {
        out.push_str("<p class=\"muted\">No policies asserted.</p>");
        return;
    }
    out.push_str("<table class=\"data-tbl\"><thead><tr><th>Policy</th><th>Subject</th><th>Enforcement</th><th>Evidence and counterexamples</th></tr></thead><tbody>");
    for row in &report.spec_properties {
        let (class, status) = if !row.gated {
            ("rev-info", "ADVISORY")
        } else if !row.holds {
            ("rev-fail", "GATED: FAIL")
        } else if !row.waivers.is_empty() {
            ("rev-warn", "GATED: WAIVED")
        } else {
            ("rev-ok", "GATED: PASS")
        };
        let _ = write!(
            out,
            "<tr><td><code>{} = {}</code></td><td>{}</td><td><span class=\"rev-tag {class}\">{status}</span></td><td>",
            esc(&row.policy),
            esc(&row.requirement),
            esc(&row.subject)
        );
        // Keep long declaration lists from pushing the other policies off screen.
        let (summary, evidence) = match row.evidence.as_slice() {
            [first, ..] if !row.gated && first.len() > 120 => (
                Some(first.split_once(": ").map_or("Show evidence", |(label, _)| label)),
                row.evidence.as_slice(),
            ),
            [first, rest @ ..] if !row.gated && !rest.is_empty() => (Some(first.as_str()), rest),
            all => (None, all),
        };
        if let Some(label) = summary {
            let _ = write!(out, "<details><summary><code>{}</code></summary>", esc(label));
        }
        for msg in row.failures.iter().chain(&row.waivers).chain(evidence) {
            let _ = write!(out, "<div><code>{}</code></div>", esc(msg));
        }
        if summary.is_some() {
            out.push_str("</details>");
        }
        out.push_str("</td></tr>");
    }
    out.push_str("</tbody></table>");
}

#[expect(
    clippy::too_many_lines,
    reason = "renders all Formal Proofs tables with conditional multi-case column"
)]
fn render_proofs_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-proofs\">\n");
    render_assertions(out, report);
    if let Some(t) = &report.phase_timings_ms {
        let _ = writeln!(
            out,
            "<p class=\"muted\">Main-thread proof work (including residual wait and post-checks) {} ms · Concurrent Lean audit worker {} ms (overlaps audit phases, excluded from the phase sum)</p>",
            t.proofs_ms, t.proof_worker_ms
        );
    }
    let show_case = report.mode == "kayo-corpus";
    let case_hdr = if show_case { "<th>Case</th>" } else { "" };

    out.push_str("<div class=\"prover-grid\"><section class=\"prover z3\">\n");
    // 1. Explicit Laws (Z3 + Lean 4 kernel discharges)
    let is_search_bad = |r: &super::ProofLawRow| {
        let key = format!("{}::{}", r.case_id, r.law_name);
        matches!(
            report.proofs.lean_checks.get(&key),
            Some(Check::Falsified { .. } | Check::Error { .. } | Check::SoundnessFault { .. })
        )
    };
    let is_lean_verified = |r: &super::ProofLawRow| {
        r.status == "unknown"
            && !is_search_bad(r)
            && r.discharge
                .as_deref()
                .is_some_and(|d| d.starts_with("verified by "))
    };
    let lean_verified_count = report
        .proofs
        .laws
        .iter()
        .filter(|r| is_lean_verified(r))
        .count();
    let total_proved_laws = report.proofs.laws_proved + lean_verified_count;
    let remaining_unknown_laws = report
        .proofs
        .laws_unknown
        .saturating_sub(lean_verified_count);
    let proved_breakdown = if lean_verified_count > 0 {
        format!(
            "{total_proved_laws} proved ({} Z3 · {lean_verified_count} Lean 4)",
            report.proofs.laws_proved
        )
    } else {
        format!("{} proved", report.proofs.laws_proved)
    };
    let err_suffix = if report.proofs.laws_tool_error > 0 {
        format!(" · {} tool-error", report.proofs.laws_tool_error)
    } else {
        String::new()
    };
    let laws_heading = if lean_verified_count > 0 {
        "Explicit Formal Laws [Z3 / Lean 4]"
    } else {
        "Z3 Formal Laws"
    };
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-z3-laws\">{laws_heading} — {proved_breakdown} · {} refuted · {remaining_unknown_laws} unknown{err_suffix}</h2>",
        report.proofs.laws_refuted
    );
    if report.proofs.laws.is_empty() {
        out.push_str("  <p class=\"muted\">No explicit <code>law</code> declarations in this specification.</p>\n");
    } else {
        let (ok_laws, bad_laws): (Vec<_>, Vec<_>) = report
            .proofs
            .laws
            .iter()
            .partition(|r| (r.status == "proved" && !is_search_bad(r)) || is_lean_verified(r));
        if !bad_laws.is_empty() {
            let has_refuted = bad_laws
                .iter()
                .any(|r| r.status == "refuted" || is_search_bad(r));
            let (box_cls, hdr_cls, tbl_cls, ico, title) = if has_refuted {
                ("fail-box", "fail-hdr", "tbl-fail", "&#10007;", "Refuted / Falsified / Unproved Laws")
            } else {
                ("warn-box", "warn-hdr", "tbl-warn", "&#9888;", "Inconclusive Z3 Laws")
            };
            let _ = writeln!(
                out,
                "  <div class=\"{box_cls}\">\n    <div class=\"{hdr_cls}\">{ico} {title} <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl {tbl_cls}\"><thead><tr>{case_hdr}<th>Law</th><th>Status</th><th>Detail / Counterexample</th></tr></thead><tbody>",
                bad_laws.len()
            );
            for row in &bad_laws {
                let key = format!("{}::{}", row.case_id, row.law_name);
                let search_check = report.proofs.lean_checks.get(&key);
                let is_fail = matches!(row.status.as_str(), "refuted" | super::SOUNDNESS_FAULT)
                    || is_search_bad(row);
                let cls = if is_fail { "c-fail" } else { "c-warn" };
                let status_text = match search_check {
                    Some(Check::Falsified { .. }) => "falsified (search)".to_owned(),
                    Some(Check::Error { .. }) => "search-error".to_owned(),
                    Some(Check::SoundnessFault { .. }) => super::SOUNDNESS_FAULT.to_owned(),
                    Some(Check::Passed { .. } | Check::GaveUp { .. }) | None => row.status.clone(),
                };
                let mut detail_text = row
                    .discharge
                    .as_deref()
                    .unwrap_or(&row.detail)
                    .to_owned();
                if let Some(chk) = search_check {
                    let _ = write!(detail_text, " · Rust law search: {chk}");
                }
                let cell = optional_code_cell(show_case, &row.case_id);
                let _ = writeln!(
                    out,
                    "      <tr>{cell}<td><code>{}</code></td><td class=\"mono {cls}\">{}</td><td>{}</td></tr>",
                    esc(&row.law_name),
                    esc(&status_text),
                    esc(&detail_text)
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !ok_laws.is_empty() {
            let mut tbl = format!(
                "  <table class=\"data-tbl\"><thead><tr>{case_hdr}<th>Law</th><th>Status</th><th>Detail</th></tr></thead><tbody>\n"
            );
            for row in &ok_laws {
                let cell = optional_code_cell(show_case, &row.case_id);
                let (st_lbl, detail_txt) = if is_lean_verified(row) {
                    (
                        "proved (Lean 4)",
                        row.discharge.as_deref().unwrap_or(&row.detail),
                    )
                } else {
                    ("proved (Z3)", row.detail.as_str())
                };
                let _ = writeln!(
                    tbl,
                    "    <tr>{cell}<td><code>{}</code></td><td class=\"mono c-ok\">{st_lbl}</td><td>{}</td></tr>",
                    esc(&row.law_name),
                    esc(detail_txt)
                );
            }
            tbl.push_str("  </tbody></table>\n");
            let fold_title = if lean_verified_count > 0 {
                format!(
                    "Proved Formal Laws ({} proved: {} Z3 · {lean_verified_count} Lean 4)",
                    ok_laws.len(),
                    report.proofs.laws_proved
                )
            } else {
                format!("Proved Z3 Laws ({} proved)", ok_laws.len())
            };
            render_fold_bar(out, FoldTone::Ok, ok_laws.len(), &fold_title, &tbl);
        }
    }

    // 2. Z3 Rule Disjointness / Overlaps
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-z3-overlaps\">Z3 Rule Disjointness (Overlaps) — {} disjoint · {} overlapping · {} unknown</h2>",
        report.proofs.overlaps_disjoint,
        report.proofs.overlaps_found,
        report.proofs.overlaps_unknown
    );
    if report.proofs.overlaps.is_empty() {
        out.push_str("  <p class=\"muted\">Not applicable — no autonomous <code>machine</code> rule pairs requiring overlap checks in this specification.</p>\n");
    } else {
        let bad_ov: Vec<_> = report
            .proofs
            .overlaps
            .iter()
            .filter(|o| o.status != "disjoint")
            .collect();
        let ok_ov: Vec<_> = report
            .proofs
            .overlaps
            .iter()
            .filter(|o| o.status == "disjoint")
            .collect();
        if !bad_ov.is_empty() {
            let has_ov = bad_ov.iter().any(|o| o.status == "overlapping");
            let (box_cls, hdr_cls, tbl_cls, ico, title) = if has_ov {
                ("fail-box", "fail-hdr", "tbl-fail", "&#10007;", "Overlapping / Unresolved Rule Pairs")
            } else {
                ("warn-box", "warn-hdr", "tbl-warn", "&#9888;", "Inconclusive Rule Overlap Pairs")
            };
            let _ = writeln!(
                out,
                "  <div class=\"{box_cls}\">\n    <div class=\"{hdr_cls}\">{ico} {title} <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl {tbl_cls}\"><thead><tr>{case_hdr}<th>Machine</th><th>Rule Pair</th><th>Status</th><th>Detail</th></tr></thead><tbody>",
                bad_ov.len()
            );
            for ov in &bad_ov {
                let cls = if ov.status == "overlapping" { "c-fail" } else { "c-warn" };
                let cell = optional_code_cell(show_case, &ov.case_id);
                let _ = writeln!(
                    out,
                    "      <tr>{cell}<td><code>{}</code></td><td><code>{}</code></td><td class=\"mono {cls}\">{}</td><td>{}</td></tr>",
                    esc(&ov.machine),
                    esc(&ov.pair),
                    esc(&ov.status),
                    esc(&ov.detail)
                );
            }
            out.push_str("    </tbody></table>\n  </div>\n");
        }
        if !ok_ov.is_empty() {
            let mut tbl = format!(
                "  <table class=\"data-tbl\"><thead><tr>{case_hdr}<th>Machine</th><th>Rule Pair</th><th>Status</th><th>Detail</th></tr></thead><tbody>\n"
            );
            for ov in &ok_ov {
                let cell = optional_code_cell(show_case, &ov.case_id);
                let _ = writeln!(
                    tbl,
                    "    <tr>{cell}<td><code>{}</code></td><td><code>{}</code></td><td class=\"mono c-ok\">disjoint</td><td>{}</td></tr>",
                    esc(&ov.machine),
                    esc(&ov.pair),
                    esc(&ov.detail)
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                ok_ov.len(),
                &format!("Disjoint Rule Pairs ({} disjoint)", ok_ov.len()),
                &tbl,
            );
        }
    }

    // 5. Z3 Arithmetic Bounds
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-z3-bounds\">Arithmetic Bounds [Z3, {}] — {} safe · {} possible overflow</h2>",
        if report.spec_properties.iter().any(|r| r.gated && r.policy == "bounds") {
            "strict"
        } else {
            "advisory"
        },
        report.proofs.bounds_safe,
        report.proofs.bounds_warnings.len()
    );
    if report.proofs.bounds_warnings.is_empty() {
        if report.proofs.bounds_safe == 0 {
            out.push_str("  <p class=\"muted\">Not applicable — no autonomous <code>machine</code> rules with checked fixed-width arithmetic in this specification.</p>\n");
        } else {
            let _ = writeln!(
                out,
                "  <p class=\"muted\">All {} checked fixed-width arithmetic operation(s) proved overflow-free under rule guards.</p>",
                report.proofs.bounds_safe
            );
        }
    } else {
        let mut tbl = format!(
            "  <table class=\"data-tbl tbl-warn\"><thead><tr>{case_hdr}<th>Location</th><th>Op</th><th>Counterexample</th></tr></thead><tbody>\n"
        );
        for bw in &report.proofs.bounds_warnings {
            let cell = optional_code_cell(show_case, &bw.case_id);
            let _ = writeln!(
                tbl,
                "    <tr>{cell}<td><code>{}</code></td><td><code>{}</code></td><td class=\"mono sm c-warn\">{}</td></tr>",
                esc(&bw.location),
                esc(&bw.op),
                esc(&bw.counterexample)
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Warn,
            report.proofs.bounds_warnings.len(),
            &format!(
                "Possible Overflow / Underflow Counterexamples ({})",
                report.proofs.bounds_warnings.len()
            ),
            &tbl,
        );
    }
    out.push_str("</section><section class=\"prover lean\">\n");
    let proofs = &report.proofs;
    let _ = writeln!(
        out,
        "<h2>Lean {} Formal Proofs</h2><p>Pinned to <code>{}</code> (kore-in-lean/lean-toolchain) · Detected <code>{}</code></p>",
        esc(proofs.lean_pinned.trim_start_matches('v')),
        esc(&proofs.lean_pinned),
        esc(proofs.lean_detected.as_deref().unwrap_or("NOT FOUND"))
    );
    render_lean_proofs_table(out, report);
    out.push_str("<h2>Pending Lean obligations &amp; Rust law search</h2>");
    if proofs.lean_pending_laws.is_empty() {
        out.push_str("<p class=\"muted\">No unresolved Z3 laws reported.</p>");
    } else {
        out.push_str("<ul>");
        for law in &proofs.lean_pending_laws {
            let check = proofs.lean_checks.get(law);
            let status = check.map_or_else(|| "unavailable".to_owned(), ToString::to_string);
            let cls = match check {
                Some(
                    Check::Falsified { .. } | Check::Error { .. } | Check::SoundnessFault { .. },
                ) => "c-fail",
                Some(Check::Passed { .. }) => "c-ok",
                Some(Check::GaveUp { .. }) | None => "c-warn",
            };
            let stmt = law.rsplit("::").next().unwrap_or(law);
            let _ = write!(
                out,
                "<li><code>{}</code> · <code>Obligations.{}_stmt</code> · <span class=\"{cls}\">Rust law search {}</span></li>",
                esc(law),
                esc(stmt),
                esc(&status)
            );
        }
        out.push_str("</ul>");
    }
    if let Some(pkg) = &proofs.lean_proof_package {
        let status = |ok: Option<bool>| match ok {
            Some(true) => "passed",
            Some(false) => "failed",
            None => "advisory (not verified)",
        };
        let count = |n: Option<usize>| n.map_or_else(|| "—".to_owned(), |n| n.to_string());
        let warm = pkg
            .warm_ms
            .map_or_else(|| "—".to_owned(), |n| format!("{n} ms"));
        let _ = writeln!(
            out,
            "<div id=\"sec-lean-pkg\"><h2>Proof package</h2><p><code>{}</code></p><p class=\"muted\">Live kernel verification via <code>lake check</code> / <code>lake comparator</code> (timings from <code>BENCHMARK.toml</code> are informational only)</p><table class=\"data-tbl\"><tbody>",
            esc(&pkg.path)
        );
        let sandbox_str = match pkg.sandboxed {
            Some(true) => "yes (bwrap)",
            Some(false) => "no (KAYO_LEAN_NO_SANDBOX)",
            None => "—",
        };
        for (label, value) in [
            ("Verified theorems", count(pkg.verified_theorems)),
            ("Kernel audit", status(pkg.audit_passed).to_owned()),
            ("Sandboxed", sandbox_str.to_owned()),
            ("Reported axioms", pkg.axioms.join(", ")),
            ("Benchmark theorems (informational)", count(pkg.theorems)),
            ("Warm build (informational)", warm),
        ] {
            let _ = write!(out, "<tr><th>{label}</th><td>{}</td></tr>", esc(&value));
        }
        out.push_str("</tbody></table>");
        if let (Some(false), Some(detail)) = (pkg.audit_passed, &pkg.audit_detail) {
            let _ = write!(
                out,
                "<div class=\"fail-box\"><div class=\"fail-hdr\">Kernel audit failed</div><pre>{}</pre></div>",
                esc(detail)
            );
        }
        render_package_theorems(out, pkg);
        out.push_str("</div>");
    }
    out.push_str("</section></div>\n");
    render_refinement_adequacy_section(out, &report.refinement_adequacy);
    render_grammar_proofs_table(out, report);
    out.push_str("</section>\n");
}

fn render_refinement_adequacy_section(
    out: &mut String,
    rows: &[crate::lang::audit::connected::RefinementAdequacyRow],
) {
    if rows.is_empty() {
        return;
    }
    let ok_cnt = rows.iter().filter(|r| r.complete).count();
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-refinement-adequacy\">Refinement Adequacy [Q0–Q6] — {ok_cnt} / {} complete</h2>",
        rows.len()
    );
    for row in rows {
        let (badge_cls, badge_lbl) = if row.complete {
            ("rev-ok", "COMPLETE")
        } else {
            ("rev-fail", "INCOMPLETE")
        };
        let _ = writeln!(
            out,
            "  <h3><code>{}</code> (<code>{}</code> &rArr; <code>{}</code>) <span class=\"rev-tag {badge_cls}\">{badge_lbl}</span></h3>",
            esc(&row.refinement),
            esc(&row.impl_ty),
            esc(&row.spec_ty)
        );
        out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Gate</th><th>Status</th><th>Blame</th><th>Detail &amp; Witness</th></tr></thead><tbody>\n");
        for g in &row.gates {
            let st_cls = match g.status.as_str() {
                "passed" => "c-ok",
                "failed" => "c-fail",
                _ => "muted",
            };
            let mut detail = esc(&g.detail);
            if let Some(w) = &g.witness {
                let _ = write!(detail, "<div class=\"mono sm muted\">witness: {}</div>", esc(w));
            }
            let _ = writeln!(
                out,
                "    <tr><td><code>{}</code></td><td class=\"mono nowrap {st_cls}\">{}</td><td class=\"mono sm muted\">{}</td><td>{detail}</td></tr>",
                esc(&g.gate),
                esc(&g.status),
                esc(g.blame.as_deref().unwrap_or("—"))
            );
        }
        out.push_str("  </tbody></table>\n");
    }
}

fn render_package_theorems(out: &mut String, pkg: &super::LeanProofPackageAudit) {
    let total = pkg.theorem_names.len();
    if total == 0 {
        return;
    }
    let (tone, status) = match pkg.audit_passed {
        Some(true) => (FoldTone::Ok, "Verified"),
        Some(false) => (FoldTone::Warn, "Unverified"),
        None => (FoldTone::Info, "Advisory · unverified"),
    };
    let mut table = String::from(
        "<table class=\"data-tbl\"><thead><tr><th>Theorem</th><th>Origin</th></tr></thead><tbody>",
    );
    let mut generated = 0;
    for name in &pkg.theorem_names {
        let origin = if name.starts_with("KayoSpec.") {
            generated += 1;
            "Auto-generated"
        } else {
            "Handwritten"
        };
        let _ = write!(
            table,
            "<tr><td><code>{}</code></td><td>{origin}</td></tr>",
            esc(name)
        );
    }
    table.push_str("</tbody></table>");
    render_fold_bar(
        out,
        tone,
        total,
        &format!(
            "{status} · {total} theorems in {} ({} handwritten · {generated} auto-generated)",
            esc(&pkg.path),
            total - generated
        ),
        &table,
    );
}

fn render_lean_proofs_table(out: &mut String, report: &AuditReport) {
    if let LegRunStatus::NotRun(reason) = &report.proofs.lean_status {
        let _ = writeln!(
            out,
            "<div class=\"warn-box\"><div class=\"warn-hdr\">NOT RUN — {}</div></div>",
            esc(&reason.to_string())
        );
    }
    if report.proofs.lean_theorems.is_empty() {
        if report.proofs.lean_status == LegRunStatus::Ran {
            out.push_str("<p class=\"muted\">No generated theorem obligations reported.</p>");
        }
        return;
    }
    let show_case = report.mode == "kayo-corpus";
    let case_hdr = if show_case { "<th>Case</th>" } else { "" };
    let (ok, bad): (Vec<_>, Vec<_>) = report
        .proofs
        .lean_theorems
        .iter()
        .partition(|t| t.status == "proved" && t.zero_sorry);
    let audit = if bad.is_empty() {
        "0 sorry (kernel audit passed)".to_owned()
    } else {
        format!("{} pending or unverified", bad.len())
    };
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-lean-theorems\">Lean 4 Theorems (Functions, Mappings &amp; Machines) — {} / {} proved, {audit}</h2>",
        ok.len(),
        report.proofs.lean_theorems.len()
    );
    for row in &report.proofs.lean_theorems {
        if !row.domain.is_empty() {
            let _ = writeln!(
                out,
                "<p>Conditional theorem <code>{}</code></p><pre>{}</pre>",
                esc(&row.theorem_name),
                esc(&row.domain.join("\n"))
            );
        }
    }
    if !bad.is_empty() {
        let has_fail = bad.iter().any(|t| t.status == "unverified");
        let (box_cls, hdr_cls, tbl_cls, ico, title) = if has_fail {
            ("fail-box", "fail-hdr", "tbl-fail", "&#10007;", "Unverified Lean 4 Theorems")
        } else {
            ("warn-box", "warn-hdr", "tbl-warn", "&#9888;", "Emitted Lean 4 Theorems (Pending Lean Check)")
        };
        let _ = writeln!(
            out,
            "  <div class=\"{box_cls}\">\n    <div class=\"{hdr_cls}\">{ico} {title} <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl {tbl_cls}\"><thead><tr>{case_hdr}<th>Obligation</th><th>Theorem</th><th>Prover</th><th>Status</th></tr></thead><tbody>",
            bad.len()
        );
        for row in &bad {
            let cls = if row.status == "unverified" { "c-fail" } else { "c-warn" };
            let cell = optional_code_cell(show_case, &row.case_id);
            let _ = writeln!(
                out,
                "      <tr>{cell}<td><code>{}</code></td><td><code>{}</code></td><td>Lean 4</td><td class=\"mono {cls}\">{}</td></tr>",
                esc(&row.kind),
                esc(&row.theorem_name),
                esc(&row.status)
            );
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !ok.is_empty() {
        let mut tbl = format!(
            "  <table class=\"data-tbl\"><thead><tr>{case_hdr}<th>Obligation</th><th>Theorem</th><th>Prover</th><th>Status</th></tr></thead><tbody>\n"
        );
        for row in &ok {
            let cell = optional_code_cell(show_case, &row.case_id);
            let _ = writeln!(
                tbl,
                "    <tr>{cell}<td><code>{}</code></td><td><code>{}</code></td><td>Lean 4</td><td class=\"mono c-ok\">proved</td></tr>",
                esc(&row.kind),
                esc(&row.theorem_name)
            );
        }
        tbl.push_str("  </tbody></table>\n");
        render_fold_bar(
            out,
            FoldTone::Ok,
            ok.len(),
            &format!("Proved Lean 4 Theorems ({} proved)", ok.len()),
            &tbl,
        );
    }
}

#[expect(clippy::too_many_lines, reason = "renders grammar class & Tier B scanner proof table")]
fn render_grammar_proofs_table(out: &mut String, report: &AuditReport) {
    if report.proofs.grammars.is_empty() {
        return;
    }
    let show_case = report.mode == "kayo-corpus";
    let case_hdr = if show_case { "<th>Case</th>" } else { "" };
    let bad: Vec<_> = report
        .proofs
        .grammars
        .iter()
        .filter(|g| !g.meets_requirement || !g.proved_unambiguous)
        .collect();
    let ok: Vec<_> = report
        .proofs
        .grammars
        .iter()
        .filter(|g| g.meets_requirement && g.proved_unambiguous)
        .collect();
    let _ = writeln!(
        out,
        "  <h2 id=\"sec-grammars\">Grammar Unambiguity &amp; Class — {} / {} proved unambiguous</h2>",
        ok.len(),
        report.proofs.grammars.len()
    );
    if !bad.is_empty() {
        let has_fail = bad.iter().any(|g| !g.meets_requirement);
        let (box_cls, hdr_cls, tbl_cls, ico, title) = if has_fail {
            ("fail-box", "fail-hdr", "tbl-fail", "&#10007;", "Grammar Class Violations / Ambiguities")
        } else {
            ("warn-box", "warn-hdr", "tbl-warn", "&#9888;", "Ambiguous / Advisory Grammars")
        };
        let _ = writeln!(
            out,
            "  <div class=\"{box_cls}\">\n    <div class=\"{hdr_cls}\">{ico} {title} <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl {tbl_cls}\"><thead><tr>{case_hdr}<th>Grammar</th><th class=\"num\">Rules</th><th class=\"num\">LR(1) States</th><th>Class</th><th>Conflicts / Ambiguity Witness</th></tr></thead><tbody>",
            bad.len()
        );
        for g in &bad {
            let cls = if g.meets_requirement { "c-warn" } else { "c-fail" };
            let mut detail_parts = Vec::new();
            detail_parts.push(format!("required: <code>{}</code>", esc(g.required_class.label())));
            if let Some(sc) = &g.scanner_machine {
                let sc_badge = match g.scanner_disjoint_proved {
                    Some(true) => format!("Tier B scanner <code>{}</code> (Z3 disjoint)", esc(sc)),
                    Some(false) => format!("Tier B scanner <code>{}</code> (<span class=\"c-fail\">overlap!</span>)", esc(sc)),
                    None => format!("Tier B scanner <code>{}</code>", esc(sc)),
                };
                detail_parts.push(sc_badge);
            }
            if let Some(wit) = &g.ambiguity_witness {
                detail_parts.push(format!("ambiguous witness: <code>{}</code>", esc(wit)));
            }
            for c in g.conflicts.iter().take(3) {
                detail_parts.push(esc(c));
            }
            let detail = detail_parts.join("<br/>");
            let cell = optional_code_cell(show_case, &g.case_id);
            let _ = writeln!(
                out,
                "      <tr>{cell}<td><code>{}</code></td><td class=\"num mono\">{}</td><td class=\"num mono\">{}</td><td class=\"mono {cls}\">{}</td><td>{detail}</td></tr>",
                esc(&g.grammar_name),
                g.rule_count,
                g.lr1_states,
                esc(g.class.label())
            );
        }
        out.push_str("    </tbody></table>\n  </div>\n");
    }
    if !ok.is_empty() {
        let mut tbl = format!(
            "  <table class=\"data-tbl\"><thead><tr>{case_hdr}<th>Grammar</th><th class=\"num\">Rules</th><th class=\"num\">LR(1) States</th><th>Class</th><th>Notes</th></tr></thead><tbody>\n"
        );
        for g in &ok {
            let cell = optional_code_cell(show_case, &g.case_id);
            let note = match (&g.scanner_machine, g.scanner_disjoint_proved) {
                (Some(sc), Some(true)) => format!(
                    "0 conflicts · Tier B scanner <code>{}</code> Z3-disjoint",
                    esc(sc)
                ),
                (Some(sc), _) => format!("0 conflicts · Tier B scanner <code>{}</code>", esc(sc)),
                (None, _) => "<span class=\"muted\">0 conflicts</span>".to_owned(),
            };
            let _ = writeln!(
                tbl,
                "    <tr>{cell}<td><code>{}</code></td><td class=\"num mono\">{}</td><td class=\"num mono\">{}</td><td class=\"mono c-ok\">{}</td><td>{note}</td></tr>",
                esc(&g.grammar_name),
                g.rule_count,
                g.lr1_states,
                esc(g.class.label())
            );
        }
        tbl.push_str("  </tbody></table>\n");
        let label = if ok.len() == 1 {
            format!(
                "Proved Unambiguous Grammar ({}: {}, {} rules, {} states, 0 conflicts)",
                esc(&ok[0].grammar_name),
                esc(ok[0].class.label()),
                ok[0].rule_count,
                ok[0].lr1_states
            )
        } else {
            format!("Proved Unambiguous Grammars ({} proved)", ok.len())
        };
        render_fold_bar(out, FoldTone::Ok, ok.len(), &label, &tbl);
    }
}

fn render_waivers_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-waivers\">\n");
    out.push_str("  <h2>Explicit Content-Hashed Waivers</h2>\n");
    let waived: Vec<_> = report
        .cases
        .iter()
        .filter(|c| {
            matches!(
                c.review.status,
                CaseReviewStatus::Waived | CaseReviewStatus::StaleWaiver
            )
        })
        .collect();
    if waived.is_empty() {
        out.push_str("  <p class=\"muted\">0 active waivers.</p>\n");
    } else {
        out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Case</th><th>Status</th><th>BLAKE3</th><th>Reviewer</th><th>Reason</th></tr></thead><tbody>\n");
        for c in waived {
            let stale = c.review.status == CaseReviewStatus::StaleWaiver;
            let _ = writeln!(
                out,
                "    <tr><td><code>{}</code></td><td class=\"mono {}\">{}</td><td><code>#{}</code></td><td>{}</td><td>{}</td></tr>",
                esc(&c.id),
                if stale { "c-fail" } else { "c-warn" },
                if stale { "stale waiver" } else { "waived" },
                esc(&c.review.short_hash),
                esc(c.review.reviewer.as_deref().unwrap_or("—")),
                esc(c.review.reason.as_deref().unwrap_or("—"))
            );
        }
        out.push_str("  </tbody></table>\n");
    }
    if !report.coverage.waivers.is_empty() {
        let _ = writeln!(
            out,
            "  <h2>Obligation Waivers &amp; Z3-Pruned Windows ({})</h2>",
            report.coverage.waivers.len()
        );
        out.push_str("  <table class=\"data-tbl\"><thead><tr><th>Target</th><th>Scope</th><th>Standing</th><th class=\"num\">Matched</th><th>State</th><th>Detail</th></tr></thead><tbody>\n");
        for w in &report.coverage.waivers {
            let scope = match w.scope {
                super::patterns::WaiverScope::Item => "item",
                super::patterns::WaiverScope::Hub => "hub",
            };
            let (stand_cls, stand_lbl) = match w.standing {
                super::patterns::WaiverStanding::Proved => ("c-ok", "proved"),
                super::patterns::WaiverStanding::CheckedOnRuns => ("c-warn", "checked-on-runs"),
                super::patterns::WaiverStanding::Connected => ("c-warn", "connected"),
                super::patterns::WaiverStanding::Text => ("c-warn", "text"),
            };
            let (state_cls, state_lbl) = if w.auto_lapsed {
                ("c-fail", "auto-lapsed")
            } else if w.stale_digest {
                ("c-fail", "stale-digest")
            } else if w.is_rejected(&report.gate_failures) {
                ("c-fail", "rejected")
            } else {
                ("c-ok", "active")
            };
            let _ = writeln!(
                out,
                "    <tr><td><code>{}</code></td><td class=\"mono\">{scope}</td><td class=\"mono {stand_cls}\">{stand_lbl}</td><td class=\"num mono\">{}</td><td class=\"mono {state_cls}\">{state_lbl}</td><td>{}</td></tr>",
                esc(&w.id),
                w.matched_obligations,
                esc(&w.detail)
            );
        }
        out.push_str("  </tbody></table>\n");
    }
    if !report.orphan_review_ids.is_empty() {
        let _ = writeln!(
            out,
            "  <div class=\"warn-box\">\n    <div class=\"warn-hdr\">&#9888; Orphaned REVIEW.toml Entries ({})</div>\n    <p style=\"padding:8px 12px;margin:0\">Cases present in <code>{}</code> that no longer exist in the manifest: <code>{}</code></p>\n  </div>",
            report.orphan_review_ids.len(),
            esc(&report.review_ledger_path),
            esc(&report.orphan_review_ids.join(", "))
        );
    }
    out.push_str("</section>\n");
}

fn render_diff_html(diff: &str) -> String {
    let mut out = String::with_capacity(diff.len() + 256);
    for line in diff.lines() {
        let cls = if line.starts_with("+++") || line.starts_with("---") {
            "diff-hdr"
        } else if line.starts_with("@@") {
            "diff-hunk"
        } else if line.starts_with('+') {
            "diff-add"
        } else if line.starts_with('-') {
            "diff-del"
        } else {
            "diff-ctx"
        };
        let _ = writeln!(out, "<span class=\"{cls}\">{}</span>", esc(line));
    }
    out
}

fn highlight_kayo(src: &str) -> String {
    const KEYWORDS: &[&str] = &[
        "import", "pub", "transparent", "opaque", "proof", "exec", "const", "struct", "linear",
        "affine", "enum", "fn", "partial", "tapes", "states", "terminal", "readonly", "machine",
        "compose", "emits", "rule", "step", "run", "abi", "refinement", "law_group", "premise",
        "relation", "observes", "maps", "decreases", "invariant", "where", "requires", "let",
        "emit", "discard", "extern", "hook", "law", "forall", "exists", "in", "mapping", "tokens",
        "token", "grammar", "precedence", "format", "query", "match", "if", "else", "for",
        "while", "new", "is", "test", "assert", "handle", "with", "true", "false",
    ];
    const TYPES: &[&str] = &[
        "Unit", "Bool", "U8", "U16", "U32", "U64", "U128", "U256", "I8", "I16", "I32", "I64",
        "I128", "F32", "F64", "Int", "Nat", "Char", "BitVec", "Str", "Bytes", "Option", "Result",
        "List", "Trace", "Map", "Set", "Pool",
    ];

    let mut out = String::with_capacity(src.len() * 2);
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            let start = i;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            let _ = write!(out, "<span class=\"tok-comment\">{}</span>", esc(&src[start..i]));
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < n && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(n);
            let _ = write!(out, "<span class=\"tok-comment\">{}</span>", esc(&src[start..i]));
        } else if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            let _ = write!(out, "<span class=\"tok-str\">{}</span>", esc(&src[start..i]));
        } else if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &src[start..i];
            if KEYWORDS.contains(&tok) {
                let _ = write!(out, "<span class=\"tok-kw\">{tok}</span>");
            } else if TYPES.contains(&tok) {
                let _ = write!(out, "<span class=\"tok-ty\">{tok}</span>");
            } else if tok.as_bytes()[0].is_ascii_uppercase() {
                let _ = write!(out, "<span class=\"tok-ctor\">{tok}</span>");
            } else {
                out.push_str(tok);
            }
        } else if bytes[i].is_ascii_digit() {
            let start = i;
            while i < n
                && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'x' || bytes[i] == b'_')
            {
                i += 1;
            }
            let _ = write!(out, "<span class=\"tok-num\">{}</span>", &src[start..i]);
        } else if i + 1 < n
            && matches!(
                &bytes[i..i + 2],
                b"=>" | b"->" | b"|>" | b"::" | b"==" | b"!=" | b"<=" | b">=" | b".."
            )
        {
            let op = &src[i..i + 2];
            let cls = if matches!(op, "=>" | "->" | "|>") {
                "tok-arrow"
            } else {
                "tok-op"
            };
            let _ = write!(out, "<span class=\"{cls}\">{}</span>", esc(op));
            i += 2;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
            push_escaped_char(&mut out, ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn script_json_string(s: &str) -> String {
    let json = serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned());
    let mut out = String::with_capacity(json.len());
    for ch in json.chars() {
        match ch {
            '<' => out.push_str("\\u003c"),
            '>' => out.push_str("\\u003e"),
            '&' => out.push_str("\\u0026"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            _ => out.push(ch),
        }
    }
    out
}

fn esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        push_escaped_char(&mut out, ch);
    }
    out
}

fn push_escaped_char(out: &mut String, ch: char) {
    match ch {
        '&' => out.push_str("&amp;"),
        '<' => out.push_str("&lt;"),
        '>' => out.push_str("&gt;"),
        '"' => out.push_str("&quot;"),
        '\'' => out.push_str("&#39;"),
        _ => out.push(ch),
    }
}

const CSS: &str = r#"
:root {
  --bg: #0e1116; --surface: #141920; --surface2: #192029; --line: #262e39;
  --text: #e6ebf2; --muted: #8a94a6; --accent: #6ea8fe;
  --ok: #46c37b; --warn: #e0a838; --fail: #f06060; --info: #7ab3ff;
}
* { box-sizing: border-box; }
body { margin: 0; font-family: ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, sans-serif; background: var(--bg); color: var(--text); font-size: 13.5px; line-height: 1.5; }
.container { max-width: 1260px; margin: 0 auto; padding: 0 24px; }
.mono { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }
.nowrap { white-space: nowrap; }
.sm { font-size: 11.5px; }
.muted { color: var(--muted); }
.c-ok { color: var(--ok); }
.c-warn { color: var(--warn); }
.c-fail { color: var(--fail); font-weight: 600; }
.c-info { color: var(--info); }
header { border-bottom: 1px solid var(--line); padding: 16px 0; background: var(--surface); }
.hdr-row { display: flex; justify-content: space-between; align-items: flex-start; gap: 16px; flex-wrap: wrap; }
h1 { margin: 0 0 4px; font-size: 19px; font-weight: 650; letter-spacing: -0.015em; }
h2 { margin: 22px 0 10px; font-size: 15px; font-weight: 650; }
h3 { margin: 14px 0 8px; font-size: 13.5px; font-weight: 600; }
.meta-line { color: var(--muted); font-size: 12px; }
.mode-txt { color: var(--text); }
.prover-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 24px; }
.prover { min-width: 0; overflow-x: auto; overflow-wrap: anywhere; }
@media (max-width: 900px) { .prover-grid { grid-template-columns: minmax(0, 1fr); } }
.leg-badges { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 10px; }
.tag.leg-ok { color: var(--ok); }
.tag.leg-fail { color: var(--fail); }
.tag.leg-notrun { color: var(--warn); border-color: rgba(224,168,56,0.42); }
.hdr-status { display: flex; gap: 8px; align-items: center; }
.tag { font-family: ui-monospace, monospace; font-size: 11.5px; padding: 2px 8px; border-radius: 4px; border: 1px solid var(--line); background: var(--surface2); }
.tag.ok { color: var(--ok); border-color: rgba(70,195,123,0.35); }
.tag.fail { color: var(--fail); border-color: rgba(240,96,96,0.5); background: rgba(240,96,96,0.08); }
.tag.hdr-jump { cursor: pointer; }
.tag.hdr-jump:hover { filter: brightness(1.15); }
main { padding-top: 18px; padding-bottom: 64px; }

/* Unified Scorecard Table — zero neon cards, zero donut rings */
.scorecard { margin-bottom: 20px; border: 1px solid var(--line); border-radius: 6px; overflow: visible; background: var(--surface); }
.score-tbl { width: 100%; border-collapse: collapse; }
.help-wrap { position: relative; display: inline-flex; align-items: center; margin-left: 6px; vertical-align: middle; outline: none; }
.help-q { display: inline-flex; align-items: center; justify-content: center; width: 15px; height: 15px; border-radius: 50%; border: 1px solid var(--line); background: var(--surface2); color: var(--muted); font-size: 10px; font-weight: 700; cursor: help; line-height: 1; }
.help-wrap:hover .help-q, .help-wrap:focus .help-q, .help-wrap.open .help-q { border-color: var(--accent); color: var(--text); }
.help-pop { display: none; position: absolute; left: 22px; top: -6px; width: 340px; padding: 9px 11px; border-radius: 5px; border: 1px solid var(--line); background: #1a212c; color: var(--text); font-size: 12px; font-weight: 400; line-height: 1.45; white-space: normal; z-index: 60; box-shadow: 0 8px 24px rgba(0,0,0,0.45); pointer-events: none; }
.help-wrap:hover .help-pop, .help-wrap:focus .help-pop, .help-wrap.open .help-pop { display: block; }
.score-tbl th { text-align: left; font-size: 11.5px; font-weight: 600; color: var(--muted); text-transform: uppercase; letter-spacing: 0.04em; padding: 8px 14px; border-bottom: 1px solid var(--line); background: var(--surface2); }
.score-tbl td { padding: 7px 14px; border-bottom: 1px solid var(--line); vertical-align: middle; }
.score-tbl tr:last-child td { border-bottom: none; }
.score-tbl .num { text-align: right; white-space: nowrap; }
.score-tbl .bar-col { width: 120px; }
.sec-hdr td { font-size: 11px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); background: #0f131a; padding: 7px 14px; border-top: 1px solid var(--line); }
.axis-row { cursor: pointer; }
.axis-row:hover { background: var(--surface2); }
.dim-name { font-weight: 600; color: var(--text); }
.sub-row { cursor: pointer; font-size: 12.5px; background: var(--surface); }
.sub-row:hover { background: var(--surface2); }
.sub-row .indent { padding-left: 32px; color: var(--muted); position: relative; }
.sub-row .indent::before { content: ""; position: absolute; left: 18px; top: 0; bottom: 0; width: 2px; background: var(--line); }
.bar { height: 6px; background: #232a35; border-radius: 3px; overflow: hidden; }
.bar-fill { height: 100%; border-radius: 3px; }
.bar-fill.ok { background: var(--ok); }
.bar-fill.warn { background: var(--warn); }
.bar-fill.fail { background: var(--fail); }

/* Tabs & Toolbar */
.tabs { display: flex; flex-wrap: wrap; gap: 2px; border-bottom: 1px solid var(--line); margin-bottom: 14px; }
.tab { background: none; border: none; border-bottom: 2px solid transparent; color: var(--muted); padding: 8px 11px; font-size: 12.5px; cursor: pointer; font-weight: 500; white-space: nowrap; }
.tab:hover { color: var(--text); }
.tab.active { color: var(--text); border-bottom-color: var(--accent); font-weight: 600; }
.tab .cnt { font-family: ui-monospace, monospace; font-size: 11px; color: var(--muted); margin-left: 4px; }
.toolbar { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 10px; margin-bottom: 14px; position: sticky; top: 0; background: var(--bg); padding: 8px 0; z-index: 10; border-bottom: 1px solid var(--line); }
.group-chips, .toolbar-actions, .btn-row { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
.chip { background: var(--surface); color: var(--muted); border: 1px solid var(--line); border-radius: 4px; padding: 3px 9px; font-size: 12px; cursor: pointer; }
.chip.active { color: var(--text); border-color: var(--accent); background: var(--surface2); }
.search { background: var(--surface); color: var(--text); border: 1px solid var(--line); border-radius: 4px; padding: 5px 9px; font-size: 12.5px; min-width: 220px; }
.btn { background: var(--surface2); color: var(--text); border: 1px solid var(--line); border-radius: 4px; padding: 4px 10px; font-size: 12px; cursor: pointer; }
.btn:hover { border-color: var(--accent); }
.btn.approve-all { color: var(--ok); border-color: rgba(70,195,123,0.45); }
.btn.is-approved { color: var(--muted); }

/* Cases */
.cards { display: flex; flex-direction: column; gap: 12px; }
.card { border: 1px solid var(--line); border-radius: 6px; background: var(--surface); overflow: hidden; }
.card-head { display: flex; justify-content: space-between; align-items: flex-start; gap: 12px; padding: 10px 14px; border-bottom: 1px solid var(--line); flex-wrap: wrap; }
.card-title-row { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.card-title-row h3 { margin: 0; font-size: 14px; font-weight: 600; }
.card-desc { margin: 4px 0 0; color: var(--muted); font-size: 12.5px; }
.waiver-note { margin: 4px 0 0; font-size: 12px; color: var(--warn); }
.rev-tag { font-family: ui-monospace, monospace; font-size: 11px; padding: 1px 6px; border-radius: 3px; border: 1px solid var(--line); white-space: nowrap; display: inline-block; }
.rev-ok { color: var(--ok); border-color: rgba(70,195,123,0.35); }
.rev-warn { color: var(--warn); border-color: rgba(224,168,56,0.45); }
.rev-info { color: var(--info); border-color: rgba(122,179,255,0.45); }
.rev-fail { color: var(--fail); border-color: rgba(240,96,96,0.55); }
pre.code { margin: 0; padding: 11px 14px; background: #0a0d12; overflow-x: auto; font-size: 12.5px; line-height: 1.5; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }
.diff-hdr { color: var(--muted); font-weight: 600; }
.diff-hunk { color: #73c0de; }
.diff-add { background: rgba(70,195,123,0.14); color: #b7f5cf; display: inline-block; width: 100%; }
.diff-del { background: rgba(240,96,96,0.14); color: #ffd4d4; display: inline-block; width: 100%; }
.diff-ctx { color: var(--muted); }
.tok-comment { color: #7d8799; font-style: italic; }
.tok-kw { color: #f28b82; font-weight: 600; }
.tok-ty { color: #8ab4f8; }
.tok-ctor { color: #f6b26b; }
.tok-num, .tok-str { color: #a8d8ff; }
.tok-arrow { color: #c59cf8; font-weight: 600; }
.tok-op { color: #8ab4f8; }
.card-foot { padding: 8px 14px; border-top: 1px solid var(--line); background: var(--surface2); display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 10px; font-size: 12px; }

/* Data tables, warning/failure callouts & uniform collapsible bars */
.data-tbl { width: 100%; border-collapse: collapse; border: 1px solid var(--line); background: var(--surface); margin-bottom: 16px; font-size: 12.5px; }
.data-tbl th, .data-tbl td { padding: 7px 11px; border-bottom: 1px solid var(--line); text-align: left; }
.data-tbl th { background: var(--surface2); color: var(--muted); font-size: 11.5px; font-weight: 600; }
.data-tbl .num { text-align: right; }
.gap-row.jumpable { cursor: pointer; }
.gap-row.jumpable:hover { background: var(--surface2); }
.warn-box { border: 1px solid rgba(224,168,56,0.42); border-left: 3px solid var(--warn); border-radius: 5px; background: rgba(224,168,56,0.05); margin-bottom: 16px; overflow: hidden; }
.warn-hdr { padding: 8px 12px; font-size: 13px; font-weight: 600; color: var(--warn); background: rgba(224,168,56,0.10); border-bottom: 1px solid rgba(224,168,56,0.28); }
.fail-box { border: 1px solid rgba(240,96,96,0.45); border-left: 3px solid var(--fail); border-radius: 5px; background: rgba(240,96,96,0.05); margin-bottom: 16px; overflow: hidden; }
.fail-box pre { padding: 0 12px; white-space: pre-wrap; overflow-wrap: anywhere; }
.fail-hdr { padding: 8px 12px; font-size: 13px; font-weight: 600; color: var(--fail); background: rgba(240,96,96,0.10); border-bottom: 1px solid rgba(240,96,96,0.28); }
.warn-box .data-tbl, .fail-box .data-tbl { margin-bottom: 0; border: none; background: transparent; }
.tbl-warn { border-left: 3px solid var(--warn); }
.tbl-warn tbody tr { background: rgba(224,168,56,0.035); }
.tbl-fail { border-left: 3px solid var(--fail); }
.tbl-fail tbody tr { background: rgba(240,96,96,0.035); }
details.fold-bar { border: 1px solid rgba(38,46,57,0.7); border-radius: 5px; background: transparent; margin-bottom: 14px; overflow: hidden; }
details.fold-bar.fold-ok { border-left: 2px solid rgba(70,195,123,0.45); }
details.fold-bar.fold-warn { border-left: 2px solid rgba(224,168,56,0.55); }
details.fold-bar.fold-fail { border-left: 2px solid rgba(240,96,96,0.65); }
details.fold-bar > summary { list-style: none; display: flex; justify-content: space-between; align-items: center; padding: 6px 11px; cursor: pointer; background: transparent; color: var(--muted); font-size: 12px; font-weight: 400; user-select: none; }
details.fold-bar > summary:hover, details.fold-bar[open] > summary { color: var(--text); background: rgba(25,32,41,0.45); }
details.fold-bar > summary::-webkit-details-marker { display: none; }
details.fold-bar > summary::before { content: "\25B8"; display: inline-block; margin-right: 7px; color: var(--muted); opacity: 0.7; transition: transform 0.12s ease; }
details.fold-bar[open] > summary::before { transform: rotate(90deg); opacity: 1; }
details.fold-bar > summary .fold-ico { margin-right: 7px; font-size: 11.5px; opacity: 0.85; }
details.fold-bar > summary .fold-title { flex: 1; }
details.fold-bar > summary .fold-hint { font-size: 11px; color: var(--muted); opacity: 0.7; font-family: ui-monospace, monospace; }
details.fold-bar[open] > summary .fold-hint { display: none; }
details.fold-bar > .data-tbl { margin-bottom: 0; border: none; border-top: 1px solid var(--line); }
details { margin-bottom: 14px; }
summary { cursor: pointer; color: var(--muted); padding: 6px 0; font-size: 12.5px; }
.empty-note { padding: 14px; border: 1px solid var(--line); border-radius: 6px; color: var(--ok); background: var(--surface); }
.hidden { display: none !important; }
.toast { position: fixed; bottom: 20px; right: 20px; background: var(--surface2); color: var(--text); border: 1px solid var(--accent); padding: 9px 14px; border-radius: 6px; font-size: 12.5px; z-index: 999; max-width: 560px; }
"#;

const JS: &str = r##"
let activePanel = INITIAL_PANEL;
let activeGroup = "all";
let activeStatus = "all";
let activeGapSev = "all";
let allFull = false;

const tabs = document.querySelectorAll(".tab");
const panelCases = document.getElementById("panel-cases");
const panelMap = {
  "gaps": document.getElementById("panel-gaps"),
  "review": panelCases,
  "all-cases": panelCases,
  "coverage": document.getElementById("panel-coverage"),
  "mutations": document.getElementById("panel-mutations"),
  "proofs": document.getElementById("panel-proofs"),
  "waivers": document.getElementById("panel-waivers"),
};
const cards = Array.from(document.querySelectorAll(".card, .case-row"));
const gapRows = Array.from(document.querySelectorAll(".gap-row"));
const searchEl = document.getElementById("case-search");
const gapSearchEl = document.getElementById("gap-search");
const emptyBanner = document.getElementById("empty-review-banner");

function showToast(msg) {
  const t = document.getElementById("toast");
  t.textContent = msg;
  t.classList.remove("hidden");
  clearTimeout(window.__toastTimer);
  window.__toastTimer = setTimeout(() => t.classList.add("hidden"), 4000);
}

function setPanel(name) {
  if (!panelMap[name]) return;
  activePanel = name;
  tabs.forEach(b => b.classList.toggle("active", b.dataset.panel === name));
  Object.values(panelMap).forEach(el => el.classList.add("hidden"));
  panelMap[name].classList.remove("hidden");
  if (name === "review" || name === "all-cases") applyFilters();
  if (name === "gaps") applyGapFilters();
}

function searchText(c) {
  c.dataset.search ??= c.textContent.toLowerCase();
  return c.dataset.search;
}

function applyGapFilters() {
  if (!gapRows.length) return;
  const q = gapSearchEl ? gapSearchEl.value.trim().toLowerCase() : "";
  gapRows.forEach(r => {
    const sevOk = activeGapSev === "all" || r.dataset.sev === activeGapSev;
    const qOk = !q || searchText(r).includes(q);
    r.classList.toggle("hidden", !(sevOk && qOk));
  });
}

function applyFilters() {
  const q = searchEl.value.trim().toLowerCase();
  let visible = 0;
  let needsRev = 0;
  cards.forEach(c => {
    const pending = c.dataset.needsReview === "1";
    if (pending) needsRev++;
    const panelOk = activePanel === "all-cases" || pending;
    const grpOk = activeGroup === "all" || c.dataset.group === activeGroup;
    const stOk = activeStatus === "all" || c.dataset.status === activeStatus;
    const qOk = !q || searchText(c).includes(q);
    const show = panelOk && grpOk && stOk && qOk;
    c.classList.toggle("hidden", !show);
    if (show) visible++;
  });
  document.getElementById("needs-rev-n").textContent = String(needsRev);
  emptyBanner.classList.toggle("hidden", !(activePanel === "review" && visible === 0 && !q && activeStatus === "all"));
}

tabs.forEach(b => b.addEventListener("click", () => setPanel(b.dataset.panel)));
document.querySelectorAll(".help-wrap").forEach(h => h.addEventListener("click", (e) => {
  e.stopPropagation();
  const wasOpen = h.classList.contains("open");
  document.querySelectorAll(".help-wrap.open").forEach(x => x.classList.remove("open"));
  if (!wasOpen) h.classList.add("open");
}));
document.addEventListener("click", () => {
  document.querySelectorAll(".help-wrap.open").forEach(x => x.classList.remove("open"));
});
document.querySelectorAll("[data-jump]").forEach(el => el.addEventListener("click", () => {
  setPanel(el.dataset.jump);
  const anchor = el.dataset.anchor && document.getElementById(el.dataset.anchor);
  if (anchor && anchor.tagName === "DETAILS") anchor.open = true;
  (anchor || document.querySelector(".tabs")).scrollIntoView({ behavior: "smooth", block: "start" });
}));
document.querySelectorAll("#case-groups .chip").forEach(ch => ch.addEventListener("click", () => {
  activeGroup = ch.dataset.group;
  document.querySelectorAll("#case-groups .chip").forEach(x => x.classList.toggle("active", x === ch));
  applyFilters();
}));
document.querySelectorAll("#case-statuses .chip").forEach(ch => ch.addEventListener("click", () => {
  activeStatus = ch.dataset.status;
  document.querySelectorAll("#case-statuses .chip").forEach(x => x.classList.toggle("active", x === ch));
  applyFilters();
}));
document.querySelectorAll("#gap-severities .chip").forEach(ch => ch.addEventListener("click", () => {
  activeGapSev = ch.dataset.sev;
  document.querySelectorAll("#gap-severities .chip").forEach(x => x.classList.toggle("active", x === ch));
  applyGapFilters();
}));
searchEl.addEventListener("input", applyFilters);
if (gapSearchEl) gapSearchEl.addEventListener("input", applyGapFilters);

cards.forEach(c => {
  const tbtn = c.querySelector(".toggle-view");
  if (!tbtn) return;
  tbtn.addEventListener("click", () => {
    const diffEl = c.querySelector(".diff-view");
    const fullEl = c.querySelector(".full-view");
    const showingDiff = tbtn.dataset.mode === "diff";
    diffEl.classList.toggle("hidden", showingDiff);
    fullEl.classList.toggle("hidden", !showingDiff);
    tbtn.dataset.mode = showingDiff ? "full" : "diff";
    tbtn.textContent = showingDiff ? "Diff only" : "Full source";
  });
});

document.getElementById("toggle-all-source").addEventListener("click", (e) => {
  allFull = !allFull;
  e.target.textContent = allFull ? "Collapse to diffs" : "Expand source";
  cards.forEach(c => {
    const tbtn = c.querySelector(".toggle-view");
    if (!tbtn) return;
    c.querySelector(".diff-view").classList.toggle("hidden", allFull);
    c.querySelector(".full-view").classList.toggle("hidden", !allFull);
    tbtn.dataset.mode = allFull ? "full" : "diff";
    tbtn.textContent = allFull ? "Diff only" : "Full source";
  });
});

function shQuote(s) {
  return "'" + String(s).replace(/'/g, "'\\''") + "'";
}

async function submitReview(action, ids, reason) {
  if (!SERVE_MODE) {
    const argv = ["kayo", "review", shQuote(TARGET_MANIFEST), shQuote(action)];
    if (action === "waive" && reason) argv.push("--reason", shQuote(reason));
    argv.push("--");
    const cmd = argv.concat(ids.map(shQuote)).join(" ");
    try { await navigator.clipboard.writeText(cmd); showToast("Copied: " + cmd); }
    catch { prompt("Run to update REVIEW.toml:", cmd); }
    return;
  }
  const resp = await fetch("/api/review", {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      "X-Kayo-Review-Token": REVIEW_CSRF_TOKEN,
    },
    body: JSON.stringify({ action, ids, reason: reason || null }),
  });
  if (!resp.ok) { showToast("Error: " + await resp.text()); return; }
  const data = await resp.json();
  ids.forEach(id => {
    const card = cards.find(c => c.dataset.id === id);
    if (!card || !card.matches(".card")) return;
    const pill = card.querySelector(".rev-tag");
    const abtn = card.querySelector(".approve-btn");
    if (action === "approve") {
      card.dataset.review = "approved";
      card.dataset.needsReview = "0";
      pill.className = "rev-tag rev-ok";
      pill.textContent = "approved";
      abtn.className = "btn approve-btn is-approved";
      abtn.textContent = "Approved";
    } else if (action === "waive") {
      card.dataset.review = "waived";
      card.dataset.needsReview = "0";
      pill.className = "rev-tag rev-warn";
      pill.textContent = "waived";
    } else if (action === "revoke") {
      card.dataset.review = "new";
      card.dataset.needsReview = "1";
      pill.className = "rev-tag rev-info";
      pill.textContent = "new";
      abtn.className = "btn approve-btn approve-all";
      abtn.textContent = "Approve";
    }
  });
  applyFilters();
  showToast(data.message || `Updated REVIEW.toml (${ids.length})`);
}

document.querySelectorAll(".approve-btn").forEach(b => b.addEventListener("click", () => submitReview("approve", [b.dataset.id])));
document.querySelectorAll(".waive-btn").forEach(b => b.addEventListener("click", () => {
  const reason = prompt(`Mandatory waiver reason for ${b.dataset.id}:`);
  if (reason && reason.trim()) submitReview("waive", [b.dataset.id], reason.trim());
}));
document.querySelectorAll(".revoke-btn").forEach(b => b.addEventListener("click", () => submitReview("revoke", [b.dataset.id])));
document.getElementById("approve-visible-btn").addEventListener("click", () => {
  const ids = cards.filter(c => c.matches(".card") && !c.classList.contains("hidden") && c.dataset.needsReview === "1").map(c => c.dataset.id);
  if (ids.length === 0) { showToast("No unapproved visible cases."); return; }
  submitReview("approve", ids);
});

setPanel(INITIAL_PANEL);
"##;

#[cfg(test)]
mod tests {
    use super::{highlight_kayo, render_cases, script_json_string};
    use crate::lang::audit::review::{CaseReviewInfo, CaseReviewStatus};
    use crate::lang::audit::{CaseAuditEntry, LegCell, LegCellStatus};
    use std::collections::BTreeMap;

    const SOURCE_MARKER: &str = "UNIQUE_SOURCE_MARKER";

    /// Passing cases outside `[review].domain`, each with a 5 KB source.
    fn passing_cases(count: usize) -> Vec<CaseAuditEntry> {
        let source = format!("// {SOURCE_MARKER}\n{}", "fn f() -> Int { 1 }\n".repeat(250));
        (0..count)
            .map(|i| CaseAuditEntry {
                id: format!("regression/case-{i:04}"),
                path: format!("corpus/regression/case-{i:04}.kayo"),
                group_key: "regression".to_owned(),
                group_label: "Regression".to_owned(),
                description: "A regression case".to_owned(),
                outcome_kind: "finished".to_owned(),
                outcome_summary: format!("native=finished:int({i}) {}", "x".repeat(4096)),
                legs: crate::lang::compare::CompareLeg::CANONICAL
                    .iter()
                    .map(|leg| {
                        let cell = LegCell {
                            status: LegCellStatus::Agree,
                            output: None,
                            detail: None,
                        };
                        (leg.as_str().to_owned(), cell)
                    })
                    .collect(),
                parity_ok: true,
                mutants_killed: Vec::new(),
                mutants_survived: Vec::new(),
                rule_hits: BTreeMap::new(),
                review: CaseReviewInfo::not_tracked(),
                source: source.clone(),
            })
            .collect()
    }

    fn render(cases: &[CaseAuditEntry]) -> String {
        let mut out = String::new();
        render_cases(&mut out, cases, false);
        out
    }

    #[test]
    fn large_corpora_list_passing_unreviewed_cases_without_source() {
        let mut cases = passing_cases(1_000);
        let html = render(&cases);
        assert!(html.len() < 1024 * 1024, "{} bytes", html.len());
        assert!(!html.contains(SOURCE_MARKER));
        assert_eq!(html.matches("class=\"case-row\"").count(), 1_000);

        cases[7].parity_ok = false;
        cases[7].legs.get_mut("native").expect("native").status = LegCellStatus::Disagree;
        cases[8].outcome_kind = "gap".to_owned();
        cases[9].review.status = CaseReviewStatus::New;
        let html = render(&cases);
        for (index, full) in [(6, false), (7, true), (8, true), (9, true)] {
            let card = format!("<article class=\"card\" data-id=\"regression/case-{index:04}\"");
            assert_eq!(html.contains(&card), full, "{index}");
        }
        assert_eq!(html.matches(SOURCE_MARKER).count(), 3, "one copy per full card");
        assert_eq!(html.matches("class=\"case-row\"").count(), 997);
    }

    #[test]
    fn a_full_scale_corpus_stays_below_five_mebibytes_when_every_case_needs_a_card() {
        let html = render(&passing_cases(5_769));
        assert!(html.len() < 5 * 1024 * 1024, "{} bytes", html.len());
        eprintln!("rows only: {} bytes", html.len());
        let mut cases = passing_cases(5_769);
        for case in &mut cases {
            case.review.status = CaseReviewStatus::New;
        }
        let html = render(&cases);
        assert!(html.len() < 5 * 1024 * 1024, "{} bytes", html.len());
        eprintln!("rows and cards: {} bytes", html.len());
        assert!(html.contains("<article"));
    }

    #[test]
    fn small_corpora_keep_full_cards_but_not_source_in_the_search_text() {
        let html = render(&passing_cases(3));
        assert_eq!(html.matches("<article").count(), 3);
        assert_eq!(html.matches(SOURCE_MARKER).count(), 3);
        assert!(!html.contains(&SOURCE_MARKER.to_lowercase()));
    }

    #[test]
    fn highlight_kayo_handles_non_ascii_without_panicking() {
        let lambda = highlight_kayo("(λx. x)");
        assert!(lambda.contains('λ'));
        let arrow = highlight_kayo("a→b");
        assert!(arrow.contains('→'));
        let mixed = highlight_kayo("λ->→::é..");
        assert!(mixed.contains("tok-arrow"));
        assert!(mixed.contains('é'));
    }

    #[test]
    fn script_json_string_cannot_close_script_element() {
        let s = script_json_string("</script><script>alert(1)</script>&");
        assert!(!s.contains('<'));
        assert!(!s.contains('>'));
        assert!(!s.contains('&'));
        let back: String = serde_json::from_str(&s).expect("valid JSON");
        assert_eq!(back, "</script><script>alert(1)</script>&");
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end fixture asserting all newly wired HTML report panels")]
    fn renders_worklist_gate_failures_plan_transforms_grammar_fuzz_fmt_rich_waived_props_and_orphans() {
        use crate::lang::audit::grammar_fuzz::{GrammarFuzzSummary, LegProbeCounts};
        use crate::lang::audit::{
            AuditReport, AxisScore, FmtCompletenessSummary, FlowPropertyResult, GapItem,
            GapSeverity, ObligationRow, PhaseTimingsMs, ProofAuditSummary, PropertyRelation,
            SpecCoverageReport, TransformAuditSummary,
        };
        use crate::lang::coverage::RichCaseCoverage;
        use crate::lang::hillclimb::MutationKillReport;

        let mut rich = RichCaseCoverage::default();
        rich.fn_hits.insert("f".to_owned(), 3);
        rich.branch_hits.insert("if::rule::M::step#0::then".to_owned(), 2);
        rich.branch_hits.insert("prim::fn::f#0::div::trap".to_owned(), 1);
        rich.call_edges_hit.insert("call_edge::a->b".to_owned());

        let mut gf_legs = BTreeMap::new();
        gf_legs.insert(
            "native".to_owned(),
            LegProbeCounts {
                attempted: 10,
                finished: 9,
                refused: 1,
                skipped: 0,
                unfinished: 0,
            },
        );
        let mut case = passing_cases(1).pop().expect("case");
        case.legs.remove("symbolic");
        case.rule_hits.insert("M::step".to_owned(), 4);

        let report = AuditReport {
            phase_timings_ms: Some(Box::new(PhaseTimingsMs {
                flow_ms: 120,
                auto_mutations_ms: 880,
                total_ms: 1000,
                ..PhaseTimingsMs::default()
            })),
            plan: None,
            canonical_legs: Vec::new(),
            cache_hits: 7,
            cache_misses: 2,
            title: "Test Spec".to_owned(),
            target: "hillclimb.toml".to_owned(),
            review_ledger_path: "REVIEW.toml".to_owned(),
            projection_label: "result (end)".to_owned(),
            mode: "spec-flow".to_owned(),
            git_head: Some("abc1234".to_owned()),
            soundness_ok: true,
            soundness_failures: Vec::new(),
            gate_ok: false,
            gate_failures: vec!["require_fmt_completeness unmet".to_owned()],
            subjects: Vec::new(),
            axes: vec![
                AxisScore::build("coverage", "semantic-depth-coverage", "Semantic Coverage", false, 3, 0, 0, 1, "coverage"),
                AxisScore::build("checks", "transforms", "Digest & Blast-Radius Invariants", false, 5, 0, 0, 0, "gaps"),
            ],
            gaps: vec![GapItem {
                severity: GapSeverity::Coverage,
                axis: "fmt-completeness".to_owned(),
                id: "fmt-pair:a->b".to_owned(),
                file: Some("hillclimb.toml".to_owned()),
                summary: "Missing spacing pair".to_owned(),
                action: "Add corpus case".to_owned(),
            }],
            coverage: SpecCoverageReport {
                obligations: vec![ObligationRow {
                    id: "fuzz-01".to_owned(),
                    category: "Fuzz".to_owned(),
                    description: "Found edge case".to_owned(),
                    reached: true,
                    matched: vec!["case:c1".to_owned()],
                    missing: Vec::new(),
                    soundness_faults: Vec::new(),
                    witness_cases: vec!["c1".to_owned()],
                    pin_all_witnesses: false,
                    found_by: Some("kayo fuzz".to_owned()),
                    rationale: Some("Adapter dropped field".to_owned()),
                }],
                rich: Some(Box::new(rich)),
                uncovered_semantic: vec!["fn_if::f#0::else".to_owned()],
                ..SpecCoverageReport::default()
            },
            mutations: Box::new(MutationKillReport::default()),
            curated_mutations: None,
            properties: vec![
                FlowPropertyResult {
                    name: "waived_prop".to_owned(),
                    description: "known diff".to_owned(),
                    projection: "result".to_owned(),
                    relation: PropertyRelation::EquivalentOutputs,
                    cases: vec!["a".to_owned(), "b".to_owned()],
                    holds: false,
                    waived: true,
                    xpass: false,
                    failures: vec!["a != b".to_owned()],
                },
                FlowPropertyResult {
                    name: "xpass_prop".to_owned(),
                    description: "stale waiver".to_owned(),
                    projection: "result".to_owned(),
                    relation: PropertyRelation::DistinctOutputs,
                    cases: vec!["a".to_owned(), "b".to_owned()],
                    holds: false,
                    waived: false,
                    xpass: true,
                    failures: vec!["now holds".to_owned()],
                },
            ],
            checks: Vec::new(),
            spec_properties: Vec::new(),
            proofs: ProofAuditSummary::default(),
            cases: vec![case],
            orphan_review_ids: vec!["deleted-case".to_owned()],
            transforms: Some(TransformAuditSummary {
                world1_decls_hashed: 11,
                case_depsets_recorded: 4,
                checks_passed: 5,
                checks_total: 5,
                failures: Vec::new(),
            }),
            grammar_fuzz: Some(Box::new(GrammarFuzzSummary {
                total_probes: 10,
                passed: 10,
                failed: 0,
                finished_probes: 9,
                legs: gf_legs,
                grammars_checked: vec!["G".to_owned()],
                failures: Vec::new(),
                skipped_probes: 0,
                skipped: Vec::new(),
            })),
            fmt_completeness: Some(Box::new(FmtCompletenessSummary {
                mode: "grammar:G".to_owned(),
                dirty_transform_cases: 2,
                constructs_hit: 4,
                constructs_total: 5,
                missing_constructs: vec!["Expr::Call".to_owned()],
                metamorphic_passed: 7,
                metamorphic_total: 9,
                metamorphic_failures: vec!["comment-side failed".to_owned()],
                metamorphic_inconclusive: vec!["metamorphic::steerable: inconclusive: 0 probes evaluated".to_owned()],
                ..FmtCompletenessSummary::default()
            })),
            prune: None,
            refinement_adequacy: vec![crate::lang::audit::connected::RefinementAdequacyRow {
                refinement: "ImplRefinesSpec".to_owned(),
                impl_ty: "Impl".to_owned(),
                spec_ty: "Spec".to_owned(),
                complete: true,
                gates: vec![crate::lang::audit::connected::RefinementGateRow {
                    gate: "Q0".to_owned(),
                    status: "passed".to_owned(),
                    detail: "observations distinct".to_owned(),
                    witness: None,
                    blame: None,
                }],
            }],
            crash_dst: Some(Box::new(crate::lang::audit::connected::CrashDstAuditSummary {
                status: "passed".to_owned(),
                coverage: "Sampled".to_owned(),
                images_checked: 5,
                passed_images: 4,
                failed_images: 0,
                undecided_images: 1,
                refinements: vec![crate::lang::audit::connected::CrashDstRefinementRow {
                    refinement: "ImplRefinesSpec".to_owned(),
                    impl_machine: "Impl".to_owned(),
                    spec_machine: "Spec".to_owned(),
                    status: "passed".to_owned(),
                    coverage: "Sampled".to_owned(),
                    traces_checked: 1,
                    images_checked: 5,
                    passed_images: 4,
                    undecided_images: 1,
                    depth1_images: 3,
                    depth2_images: 2,
                    failures: Vec::new(),
                    notes: Vec::new(),
                }],
            })),
            campaigns: vec![
                crate::lang::campaign::CampaignFreshnessRow {
                    kind: crate::lang::campaign::CampaignKind::Fuzz,
                    applicable_reason: "1 machine(s) declared".to_owned(),
                    gated: false,
                    freshness: crate::lang::campaign::CampaignFreshness::Fresh,
                    stale_reason: None,
                    holds: true,
                    receipt: Some(crate::lang::campaign::CampaignReceipt {
                        schema: crate::lang::campaign::CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
                        kind: crate::lang::campaign::CampaignKind::Fuzz,
                        spec_world1_digest: "0123456789abcdef".to_owned(),
                        subject_or_adapter: Some("native".to_owned()),
                        status: crate::lang::campaign::CampaignStatus::Clean,
                        trials: Some(100),
                        steps: Some(50),
                        seed: Some(0),
                        max_exponent_tenths: None,
                        crash_depth: None,
                        summary: "100 trace(s), 0 finding(s)".to_owned(),
                        findings_preview: Vec::new(),
                        recorded_at_unix: 1_700_000_000,
                    }),
                    violations: Vec::new(),
                    command_hint: "kayo fuzz hillclimb.toml".to_owned(),
                },
                crate::lang::campaign::CampaignFreshnessRow {
                    kind: crate::lang::campaign::CampaignKind::Cliffs,
                    applicable_reason: "1 fn(s) declared".to_owned(),
                    gated: false,
                    freshness: crate::lang::campaign::CampaignFreshness::Stale,
                    stale_reason: Some(crate::lang::campaign::CampaignStaleReason::ToolchainChanged),
                    holds: true,
                    receipt: Some(crate::lang::campaign::CampaignReceipt {
                        schema: crate::lang::campaign::CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
                        kind: crate::lang::campaign::CampaignKind::Cliffs,
                        spec_world1_digest: "blake3:0123456789abcdef".to_owned(),
                        subject_or_adapter: None,
                        status: crate::lang::campaign::CampaignStatus::Findings { count: 1 },
                        trials: None,
                        steps: None,
                        seed: Some(0),
                        max_exponent_tenths: Some(21),
                        crash_depth: None,
                        summary: "1 function(s) measured, 1 cliff(s) [failed]".to_owned(),
                        findings_preview: vec!["CLIFF in `slow` (budget = { call_fuel = 999 })".to_owned()],
                        recorded_at_unix: 1_700_000_000,
                    }),
                    violations: Vec::new(),
                    command_hint: "kayo fuzz hillclimb.toml --cliffs".to_owned(),
                },
            ],
        };

        let html = super::render_audit_html(&report, false);
        assert!(!html.contains("class=\"alert-bar\""));
        assert!(!html.contains("class=\"gate-bar\""));
        assert!(html.contains("id=\"sec-blockers\""));
        assert!(html.contains("require_fmt_completeness unmet"));
        assert!(html.contains("class=\"gap-row jumpable\""));
        assert!(html.contains("stale (toolchain changed)"));
        assert!(html.contains("CLIFF in `slow`"));
        assert!(html.contains("const INITIAL_PANEL = \"gaps\";"));
        assert!(html.contains("id=\"panel-gaps\""));
        assert!(html.contains("Missing spacing pair"));
        assert!(html.contains("World-1 declarations hashed: <strong>11</strong>"));
        assert!(html.contains("Grammar Cross-Leg Parity — 10 / 10 passed"));
        assert!(html.contains("1 uncovered"));
        assert!(!html.contains("1 Inconclusive"));
        assert!(html.contains("found by kayo fuzz"));
        assert!(html.contains("Adapter dropped field"));
        assert!(html.contains("Rule-body branches (if::rule / arm::rule)"));
        assert!(html.contains("Guarded primitive traps (prim::..::trap)"));
        assert!(html.contains("Expr::Call"));
        assert!(html.contains("comment-side failed"));
        assert!(html.contains("Inconclusive Metamorphic Formatter Operators"));
        assert!(html.contains("Uncovered Semantic Obligations"));
        assert!(html.contains("fn_if::f#0::else"));
        assert!(html.contains("data-anchor=\"sec-transforms\""));
        assert!(html.contains("id=\"sec-refinement-adequacy\""));
        assert!(html.contains("ImplRefinesSpec"));
        assert!(html.contains("id=\"sec-crash-dst\""));
        assert!(html.contains("(4 / 5 crash image(s) passed · 1 undecided · Sampled)"));
        assert!(html.contains("id=\"sec-campaigns\""));
        assert!(html.contains("fresh · clean"));
        assert_eq!(
            super::parse_auto_mutant_tag("fn.re_apply_quant.binop-Add-to-Sub#2").2,
            "Replace `+` with `-`"
        );
        assert!(html.contains("Waived Metamorphic Properties"));
        assert!(html.contains("XPass (stale waive)"));
        assert!(html.contains("Orphaned REVIEW.toml Entries"));
        assert!(html.contains("deleted-case"));
        assert!(html.contains("1 rule(s) hit"));
        assert!(html.contains("CAS <code>7 hit / 2 miss</code>"));
        assert!(!html.contains("data-jump=\"overview\""));

        let hl = highlight_kayo("/* block */ pub transparent fn f(x: F64) -> Nat { x }");
        assert!(hl.contains("tok-comment"));
        assert!(hl.contains("<span class=\"tok-kw\">transparent</span>"));
        assert!(hl.contains("<span class=\"tok-ty\">F64</span>"));
    }

    fn empty_report() -> crate::lang::audit::AuditReport {
        crate::lang::audit::AuditReport {
            phase_timings_ms: None,
            plan: None,
            canonical_legs: Vec::new(),
            cache_hits: 0,
            cache_misses: 0,
            title: "Test Spec".to_owned(),
            target: "hillclimb.toml".to_owned(),
            review_ledger_path: "REVIEW.toml".to_owned(),
            projection_label: "result (end)".to_owned(),
            mode: "spec-flow".to_owned(),
            git_head: None,
            soundness_ok: true,
            soundness_failures: Vec::new(),
            gate_ok: true,
            gate_failures: Vec::new(),
            subjects: Vec::new(),
            axes: Vec::new(),
            gaps: Vec::new(),
            coverage: crate::lang::audit::SpecCoverageReport::default(),
            mutations: Box::default(),
            curated_mutations: None,
            properties: Vec::new(),
            checks: Vec::new(),
            spec_properties: Vec::new(),
            proofs: crate::lang::audit::ProofAuditSummary::default(),
            cases: Vec::new(),
            orphan_review_ids: Vec::new(),
            transforms: None,
            grammar_fuzz: None,
            fmt_completeness: None,
            prune: None,
            refinement_adequacy: Vec::new(),
            crash_dst: None,
            campaigns: Vec::new(),
        }
    }

    #[test]
    fn lean_not_run_does_not_report_an_empty_obligation_set() {
        use crate::lang::audit::LegRunStatus;
        use crate::lang::compare::NotRunReason;

        const EMPTY: &str = "No generated theorem obligations reported.";
        let mut report = empty_report();
        let render = |report: &_| {
            let mut out = String::new();
            super::render_lean_proofs_table(&mut out, report);
            out
        };
        assert!(render(&report).contains(EMPTY));

        report.proofs.lean_status = LegRunStatus::NotRun(NotRunReason::FastMode);
        let html = render(&report);
        assert!(html.contains("NOT RUN"), "{html}");
        assert!(!html.contains(EMPTY), "{html}");
    }

    #[test]
    fn lean_verified_law_with_a_failed_search_is_not_rendered_as_proved() {
        use super::Check;
        use crate::lang::audit::ProofLawRow;

        let mut report = empty_report();
        report.proofs.laws_total = 3;
        report.proofs.laws_unknown = 3;
        report.proofs.laws = ["law_false", "law_error", "law_good"]
            .map(|name| ProofLawRow {
                case_id: "spec".to_owned(),
                law_name: name.to_owned(),
                discharge: Some(format!("verified by Proofs.{name}")),
                status: "unknown".to_owned(),
                detail: String::new(),
            })
            .to_vec();
        report.proofs.lean_checks = BTreeMap::from([
            (
                "spec::law_false".to_owned(),
                Check::Falsified {
                    witness: "x = 41".to_owned(),
                    shrink_steps: 0,
                    seed: "0".to_owned(),
                },
            ),
            (
                "spec::law_error".to_owned(),
                Check::Error {
                    message: "search crashed".to_owned(),
                },
            ),
            ("spec::law_good".to_owned(), Check::Passed { tests: 10 }),
        ]);

        let mut html = String::new();
        super::render_proofs_panel(&mut html, &report);
        let row = |name: &str| {
            html.lines()
                .find(|l| l.contains(&format!("<td><code>{name}</code></td>")))
                .unwrap_or_else(|| panic!("no row for {name}: {html}"))
        };
        assert!(row("law_false").contains("c-fail\">falsified (search)"), "{html}");
        assert!(row("law_false").contains("x = 41"), "{html}");
        assert!(row("law_error").contains("c-fail\">search-error"), "{html}");
        assert!(row("law_error").contains("search crashed"), "{html}");
        assert!(row("law_good").contains("c-ok\">proved (Lean 4)"), "{html}");
        assert!(html.contains("1 proved (0 Z3 · 1 Lean 4) · 0 refuted · 2 unknown"), "{html}");
    }

    #[test]
    fn rejected_waivers_are_not_rendered_as_active() {
        use crate::lang::audit::patterns::{WaiverScope, WaiverSpec, reconcile_waivers};
        use crate::lang::core_hash::hub_interface_digest;
        use std::collections::BTreeSet;

        let core = crate::lang::elaborate_spec(
            "fn helper(x: Int) -> Int { x }\nfn hub(x: Int) -> Int { helper(x) }\n",
        )
        .expect("elaborate");
        let item = |id: &str, law: Option<&str>| WaiverSpec {
            item: Some(id.to_owned()),
            law: law.map(str::to_owned),
            reason: "r".to_owned(),
            ..WaiverSpec::default()
        };
        let hub = |target: &str, law: Option<&str>, digest: Option<String>| WaiverSpec {
            scope: WaiverScope::Hub,
            family: Some("call_edges".to_owned()),
            target: Some(target.to_owned()),
            law: law.map(str::to_owned),
            digest,
            reason: "r".to_owned(),
            ..WaiverSpec::default()
        };
        let live = |target: &str| Some(hub_interface_digest(&core, "call_edges", target));
        let waivers = [
            item("fn::ok", None),
            item("fn::typo", None),
            item("fn::bad_law", Some("no_such_law")),
            item("fn::covered", None),
            hub("hub", None, live("hub")),
            hub("helper", Some("no_such_law"), live("helper")),
            hub("missing", None, live("missing")),
            hub("stale", None, None),
        ];
        let universe = ["fn::ok", "fn::bad_law", "fn::covered"].map(str::to_owned).into();
        let hits = BTreeSet::from(["fn::covered".to_owned()]);
        let (_, rows, failures) = reconcile_waivers(&core, &waivers, &universe, &hits, &[], &[]);
        let mut report = empty_report();
        report.coverage.waivers = rows;
        report.gate_ok = false;
        report.gate_failures = failures;

        let html = super::render_audit_html(&report, false);
        for (id, state) in [
            ("fn::ok", "c-ok\">active"),
            ("fn::typo", "c-fail\">rejected"),
            ("fn::bad_law", "c-fail\">rejected"),
            ("fn::covered", "c-fail\">auto-lapsed"),
            ("hub:call_edges:hub", "c-ok\">active"),
            ("hub:call_edges:helper", "c-fail\">rejected"),
            ("hub:call_edges:missing", "c-fail\">rejected"),
            ("hub:call_edges:stale", "c-fail\">stale-digest"),
        ] {
            let row = html
                .lines()
                .find(|l| l.contains(&format!("<tr><td><code>{id}</code></td><td class=\"mono\">")))
                .unwrap_or_else(|| panic!("no waiver row for {id}"));
            assert!(row.contains(state), "{id}: {row}");
        }
    }
}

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
    AuditReport, AxisScore, AxisStatus, CaseAuditEntry, CaseKind, LegCellStatus, LegRunStatus,
    PropertyRelation, SubjectRow,
};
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

    // Hard red soundness alert (only shown when soundness_ok == false)
    if !report.soundness_ok {
        out.push_str("<div class=\"alert-bar\">\n  <div class=\"container\">\n");
        out.push_str("    <strong>Soundness failure</strong> — resolve before sign-off:\n    <ul>\n");
        for msg in &report.soundness_failures {
            let _ = writeln!(out, "      <li>{}</li>", esc(msg));
        }
        out.push_str("    </ul>\n  </div>\n</div>\n");
    }

    // Crisp neutral top bar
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
    let _ = writeln!(
        out,
        "      <span class=\"tag {}\">soundness: {}</span>",
        if report.soundness_ok { "ok" } else { "fail" },
        if report.soundness_ok { "ok" } else { "fail" }
    );
    let _ = writeln!(
        out,
        "      <span class=\"tag {}\">gate: {}</span>",
        if report.gate_ok { "ok" } else { "fail" },
        if report.gate_ok { "pass" } else { "fail" }
    );
    out.push_str("    </div>\n  </div>\n</header>\n");

    out.push_str("<main class=\"container\">\n");

    // Unified Scorecard Table (first-principles typographic ledger!)
    render_scorecard_table(&mut out, report);

    // Navigation Tabs (default: Needs Review!)
    out.push_str("<nav class=\"tabs\">\n");
    let _ = writeln!(
        out,
        "  <button class=\"tab active\" data-panel=\"review\">Needs Review <span class=\"cnt\" id=\"needs-rev-n\">{needs_review_count}</span></button>"
    );
    let _ = writeln!(
        out,
        "  <button class=\"tab\" data-panel=\"all-cases\">All Cases <span class=\"cnt\">{}</span></button>",
        report.cases.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"tab\" data-panel=\"coverage\">Coverage <span class=\"cnt\">{} rules · {} obligations</span></button>",
        report.coverage.rules.len(),
        report.coverage.obligations.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"tab\" data-panel=\"mutations\">Mutations &amp; Kills <span class=\"cnt\">{}/{} killed</span></button>",
        report.mutations.killed, report.mutations.total
    );
    let _ = writeln!(
        out,
        "  <button class=\"tab\" data-panel=\"proofs\">Formal Proofs <span class=\"cnt\">{} Z3 laws · Lean {} · {} grammars</span></button>",
        report.proofs.laws_total,
        if report.proofs.lean_status == LegRunStatus::Ran {
            "ran"
        } else {
            "NOT RUN"
        },
        report.proofs.grammars.len()
    );
    let _ = writeln!(
        out,
        "  <button class=\"tab\" data-panel=\"waivers\">Waivers <span class=\"cnt\">{}</span></button>",
        waived_count + report.coverage.waivers.len()
    );
    out.push_str("</nav>\n");

    // Panel: Needs Review / All Cases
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
    out.push_str("    </div>\n    <div class=\"toolbar-actions\">\n");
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
                        "      <tr class=\"sub-row\" data-jump=\"all-cases\"><td class=\"indent\"><code>{}</code> {tip}</td><td class=\"num mono\">{} cases</td><td class=\"num mono\">{}</td><td></td><td>{deficit}</td></tr>",
                        esc(&prop.name),
                        prop.cases.len(),
                        if prop.holds {
                            "<span class=\"c-ok\">Holds</span>"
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
                "z3-laws" | "z3-overlaps" => "inconclusive",
                "lean-proof-package" => "advisory / unverified",
                key if key.starts_with("lean-") => "pending kernel audit",
                "grammar-unambiguity" => "conflicts / advisory",
                "z3-bounds" => "possible overflow",
                _ => "Inconclusive",
            };
            parts.push(format!("<span class=\"c-warn\">{} {lbl}</span>", ax.uncovered));
        }
    }
    let breakdown = if ax.key == "lean-proof-package" && ax.total == 0 {
        "<span class=\"muted\">No package theorems reported</span>".to_owned()
    } else if parts.is_empty() {
        "<span class=\"muted\">Holds · 0 deficits</span>".to_owned()
    } else {
        parts.join(" &middot; ")
    };

    let tip = help_icon(axis_help(&ax.key));
    let _ = writeln!(
        out,
        "      <tr class=\"axis-row\" data-jump=\"{}\">",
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
        "checks" => "Runs every corpus case across the reference specification and each implementation subject under the flow's projection (e.g. `result (end)` or `WasmResult`). Every subject in domain must produce the exact same projected result (`Holds`).",
        "properties" => "User-declared cross-case metamorphic `[[property]]` checks from `hillclimb.toml` (`equivalent_outputs` or `distinct_outputs` across a named group of cases under a projection).",
        "rule-obligations" => "Counts how many `machine` `rule`s and spec functions actually fired dynamically during `core-eval`. Any 0-hit entry is an unreached obligation (dead or untested spec code).",
        "grammar-obligations" => "Counts how many user-declared `grammar` productions actually reduced dynamically while parsing corpus inputs during `core-eval`. Any 0-hit production is an untested syntax form.",
        "declared-obligations" => "Checks explicit `[[obligation]]` entries declared in `hillclimb.toml` (required corpus cases, static/runtime refusal codes, or fired rules).",
        "curated-mutations" => "Curated spec misunderstandings from sibling `MUTATIONS.toml`, applied in-memory to `[spec]` and checked against the full `hillclimb.toml` corpus (killed = at least one corpus case catches the spec bug).",
        "mutations" => "Automatically injects small bugs into `[spec]`'s surface `.kayo` AST (`+`→`-`, drop `requires`, swap `if`, flip `Bool`), re-elaborates to Core-IR, and checks whether the corpus catches them. Killed = outcome changed; Survived = corpus blind spot.",
        "z3-laws" => "Translates every `law name: forall ...` in your `.kayo` files to SMT-LIB2 and asks Z3 for a counterexample across ALL inputs. `proved` = `unsat`; `refuted` = concrete counterexample (hard soundness failure); `inconclusive` = outside QF_LIA/QF_NIA fragment (needs Lean 4).",
        "z3-overlaps" => "Checks pairs of autonomous `machine` rules whose guards aren't syntactically disjoint by asking Z3 whether `guard_A ∧ guard_B` is satisfiable (preventing non-deterministic ambiguity).",
        "lean-roundtrips" => "Generated mapping theorems check decoding after encoding within the stated domain.",
        "spec-properties" => "Only gated specification assertions contribute to this score. The proof panel also lists advisory measurements.",
        "lean-proof-package" => "Named package theorems checked by the Lean kernel. Advisory names have no verification credit.",
        "lean-fuel-mono" => "Increasing the fuel budget preserves a completed evaluation.",
        "lean-step-sound" => "Generated step soundness theorems relate successful autonomous execution to the step relation.",
        "grammar-unambiguity" => "Formal grammar class check on every `grammar` block: `LL(1)` and precedence-resolved `LR(1)` mathematically prove unambiguity. When conflicts exist, bounded search looks for a concrete shortest ambiguous token sequence. Advisory by default; set `[hillclimb] grammar_class = \"lr1\"` or `\"ll1\"` in `hillclimb.toml` to enforce.",
        "z3-bounds" => "Advisory check on every checked fixed-width `+`/`-`/`*` inside `machine` rules: `safe` means Z3 proved overflow/underflow unreachable under the rule's guards; warnings show extreme inputs that trigger runtime overflow refusal.",
        "review" => "Reconciles every corpus file's BLAKE3 content identity against `REVIEW.toml`. Unchanged signed-off files stay `approved`; edited files become `changed` with inline diffs vs their signed-off commit; edited waivers become `stale waiver` soundness failures.",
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
        "<tr class=\"case-row\" data-group=\"{}\"{}><td><code>{}</code> <small>{}</small> {}</td><td{}><code>{}</code></td><td>{}</td><td>{review}</td></tr>",
        esc(&c.group_key),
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
        "    <article class=\"card\" data-id=\"{}\" data-group=\"{}\" data-review=\"{rev_key}\" data-needs-review=\"{}\" data-search=\"{}\">",
        esc(&c.id),
        esc(&c.group_key),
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
        .map(|name| {
            let cell = &c.legs[name];
            let (class, label) = leg_status_label(cell.status);
            let detail = cell
                .detail
                .as_deref()
                .map_or_else(String::new, |d| format!(" — {}", esc(d)));
            format!(
                "<span class=\"tag {class}\">{}: {label}{detail}</span>",
                esc(name)
            )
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
}

fn render_fold_bar(
    out: &mut String,
    tone: FoldTone,
    row_count: usize,
    summary_label: &str,
    table_html: &str,
) {
    let (cls, icon) = match tone {
        FoldTone::Ok => ("fold-ok", "<span class=\"fold-ico c-ok\">&#10003;</span>"),
        FoldTone::Info => ("fold-info", ""),
        FoldTone::Warn => ("fold-warn", "<span class=\"fold-ico c-warn\">&#9888;</span>"),
    };
    let _ = writeln!(
        out,
        "  <details class=\"fold-bar {cls}\"><summary>{icon}<span class=\"fold-title\">{summary_label}</span><span class=\"fold-hint\">Show all {row_count} rows</span></summary>\n{table_html}  </details>"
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

#[expect(clippy::too_many_lines, reason = "renders coverage panel with uniform deficit-first and collapsible passing tables")]
fn render_coverage_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-coverage\">\n");

    // 1. Dynamic Rule & Step Obligations (0-hit warnings FIRST!)
    let show_scope = report.mode == "kayo-corpus";
    let dead: Vec<_> = report.coverage.rules.iter().filter(|r| r.hits == 0).collect();
    let hit: Vec<_> = report.coverage.rules.iter().filter(|r| r.hits > 0).collect();
    let _ = writeln!(
        out,
        "  <h2>Rule &amp; Step Obligations — {} / {} reached{}</h2>",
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
            "  <h2>Grammar Productions — {} / {} reached{}</h2>",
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
            "  <h2>Declared Obligations (hillclimb.toml) — {} / {} reached</h2>",
            reached.len(),
            report.coverage.obligations.len()
        );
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
                    esc(&o.description),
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
                    esc(&o.description),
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

    // 2b. Formatter & Grammar 2D Completeness + LALR(1) Conflict Skeletons
    if let Some(fc) = &report.fmt_completeness {
        let total_2d = fc.trivia_shapes_total
            + fc.directive_trivia_total
            + fc.lr_conflicts_total
            + fc.merge_hazards_total;
        if total_2d > 0 || fc.metamorphic_total > 0 {
            let _ = writeln!(
                out,
                "  <h2>Formatter &amp; Grammar 2D Completeness ({})</h2>",
                esc(&fc.mode)
            );
            out.push_str("  <table class=\"data-tbl\"><thead><tr><th>2D Dimension</th><th class=\"num\">Hit</th><th class=\"num\">Total</th><th>Status</th></tr></thead><tbody>\n");
            let rows_2d = [
                ("Trivia Shapes", fc.trivia_shapes_hit, fc.trivia_shapes_total),
                ("Directive × Trivia 2D", fc.directive_trivia_hit, fc.directive_trivia_total),
                ("Positive Resolved LR(1) Conflicts", fc.lr_conflicts_hit, fc.lr_conflicts_total),
                ("Formable Merge Hazards", fc.merge_hazards_hit, fc.merge_hazards_total),
                ("Universal Metamorphic Operators", fc.metamorphic_passed, fc.metamorphic_total),
            ];
            for (label, hit, total) in rows_2d {
                if total == 0 {
                    continue;
                }
                let cls = if hit >= total { "c-ok" } else { "c-warn" };
                let _ = writeln!(
                    out,
                    "    <tr><td>{label}</td><td class=\"num mono {cls}\">{hit}</td><td class=\"num mono\">{total}</td><td class=\"mono {cls}\">{}</td></tr>",
                    if hit >= total { "complete" } else { "gaps remaining" }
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

fn parse_auto_mutant_tag(raw_mutant: &str) -> (String, String, &'static str) {
    let (target, op) = match raw_mutant.rsplit_once('.') {
        Some((t, o)) => (t.replace('.', "::"), o.to_owned()),
        None => ("spec".to_owned(), raw_mutant.to_owned()),
    };
    let desc = match op.as_str() {
        "flip-bool" => "Flip Bool literal (true <-> false)",
        "swap-if" => "Swap if / else branches",
        "drop-requires" => "Drop `requires` precondition/guard",
        "flip-add" | "add-to-sub" => "Replace `+` with `-`",
        "flip-sub" | "sub-to-add" => "Replace `-` with `+`",
        "flip-mul" | "mul-to-add" => "Replace `*` with `+`",
        "flip-eq" | "eq-to-ne" => "Invert `==` to `!=`",
        "flip-ne" | "ne-to-eq" => "Invert `!=` to `==`",
        "flip-lt" | "lt-to-le" => "Weaken `<` to `<=`",
        "flip-le" | "le-to-lt" => "Strengthen `<=` to `<`",
        "flip-gt" | "gt-to-ge" => "Weaken `>` to `>=`",
        "flip-ge" | "ge-to-gt" => "Strengthen `>=` to `>`",
        "flip-and" | "and-to-or" => "Replace `&&` with `||`",
        "flip-or" | "or-to-and" => "Replace `||` with `&&`",
        "drop-rule" => "Remove a machine rule",
        "drop-step" => "Remove a compose step",
        _ => "Automatic surface-AST / Core-IR mutation",
    };
    (target, op, desc)
}

#[expect(clippy::too_many_lines, reason = "renders properties, curated MUTATIONS.toml results, and AST/Core-IR mutant kills")]
fn render_mutations_panel(out: &mut String, report: &AuditReport) {
    out.push_str("<section class=\"panel hidden\" id=\"panel-mutations\">\n");

    // 1. User-Declared Metamorphic Properties (if any)
    if !report.properties.is_empty() {
        let failing_props: Vec<_> = report.properties.iter().filter(|p| !p.holds && !p.waived).collect();
        let holding_props: Vec<_> = report.properties.iter().filter(|p| p.holds).collect();
        let _ = writeln!(
            out,
            "  <h2>Declared Metamorphic Properties (hillclimb.toml) — {} / {} holds</h2>",
            holding_props.len(),
            report.properties.len()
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
                let _ = writeln!(
                    out,
                    "      <tr><td><code>{}</code></td><td>{}</td><td><code>{rel}</code></td><td><code>{}</code></td><td class=\"mono c-fail\">DoesNotHold</td><td>{}</td></tr>",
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
            "  <h2>Spec Misunderstandings (MUTATIONS.toml) — {} / {} holding ({} killed, {} survived)</h2>",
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
        "  <h2>Mutant Kills (Surface AST + Core-IR) — {} / {} killed ({} survived{mut_extra})</h2>",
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
                    esc(desc)
                );
            } else {
                let _ = writeln!(
                    out,
                    "      <tr><td class=\"num muted\">{}</td><td><code>{}</code></td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td class=\"mono {status_cls}\">{status_lbl}</td></tr>",
                    i + 1,
                    esc(cid),
                    esc(&target),
                    esc(&op),
                    esc(desc)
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
                    esc(desc),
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
                    esc(desc)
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
    out.push_str("<h2>Spec Property Assertions</h2>");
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
    // 1. Z3 Laws
    let _ = writeln!(
        out,
        "  <h2>Z3 Formal Laws — {} proved · {} refuted · {} unknown</h2>",
        report.proofs.laws_proved, report.proofs.laws_refuted, report.proofs.laws_unknown
    );
    if report.proofs.laws.is_empty() {
        out.push_str("  <p class=\"muted\">No explicit <code>law</code> declarations in this specification.</p>\n");
    } else {
        let bad_laws: Vec<_> = report
            .proofs
            .laws
            .iter()
            .filter(|r| r.status != "proved")
            .collect();
        let ok_laws: Vec<_> = report
            .proofs
            .laws
            .iter()
            .filter(|r| r.status == "proved")
            .collect();
        if !bad_laws.is_empty() {
            let has_refuted = bad_laws.iter().any(|r| r.status == "refuted");
            let (box_cls, hdr_cls, tbl_cls, ico, title) = if has_refuted {
                ("fail-box", "fail-hdr", "tbl-fail", "&#10007;", "Refuted / Unproved Z3 Laws")
            } else {
                ("warn-box", "warn-hdr", "tbl-warn", "&#9888;", "Inconclusive Z3 Laws")
            };
            let _ = writeln!(
                out,
                "  <div class=\"{box_cls}\">\n    <div class=\"{hdr_cls}\">{ico} {title} <span class=\"mono sm\">({})</span></div>\n    <table class=\"data-tbl {tbl_cls}\"><thead><tr>{case_hdr}<th>Law</th><th>Status</th><th>Detail / Counterexample</th></tr></thead><tbody>",
                bad_laws.len()
            );
            for row in &bad_laws {
                let cls = if row.status == "refuted" { "c-fail" } else { "c-warn" };
                let cell = optional_code_cell(show_case, &row.case_id);
                let _ = writeln!(
                    out,
                    "      <tr>{cell}<td><code>{}</code></td><td class=\"mono {cls}\">{}</td><td>{}</td></tr>",
                    esc(&row.law_name),
                    esc(&row.status),
                    esc(row.discharge.as_deref().unwrap_or(&row.detail))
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
                let _ = writeln!(
                    tbl,
                    "    <tr>{cell}<td><code>{}</code></td><td class=\"mono c-ok\">proved</td><td>{}</td></tr>",
                    esc(&row.law_name),
                    esc(&row.detail)
                );
            }
            tbl.push_str("  </tbody></table>\n");
            render_fold_bar(
                out,
                FoldTone::Ok,
                ok_laws.len(),
                &format!("Proved Z3 Laws ({} proved)", ok_laws.len()),
                &tbl,
            );
        }
    }

    // 2. Z3 Rule Disjointness / Overlaps
    let _ = writeln!(
        out,
        "  <h2>Z3 Rule Disjointness (Overlaps) — {} disjoint · {} overlapping · {} unknown</h2>",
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
        "  <h2>Arithmetic Bounds [Z3, {}] — {} safe · {} possible overflow</h2>",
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
    out.push_str("<h2>Pending Lean obligations</h2>");
    if proofs.lean_pending_laws.is_empty() {
        out.push_str("<p class=\"muted\">No unresolved Z3 laws reported.</p>");
    } else {
        out.push_str("<ul>");
        for law in &proofs.lean_pending_laws {
            let status = proofs
                .lean_checks
                .get(law)
                .map_or_else(|| "unavailable".to_owned(), ToString::to_string);
            let stmt = law.rsplit("::").next().unwrap_or(law);
            let _ = write!(
                out,
                "<li><code>{}</code> · <code>Obligations.{}_stmt</code> · Rust law search {}</li>",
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
            "<h2>Proof package</h2><p><code>{}</code></p><p class=\"muted\">Live kernel verification via <code>lake check</code> / <code>lake comparator</code> (timings from <code>BENCHMARK.toml</code> are informational only)</p><table class=\"data-tbl\"><tbody>",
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
    }
    out.push_str("</section></div>\n");
    render_grammar_proofs_table(out, report);
    out.push_str("</section>\n");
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
        out.push_str("<p class=\"muted\">No generated theorem obligations reported.</p>");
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
        "  <h2>Lean 4 Theorems (Functions, Mappings &amp; Machines) — {} / {} proved, {audit}</h2>",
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
        "  <h2>Grammar Unambiguity &amp; Class — {} / {} proved unambiguous</h2>",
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
        "import", "const", "struct", "linear", "affine", "enum", "fn", "partial", "tapes",
        "states", "terminal", "readonly", "machine", "compose", "emits", "rule", "step",
        "run", "abi", "refinement", "where", "requires", "let", "emit", "discard",
        "extern", "hook", "law", "forall", "exists", "in", "mapping", "tokens", "token", "grammar",
        "precedence", "query", "match", "if", "else", "for", "while", "new", "is", "test",
        "assert", "handle", "with", "true", "false",
    ];
    const TYPES: &[&str] = &[
        "Unit", "Bool", "U8", "U16", "U32", "U64", "I64", "U256", "Int", "Str", "Bytes", "Option",
        "Result", "List", "Trace", "Map", "Set", "Pool",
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
.sm { font-size: 11.5px; }
.muted { color: var(--muted); }
.c-ok { color: var(--ok); }
.c-warn { color: var(--warn); }
.c-fail { color: var(--fail); font-weight: 600; }
.c-info { color: var(--info); }
.alert-bar { background: #2c1215; border-bottom: 1px solid #6b2328; padding: 10px 0; color: #ffd4d4; font-size: 13px; }
.alert-bar ul { margin: 4px 0 0 18px; padding: 0; }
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
.tab { background: none; border: none; border-bottom: 2px solid transparent; color: var(--muted); padding: 8px 14px; font-size: 13px; cursor: pointer; font-weight: 500; }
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
.rev-tag { font-family: ui-monospace, monospace; font-size: 11px; padding: 1px 6px; border-radius: 3px; border: 1px solid var(--line); }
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
let activePanel = "review";
let activeGroup = "all";
let allFull = false;

const tabs = document.querySelectorAll(".tab");
const panelCases = document.getElementById("panel-cases");
const panelMap = {
  "review": panelCases,
  "all-cases": panelCases,
  "coverage": document.getElementById("panel-coverage"),
  "mutations": document.getElementById("panel-mutations"),
  "proofs": document.getElementById("panel-proofs"),
  "waivers": document.getElementById("panel-waivers"),
};
const cards = Array.from(document.querySelectorAll(".card, .case-row"));
const searchEl = document.getElementById("case-search");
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
}

function searchText(c) {
  c.dataset.search ??= c.textContent.toLowerCase();
  return c.dataset.search;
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
    const qOk = !q || searchText(c).includes(q);
    const show = panelOk && grpOk && qOk;
    c.classList.toggle("hidden", !show);
    if (show) visible++;
  });
  document.getElementById("needs-rev-n").textContent = String(needsRev);
  emptyBanner.classList.toggle("hidden", !(activePanel === "review" && visible === 0 && !q));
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
  document.querySelector(".tabs").scrollIntoView({ behavior: "smooth", block: "start" });
}));
document.querySelectorAll("#case-groups .chip").forEach(ch => ch.addEventListener("click", () => {
  activeGroup = ch.dataset.group;
  document.querySelectorAll("#case-groups .chip").forEach(x => x.classList.toggle("active", x === ch));
  applyFilters();
}));
searchEl.addEventListener("input", applyFilters);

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

setPanel("review");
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
}

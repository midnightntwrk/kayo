//! Deterministic, self-contained `chain.html` sign-off report.
//!
//! The page is a pure function of its inputs: no timestamps, randomness, absolute paths, or
//! external resources, and every collection is rendered in sorted order, so two runs over the
//! same inputs are byte-identical.

use std::fmt::Write as _;

use crate::adequacy_cmd::{AdequacyView, LawQ1View};
use crate::comparator_gate::ComparatorRun;
use crate::contract_diff::ContractDiff;
use crate::trust_ledger::TrustLedger;
use crate::v2_pkg::{PinView, html_escape as esc};

/// One node of the refinement chain graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainNode {
    /// Node label.
    pub label: String,
    /// Secondary line.
    pub detail: String,
}

/// One edge of the refinement chain graph (indices into the node list).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainEdge {
    /// Source node.
    pub from: usize,
    /// Target node.
    pub to: usize,
    /// Edge label.
    pub label: String,
}

/// Refinement chain graph.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChainGraph {
    /// Nodes in rendering order (top = most abstract).
    pub nodes: Vec<ChainNode>,
    /// Edges.
    pub edges: Vec<ChainEdge>,
}

impl ChainGraph {
    /// Index of the node labelled `label`, inserting it when absent.
    pub fn node(&mut self, label: &str, detail: &str) -> usize {
        if let Some(i) = self.nodes.iter().position(|n| n.label == label) {
            return i;
        }
        self.nodes.push(ChainNode {
            label: label.to_owned(),
            detail: detail.to_owned(),
        });
        self.nodes.len() - 1
    }

    /// Adds an edge once.
    pub fn edge(&mut self, from: usize, to: usize, label: &str) {
        let e = ChainEdge {
            from,
            to,
            label: label.to_owned(),
        };
        if !self.edges.contains(&e) {
            self.edges.push(e);
        }
    }
}

/// Everything rendered into `chain.html`.
pub struct ChainReport<'a> {
    /// Subject title.
    pub title: &'a str,
    /// Chain graph.
    pub graph: &'a ChainGraph,
    /// Ledger.
    pub ledger: &'a TrustLedger,
    /// `blake3:` digest of `trust-ledger.toml`.
    pub ledger_digest: &'a str,
    /// Contract diff, when a base was given.
    pub diff: Option<&'a ContractDiff>,
    /// Comparator run.
    pub comparator: Option<&'a ComparatorRun>,
    /// Import pins of the package.
    pub pins: &'a [PinView],
    /// Certificate digest, when the run produced one.
    pub cert_digest: Option<&'a str>,
    /// Live `D0` stutter check and `Q0`–`Q7` adequacy outcomes per root refinement.
    pub adequacy: &'a [AdequacyView],
    /// Live Z3 `Q1` law non-vacuity and non-refutation outcome for the certified slice.
    pub law_q1: Option<&'a LawQ1View>,
}

const CSS: &str = "body{font:14px/1.45 system-ui,sans-serif;margin:24px;color:#1b1f24;background:#fff}\
h1{font-size:20px;margin:0 0 4px}h2{font-size:16px;margin:28px 0 8px;border-bottom:1px solid #d0d7de;padding-bottom:4px}\
code,pre{font:12px/1.4 ui-monospace,monospace}pre{background:#f6f8fa;padding:10px;overflow:auto;border-radius:6px}\
.verdict{display:inline-block;padding:2px 10px;border-radius:10px;font-weight:600}\
.accepted{background:#dafbe1;color:#116329}.rejected{background:#ffebe9;color:#a40e26}.unverified{background:#fff8c5;color:#7d4e00}\
.cols{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:12px}\
.col{border:1px solid #d0d7de;border-radius:6px;padding:8px}.col h3{margin:0 0 6px;font-size:14px}\
.card{border-top:1px solid #eaeef2;padding:6px 0}.card:first-of-type{border-top:0}.muted{color:#57606a}\
.stale{color:#a40e26;font-weight:600}.fresh{color:#116329;font-weight:600}\
table{border-collapse:collapse}td,th{border:1px solid #d0d7de;padding:3px 8px;text-align:left;vertical-align:top}\
.add{color:#116329}.del{color:#a40e26}";

/// Full digest rendering (never truncated, so a reviewer can compare all 256 bits).
fn short(d: &str) -> String {
    d.to_owned()
}

/// CSS class of a verdict or status.
fn verdict_class(v: &str) -> &'static str {
    match v {
        "accepted" => "accepted",
        "rejected" => "rejected",
        _ => "unverified",
    }
}

fn render_graph(s: &mut String, g: &ChainGraph) {
    if g.nodes.is_empty() {
        let _ = writeln!(s, "<p class=\"muted\">No refinement chain.</p>");
        return;
    }
    let (box_w, box_h, gap, x0, y0) = (300_usize, 44_usize, 30_usize, 20_usize, 20_usize);
    let height = y0 * 2 + g.nodes.len() * (box_h + gap);
    let width = x0 + box_w + 60 + g.edges.len() * 26 + 260;
    let _ = writeln!(
        s,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\" role=\"img\" aria-label=\"refinement chain\">"
    );
    let _ = writeln!(
        s,
        "<defs><marker id=\"arr\" markerWidth=\"8\" markerHeight=\"8\" refX=\"7\" refY=\"4\" orient=\"auto\"><path d=\"M0,0 L8,4 L0,8 z\" fill=\"#57606a\"/></marker></defs>"
    );
    let cy = |i: usize| y0 + i * (box_h + gap) + box_h / 2;
    for (i, n) in g.nodes.iter().enumerate() {
        let y = y0 + i * (box_h + gap);
        let _ = writeln!(
            s,
            "<rect x=\"{x0}\" y=\"{y}\" width=\"{box_w}\" height=\"{box_h}\" rx=\"6\" fill=\"#f6f8fa\" stroke=\"#8c959f\"/>\
<text x=\"{}\" y=\"{}\" font-size=\"13\" font-weight=\"600\">{}</text>\
<text x=\"{}\" y=\"{}\" font-size=\"11\" fill=\"#57606a\">{}</text>",
            x0 + 10,
            y + 18,
            esc(&n.label),
            x0 + 10,
            y + 35,
            esc(&n.detail)
        );
    }
    for (k, e) in g.edges.iter().enumerate() {
        let (ya, yb) = (cy(e.from), cy(e.to));
        let xs = x0 + box_w;
        let bulge = xs + 30 + k * 26;
        let _ = writeln!(
            s,
            "<path d=\"M{xs},{ya} C{bulge},{ya} {bulge},{yb} {},{yb}\" fill=\"none\" stroke=\"#57606a\" marker-end=\"url(#arr)\"/>\
<text x=\"{}\" y=\"{}\" font-size=\"11\" fill=\"#0969da\">{}</text>",
            xs + 2,
            bulge - 8,
            usize::midpoint(ya, yb) + 4,
            esc(&e.label)
        );
    }
    let _ = writeln!(s, "</svg>");
    let _ = writeln!(s, "<table><tr><th>from</th><th>edge</th><th>to</th></tr>");
    for e in &g.edges {
        let _ = writeln!(
            s,
            "<tr><td>{}</td><td>{}</td><td>{}</td></tr>",
            esc(&g.nodes[e.from].label),
            esc(&e.label),
            esc(&g.nodes[e.to].label)
        );
    }
    let _ = writeln!(s, "</table>");
}

fn render_unproved(s: &mut String, l: &TrustLedger) {
    let _ = writeln!(
        s,
        "<div class=\"col\"><h3>Unproved ({})</h3>",
        l.unproved.len()
    );
    for u in &l.unproved {
        let group = u
            .law_group
            .as_ref()
            .map(|g| format!(" in law_group {g}"))
            .unwrap_or_default();
        let _ = write!(
            s,
            "<div class=\"card\"><code>{}</code> <span class=\"muted\">{}{} · {}</span><br><span class=\"stale\">{}</span>",
            esc(&u.name),
            esc(&u.kind),
            esc(&group),
            esc(&u.package),
            esc(&u.reason)
        );
        if let Some(t) = &u.theorem {
            let _ = write!(s, "<br><span class=\"muted\">theorem</span> <code>{}</code>", esc(t));
        }
        let _ = writeln!(s, "</div>");
    }
    let _ = writeln!(s, "</div>");
}

fn render_ledger(s: &mut String, l: &TrustLedger) {
    let _ = writeln!(s, "<div class=\"cols\">");
    let _ = writeln!(
        s,
        "<div class=\"col\"><h3>Proved ({})</h3>",
        l.proved.len()
    );
    for p in &l.proved {
        let _ = write!(
            s,
            "<div class=\"card\"><code>{}</code> <span class=\"muted\">{} · {} kernels</span>",
            esc(&p.name),
            esc(&p.kind),
            esc(&p.kernel_score)
        );
        if let Some(d) = &p.discharged_by {
            let _ = write!(s, "<br><span class=\"muted\">discharged by</span> <code>{}</code>", esc(d));
        }
        if let Some(d) = &p.proof {
            let _ = write!(s, "<br><span class=\"muted\">proof</span> <code>{}</code>", esc(d));
        }
        if let Some(d) = &p.stmt_digest {
            let _ = write!(s, "<br><span class=\"muted\">stmt</span> <code>{}</code>", esc(&short(d)));
        }
        let _ = writeln!(s, "</div>");
    }
    let _ = writeln!(s, "</div>");
    let _ = writeln!(
        s,
        "<div class=\"col\"><h3>Assumed ({})</h3>",
        l.assumed.len()
    );
    for a in &l.assumed {
        let group = a
            .law_group
            .as_ref()
            .map(|g| format!(" in law_group {g}"))
            .unwrap_or_default();
        let _ = write!(
            s,
            "<div class=\"card\"><code>{}</code> <span class=\"muted\">{}{} · {}{}</span>",
            esc(&a.name),
            esc(&a.kind),
            esc(&group),
            esc(&a.package),
            if a.module.is_empty() {
                String::new()
            } else {
                format!("::{}", esc(&a.module))
            }
        );
        if !a.ops.is_empty() {
            let _ = write!(s, "<br><span class=\"muted\">ops</span> <code>{}</code>", esc(&a.ops.join(", ")));
        }
        if !a.edges.is_empty() {
            let _ = write!(s, "<br><span class=\"muted\">edges</span> <code>{}</code>", esc(&a.edges.join("|")));
        }
        if let Some(f) = &a.form {
            let _ = write!(s, "<br><span class=\"muted\">form</span> {}", esc(f));
        }
        let _ = writeln!(s, "</div>");
    }
    let _ = writeln!(s, "</div>");
    render_unproved(s, l);
    let _ = writeln!(
        s,
        "<div class=\"col\"><h3>Anchored ({}, {} stale)</h3>",
        l.anchored.len(),
        l.summary.anchored_stale
    );
    for a in &l.anchored {
        let state = if a.fresh {
            "<span class=\"fresh\">fresh</span>".to_owned()
        } else {
            format!("<span class=\"stale\">stale: {}</span>", esc(&a.stale.join("; ")))
        };
        let _ = writeln!(
            s,
            "<div class=\"card\"><code>{}</code> <span class=\"muted\">{:?} · stage {}</span><br>{}<br><span class=\"muted\">external</span> <code>{}</code> <code>{}</code><br><span class=\"muted\">toolchain</span> <code>{}</code></div>",
            esc(&a.name),
            a.kind,
            esc(&a.stage),
            state,
            esc(&a.external),
            esc(&short(&a.external_digest)),
            esc(&a.toolchain)
        );
    }
    let _ = writeln!(s, "</div></div>");
}

fn render_diff(s: &mut String, d: &ContractDiff) {
    let _ = writeln!(
        s,
        "<p>base <code>{}</code> {} → head <code>{}</code> {}: {} reviewed, {} unchanged, {} change(s).</p>",
        esc(&d.base_package),
        esc(&short(&d.base_world1)),
        esc(&d.head_package),
        esc(&short(&d.head_world1)),
        d.reviewed,
        d.unchanged,
        d.changes.len()
    );
    if d.changes.is_empty() {
        return;
    }
    let _ = writeln!(s, "<pre>");
    for c in &d.changes {
        let _ = writeln!(s, "<b>{} {} {}</b>", esc(c.change), esc(c.kind), esc(&c.path));
        for (mark, line) in ContractDiff::hunk(c) {
            let class = match mark {
                '+' => " class=\"add\"",
                '-' => " class=\"del\"",
                _ => "",
            };
            let _ = writeln!(s, "<span{class}>{mark} {}</span>", esc(&line));
        }
    }
    let _ = writeln!(s, "</pre>");
}

fn render_comparator(s: &mut String, r: &ComparatorRun) {
    let _ = writeln!(
        s,
        "<p><span class=\"verdict {}\">{}</span> <code>{}</code> ({}) · {} kernels · sandboxed={} · sandbox_required={} · paranoid={}</p>",
        verdict_class(r.status),
        esc(&r.status.to_uppercase()),
        esc(&r.config),
        r.mode,
        esc(&r.kernel_score),
        r.sandboxed,
        r.sandbox_required,
        r.paranoid
    );
    if !r.problems.is_empty() || !r.notes.is_empty() {
        let _ = writeln!(s, "<ul>");
        for p in &r.problems {
            let _ = writeln!(s, "<li class=\"stale\">{}</li>", esc(p));
        }
        for p in &r.notes {
            let _ = writeln!(s, "<li class=\"muted\">{}</li>", esc(p));
        }
        let _ = writeln!(s, "</ul>");
    }
    let _ = writeln!(s, "<table><tr><th>kernel</th><th>judgement</th></tr>");
    for (k, j) in &r.kernels {
        let _ = writeln!(s, "<tr><td>{}</td><td>{}</td></tr>", esc(k), esc(j));
    }
    let _ = writeln!(s, "</table>");
    if let Some(six) = &r.six_tuple {
        let _ = writeln!(s, "<h3>Frozen 6-tuple</h3><table>");
        for (k, v) in [
            ("stmt_digest", &six.stmt_digest),
            ("subject_bound_impl", &six.subject_bound_impl),
            ("subject_bound_spec", &six.subject_bound_spec),
            ("toolchain_id", &six.toolchain_id),
            ("comparator_cfg_digest", &six.comparator_cfg_digest),
            ("dep_manifest_digest", &six.dep_manifest_digest),
            ("digest", &six.digest),
        ] {
            let _ = writeln!(s, "<tr><td>{k}</td><td><code>{}</code></td></tr>", esc(v));
        }
        let _ = writeln!(s, "</table>");
    }
    let _ = writeln!(
        s,
        "<p class=\"muted\">challenge <code>{}</code> · solution <code>{}</code> · axioms <code>{}</code></p>",
        esc(&r.challenge_module),
        esc(&r.solution_module),
        esc(&r.permitted_axioms.join(", "))
    );
}

fn gate_status_class(status: &str) -> &'static str {
    match status {
        "passed" => "fresh",
        "skipped" => "muted",
        _ => "stale",
    }
}

fn render_adequacy(s: &mut String, adequacy: &[AdequacyView], law_q1: Option<&LawQ1View>) {
    if adequacy.is_empty() && law_q1.is_none() {
        let _ = writeln!(s, "<p class=\"muted\">No adequacy checks recorded.</p>");
        return;
    }
    if let Some(q1) = law_q1 {
        let verdict = if q1.complete { "accepted" } else { "rejected" };
        let label = if q1.complete { "COMPLETE" } else { "INCOMPLETE" };
        let _ = writeln!(
            s,
            "<p><span class=\"verdict {verdict}\">Z3 Q1 {label}</span> {} slice law(s)</p>",
            q1.laws
        );
        if !q1.failures.is_empty() {
            let _ = writeln!(s, "<ul>");
            for f in &q1.failures {
                let _ = writeln!(s, "<li class=\"stale\">{}</li>", esc(f));
            }
            let _ = writeln!(s, "</ul>");
        }
    }
    for view in adequacy {
        let verdict = if view.complete { "accepted" } else { "rejected" };
        let label = if view.complete { "COMPLETE" } else { "INCOMPLETE" };
        let _ = writeln!(
            s,
            "<h3>Refinement <code>{}</code> <span class=\"verdict {verdict}\">{label}</span></h3>",
            esc(&view.refinement)
        );
        let _ = writeln!(
            s,
            "<table><tr><th>gate</th><th>status</th><th>reachability</th><th>detail</th></tr>"
        );
        for g in &view.gates {
            let reach = g.reachability.unwrap_or("—");
            let mut detail = esc(&g.detail);
            if let Some(w) = &g.witness {
                let _ = write!(detail, "<br><span class=\"muted\">witness</span> <code>{}</code>", esc(w));
            }
            if let Some(b) = &g.blame {
                let _ = write!(detail, "<br><span class=\"muted\">blame</span> <code>{}</code>", esc(b));
            }
            let _ = writeln!(
                s,
                "<tr><td><code>{}</code></td><td class=\"{}\">{}</td><td><code>{}</code></td><td>{detail}</td></tr>",
                esc(&g.gate),
                gate_status_class(g.status),
                esc(g.status),
                esc(reach)
            );
        }
        let _ = writeln!(s, "</table>");
    }
}

/// Renders `chain.html`.
#[must_use]
pub fn render(report: &ChainReport<'_>) -> String {
    let l = report.ledger;
    let mut s = String::new();
    let _ = writeln!(s, "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">");
    let _ = writeln!(s, "<title>kayo sign-off: {}</title>", esc(report.title));
    let _ = writeln!(s, "<style>{CSS}</style>\n</head>\n<body>");
    let _ = writeln!(
        s,
        "<h1>kayo sign-off: {}</h1>\n<p><span class=\"verdict {}\">{}</span> Proved {} · Assumed {} · Unproved {} · Anchored {} ({} stale)</p>",
        esc(report.title),
        verdict_class(&l.verdict),
        esc(&l.verdict.to_uppercase()),
        l.summary.proved,
        l.summary.assumed,
        l.summary.unproved,
        l.summary.anchored,
        l.summary.anchored_stale
    );
    let _ = writeln!(s, "<p class=\"muted\">trust-ledger.toml <code>{}</code>", esc(report.ledger_digest));
    if let Some(c) = report.cert_digest {
        let _ = write!(s, " · EdgeCert <code>blake3:{}</code>", esc(c));
    }
    if let Some(w) = &l.world1_digest {
        let _ = write!(s, " · world1 <code>{}</code>", esc(w));
    }
    let _ = writeln!(s, "</p>");
    let _ = writeln!(s, "<h2>Refinement chain</h2>");
    render_graph(&mut s, report.graph);
    let _ = writeln!(s, "<h2>Trust ledger</h2>");
    render_ledger(&mut s, l);
    let _ = writeln!(s, "<h2>Contract diff</h2>");
    match report.diff {
        Some(d) => render_diff(&mut s, d),
        None => {
            let _ = writeln!(s, "<p class=\"muted\">No base given.</p>");
        }
    }
    let _ = writeln!(s, "<h2>Comparator verdict</h2>");
    match report.comparator {
        Some(r) => render_comparator(&mut s, r),
        None => {
            let _ = writeln!(s, "<p><span class=\"verdict unverified\">NO COMPARATOR RUN</span></p>");
        }
    }
    let _ = writeln!(s, "<h2>Adequacy (D0, Q0–Q7 &amp; Z3 Q1)</h2>");
    render_adequacy(&mut s, report.adequacy, report.law_q1);
    let _ = writeln!(s, "<h2>Import pins</h2>");
    if report.pins.is_empty() {
        let _ = writeln!(s, "<p class=\"muted\">No imported declarations.</p>");
    } else {
        let _ = writeln!(s, "<table><tr><th>package</th><th>declaration</th><th>edges</th><th>interface</th><th>semantic</th></tr>");
        for p in report.pins {
            let _ = writeln!(
                s,
                "<tr><td>{}</td><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td><code>{}</code></td></tr>",
                esc(&p.pkg_id),
                esc(&p.decl_path),
                esc(&p.edges.join("|")),
                esc(&short(&p.def_interface)),
                esc(&p.def_semantic.as_deref().map(short).unwrap_or_default())
            );
        }
        let _ = writeln!(s, "</table>");
    }
    let _ = writeln!(
        s,
        "<p class=\"muted\">Generated by <code>kayo sign-off</code>; deterministic (no timestamps).</p>\n</body>\n</html>"
    );
    s
}

#[cfg(test)]
mod tests {
    use super::{ChainGraph, ChainReport, render};
    use crate::adequacy_cmd::{AdequacyView, GateView, LawQ1View};
    use crate::trust_ledger::{LedgerSummary, TrustLedger};

    #[test]
    fn renders_adequacy_gates_and_q1_deterministically() {
        let mut graph = ChainGraph::default();
        let a = graph.node("Spec", "abstract");
        let b = graph.node("Impl", "concrete");
        graph.edge(b, a, "refines");
        let ledger = TrustLedger {
            schema: "kayo.trust-ledger/1",
            fmt_ver: 1,
            subject: "Demo".to_owned(),
            verdict: "accepted".to_owned(),
            world1_digest: Some("blake3:deadbeef".to_owned()),
            trust_slice_digest: None,
            comparator: None,
            run: None,
            summary: LedgerSummary::default(),
            six_tuple: None,
            proved: Vec::new(),
            assumed: Vec::new(),
            unproved: Vec::new(),
            anchored: Vec::new(),
        };
        let adequacy = vec![AdequacyView {
            refinement: "ImplRefinesSpec".to_owned(),
            gates: vec![
                GateView {
                    gate: "D0".to_owned(),
                    status: "passed",
                    lane: None,
                    blame: None,
                    reachability: None,
                    detail: "12 stutter pairs matched".to_owned(),
                    witness: None,
                },
                GateView {
                    gate: "Q6".to_owned(),
                    status: "failed",
                    lane: Some("secret".to_owned()),
                    blame: Some("Impl::step".to_owned()),
                    reachability: Some("reachable"),
                    detail: "branch count differs on secret".to_owned(),
                    witness: Some("secret=0 vs 1".to_owned()),
                },
            ],
            complete: false,
            contract_violation: false,
        }];
        let q1 = LawQ1View {
            laws: 3,
            complete: true,
            failures: Vec::new(),
        };
        let report = ChainReport {
            title: "Demo",
            graph: &graph,
            ledger: &ledger,
            ledger_digest: "blake3:0123",
            diff: None,
            comparator: None,
            pins: &[],
            cert_digest: None,
            adequacy: &adequacy,
            law_q1: Some(&q1),
        };
        let h1 = render(&report);
        let h2 = render(&report);
        assert_eq!(h1, h2, "chain.html must be byte-deterministic");
        assert!(h1.contains("Adequacy (D0, Q0–Q7 &amp; Z3 Q1)"));
        assert!(h1.contains("Z3 Q1 COMPLETE"));
        assert!(h1.contains("ImplRefinesSpec"));
        assert!(h1.contains("reachable"));
        assert!(h1.contains("Impl::step"));
        assert!(h1.contains("secret=0 vs 1"));
    }
}

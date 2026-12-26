//! Elaboration, audit gates, conformance flows, and vector decoding of held-out specifications.

use kayo_dsl::lang::audit::html::render_audit_html;
use kayo_dsl::lang::compare::CompareLeg;
use kayo_dsl::lang::elaborate_project_or_path_for_check;
use kayo_dsl::lang::flow::run_kayo_flow;
use kayo_dsl::lang::manifest::KayoManifest;

use std::path::Path;

use crate::external_spec;

#[test]
#[cfg_attr(
    not(external_semantics),
    ignore = "requires KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_spec_canary_checks_held_out_specs() {
    for (rel, min_tests) in [
        ("evm/kayo.toml", 13),
        ("wasm/kayo.toml", 20),
        ("mir/kayo.toml", 77),
        ("gameboy-mini/gameboy-mini.kayo", 1),
        ("wire-and-ddg/spec.kayo", 0),
    ] {
        let path = external_spec(rel);
        let core = elaborate_project_or_path_for_check(&path)
            .unwrap_or_else(|e| panic!("external canary `{rel}` failed elaboration: {e}"));
        assert!(
            core.tests.len() >= min_tests,
            "external canary `{rel}` has {} tests, expected at least {min_tests}",
            core.tests.len()
        );
        let mut unresolved = core.overlaps.unresolved.clone();
        if path.ends_with("kayo.toml") {
            let manifest = KayoManifest::load(&path)
                .unwrap_or_else(|e| panic!("external canary `{rel}` manifest: {e}"));
            let (remaining, stale) = manifest.apply_ordered_pairs(&unresolved);
            assert!(
                stale.is_empty(),
                "external canary `{rel}` has stale `ordered_pairs`: {stale:?}"
            );
            unresolved = remaining;
            unresolved.retain(|entry| {
                let Some((m, pair)) = entry.split_once(": ") else {
                    return true;
                };
                let Some((a, b)) = pair.split_once(" <-> ") else {
                    return true;
                };
                ![a, b]
                    .iter()
                    .any(|rule| manifest.ordered_rules.contains(&format!("{m}::{rule}")))
            });
        }
        assert!(
            unresolved.is_empty(),
            "external canary `{rel}` had unexpected unresolved overlaps: {unresolved:?}"
        );
    }
}

#[test]
#[cfg_attr(
    not(external_semantics),
    ignore = "requires KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
#[expect(clippy::too_many_lines, reason = "end-to-end showcase gate test for external mini-python and wire-and-ddg specs")]
fn external_mini_python_and_wire_ddg_pass_full_hillclimb_gate() {
    use kayo_dsl::lang::audit::grammar_analysis::GrammarClass;
    use kayo_dsl::lang::audit::{AuditOptions, LegsSource, run_audit};

    let py_dir = external_spec("mini-python");
    let wire_dir = external_spec("wire-and-ddg");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Fast,
        run_mutations: true,
        mutation_cap: 8,
        run_prove: true,
        gate: true,
        ..AuditOptions::default()
    };

    let py_rep = run_audit(&py_dir, &opts).expect("audit mini-python");
    assert!(
        py_rep.soundness_ok && py_rep.gate_ok,
        "mini-python must pass --gate! soundness={:?} gate={:?}",
        py_rep.soundness_failures,
        py_rep.gate_failures
    );
    assert_eq!(py_rep.proofs.grammars.len(), 1);
    assert_eq!(py_rep.proofs.grammars[0].grammar_name, "PyGrammar");
    assert_eq!(py_rep.proofs.grammars[0].class, GrammarClass::Lr1);
    assert_eq!(
        py_rep.proofs.grammars[0].scanner_machine.as_deref(),
        Some("PyIndentScanner")
    );
    assert!(py_rep.proofs.grammars[0].proved_unambiguous);
    assert_eq!(
        py_rep.proofs.grammars[0].scanner_disjoint_proved,
        Some(true),
        "PyIndentScanner must be Z3-proved disjoint across all rule pairs: {:?}",
        py_rep.proofs.overlaps
    );
    assert!(
        py_rep.proofs.overlaps_disjoint >= 50
            && py_rep.proofs.overlaps_found == 0
            && py_rep.proofs.overlaps_unknown == 0,
        "expected all 50 non-pattern-disjoint PyIndentScanner rule pairs proved disjoint via Z3 UF, got disjoint={} found={} unknown={}",
        py_rep.proofs.overlaps_disjoint,
        py_rep.proofs.overlaps_found,
        py_rep.proofs.overlaps_unknown
    );
    assert!(py_rep.proofs.laws_proved >= 1);
    let py_rule_axis = py_rep
        .axes
        .iter()
        .find(|a| a.key == "rule-obligations")
        .expect("mini-python rule-obligations");
    assert_eq!(
        py_rule_axis.passed, py_rule_axis.total,
        "mini-python must hit 100% of PyIndentScanner rules"
    );
    assert!(py_rule_axis.total >= 13);
    let py_cur = py_rep
        .curated_mutations
        .as_ref()
        .expect("mini-python MUTATIONS.toml");
    assert_eq!(
        py_cur.killed, py_cur.total,
        "all mini-python curated mutations must be killed; survived={:?}",
        py_cur.survived
    );
    assert!(py_cur.total >= 4);
    let py_gcov = py_rep
        .axes
        .iter()
        .find(|a| a.key == "grammar-obligations")
        .expect("mini-python grammar-obligations");
    assert_eq!(py_gcov.passed, py_gcov.total);
    assert!(py_gcov.total >= 9);
    let py_html = render_audit_html(&py_rep, false);
    assert!(py_html.contains("PyIndentScanner") && py_html.contains("PyGrammar"));

    let wire_rep = run_audit(&wire_dir, &opts).expect("audit wire-and-ddg");
    assert!(
        wire_rep.soundness_ok && wire_rep.gate_ok,
        "wire-and-ddg must pass --gate! soundness={:?} gate={:?}",
        wire_rep.soundness_failures,
        wire_rep.gate_failures
    );
    assert_eq!(wire_rep.proofs.grammars.len(), 4);
    let hdr = wire_rep
        .proofs
        .grammars
        .iter()
        .find(|g| g.grammar_name == "HeaderExpr")
        .expect("HeaderExpr");
    assert_eq!(hdr.class, GrammarClass::Lr1);
    assert!(hdr.proved_unambiguous && hdr.meets_requirement);
    for dd_name in ["XmlGrammar", "RawStrGrammar", "TlvWire"] {
        let g = wire_rep
            .proofs
            .grammars
            .iter()
            .find(|g| g.grammar_name == dd_name)
            .expect("Tier C grammar");
        assert_eq!(g.class, GrammarClass::DataDependent);
        assert!(g.meets_requirement, "{dd_name} must satisfy override");
    }
    assert!(wire_rep.proofs.laws_proved >= 1);
    let wire_cur = wire_rep
        .curated_mutations
        .as_ref()
        .expect("wire-and-ddg MUTATIONS.toml");
    assert_eq!(
        wire_cur.killed, wire_cur.total,
        "all wire-and-ddg curated mutations must be killed; survived={:?}",
        wire_cur.survived
    );
    assert!(wire_cur.total >= 4);
    let wire_gcov = wire_rep
        .axes
        .iter()
        .find(|a| a.key == "grammar-obligations")
        .expect("wire-and-ddg grammar-obligations");
    assert_eq!(wire_gcov.passed, wire_gcov.total);
    assert!(wire_gcov.total >= 9);
    let wire_html = render_audit_html(&wire_rep, false);
    assert!(wire_html.contains("TlvWire") && wire_html.contains("HeaderExpr"));
}

fn assert_flow_holds(spec: &str, min_cases: usize) {
    assert_manifest_holds(&external_spec(spec).join("hillclimb.toml"), min_cases);
}

fn assert_manifest_holds(flow: &Path, min_cases: usize) {
    let (_, _, report) = run_kayo_flow(flow, Some(&[CompareLeg::CoreEval]), None)
        .unwrap_or_else(|e| panic!("run {}: {e}", flow.display()));
    assert!(report.is_clean(), "{}", report.render_text());
    assert!(
        report.holds >= min_cases,
        "{}: expected at least {min_cases} holds, got {}",
        flow.display(),
        report.holds
    );
}

#[test]
#[cfg_attr(
    not(external_semantics),
    ignore = "requires KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_gameboy_mini_flow_holds() {
    assert_flow_holds("gameboy-mini", 1);
}

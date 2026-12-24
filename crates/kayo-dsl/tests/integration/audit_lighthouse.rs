//! Tests for the zero-lies Lighthouse `kayo hillclimb` engine and `REVIEW.toml` sign-off ledger.

use std::path::PathBuf;

use kayo_dsl::lang::audit::grammar_analysis::{
    GrammarClass, GrammarClassRequirement, analyze_grammar,
};
use kayo_dsl::lang::audit::html::render_audit_html;
use kayo_dsl::lang::audit::review::{
    CaseReviewStatus, ReviewLedger, approve_entries, blake3_hex, load_review_ledger,
    reconcile_case, revoke_entries, save_review_ledger, unified_diff, waive_entry,
};
use kayo_dsl::lang::audit::{
    AuditOptions, AuditReport, AxisScore, AxisStatus, LegCell, LegCellStatus, LegRunStatus,
    LegsSource, compute_floor_pct_tenths, format_floor_pct, render_next_text, run_audit,
};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, NotRunReason, kore_lean_binary, lean_toolchain_available,
};
use kayo_dsl::lang::parser::parse_program;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn terminology_toml_has_valid_shape_and_unique_terms() {
    let path = repo_root().join("terminology.toml");
    let text = std::fs::read_to_string(&path).expect("read terminology.toml");
    let val: toml::Value = toml::from_str(&text).expect("parse terminology.toml");
    let terms = val
        .get("term")
        .and_then(toml::Value::as_array)
        .expect("[[term]] array");
    assert!(terms.len() >= 20, "expected >= 20 canonical terms");
    let mut seen = std::collections::BTreeSet::new();
    for t in terms {
        let name = t
            .get("name")
            .and_then(toml::Value::as_str)
            .expect("term.name");
        let def = t
            .get("definition")
            .and_then(toml::Value::as_str)
            .expect("term.definition");
        let status = t
            .get("status")
            .and_then(toml::Value::as_str)
            .expect("term.status");
        assert!(!name.trim().is_empty() && !def.trim().is_empty());
        assert!(
            matches!(status, "exists" | "rename" | "proposed"),
            "invalid status `{status}` on term `{name}`"
        );
        assert!(seen.insert(name), "duplicate term `{name}` in terminology.toml");
    }
    let retired = val
        .get("retired")
        .and_then(toml::Value::as_table)
        .expect("[retired] table");
    assert!(retired.contains_key("leg"));
    assert!(retired.contains_key("comparator"));
    assert!(retired.contains_key("verdict"));
    assert!(retired.contains_key("requirement"));
}

#[test]
fn zero_lies_floor_rounding_and_disjoint_waiver_accounting() {
    // 3999 / 4000 MUST NEVER round up to 100%!
    assert_eq!(compute_floor_pct_tenths(3999, 4000), 999);
    assert_eq!(format_floor_pct(999), "99.9%");
    assert_eq!(compute_floor_pct_tenths(999_999, 1_000_000), 999);
    assert_eq!(compute_floor_pct_tenths(4000, 4000), 1000);
    assert_eq!(format_floor_pct(1000), "100%");

    // Strict axis with 3999 pass + 1 fail MUST be Fail (red), never Pass (green)
    let strict_fail =
        AxisScore::build("parity", "parity", "Parity", true, 3999, 1, 0, 0, "all-cases");
    assert_eq!(strict_fail.total, 4000);
    assert_eq!(strict_fail.remaining_gaps, 1);
    assert_eq!(strict_fail.pct_display, "99.9%");
    assert_eq!(strict_fail.status, AxisStatus::Fail);

    // Waivers NEVER fold into Pass (always amber PassWithWaivers)
    let waived = AxisScore::build("review", "review", "Review", false, 3998, 0, 2, 0, "review");
    assert_eq!(waived.total, 4000);
    assert_eq!(waived.passed, 3998);
    assert_eq!(waived.waived, 2);
    assert_eq!(waived.remaining_gaps, 2);
    assert_eq!(waived.pct_display, "99.9%");
    assert_eq!(waived.status, AxisStatus::PassWithWaivers);

    // Only exact 4000/4000 with 0 fail, 0 waived, 0 uncovered is pure green Pass
    let clean = AxisScore::build("parity", "parity", "Parity", true, 4000, 0, 0, 0, "all-cases");
    assert_eq!(clean.status, AxisStatus::Pass);
    assert_eq!(clean.remaining_gaps, 0);
    assert_eq!(clean.pct_display, "100%");
}

#[test]
fn review_ledger_roundtrip_stale_waiver_and_unified_diff() {
    let tmp = std::env::temp_dir().join(format!("kayo_review_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir tmp");
    let case_path = tmp.join("01-sample.kayo");
    let ledger_path = tmp.join("REVIEW.toml");

    let v1 = "fn inc(x: U64) -> U64 { x + 1 }\ntest t { inc(41) }\n";
    let v2 = "fn inc(x: U64) -> U64 { x + 2 }\ntest t { inc(40) }\n";
    std::fs::write(&case_path, v1).expect("write v1");

    let cases_v1 = vec![("01-sample".to_owned(), case_path.clone(), v1.to_owned())];
    let mut ledger = ReviewLedger::default();

    // Initially New
    let info0 = reconcile_case("01-sample", &case_path, v1, &ledger, None);
    assert_eq!(info0.status, CaseReviewStatus::New);
    assert_eq!(info0.blake3, blake3_hex(v1));

    // Approve -> persisted roundtrip -> Approved
    assert_eq!(
        approve_entries(
            &mut ledger,
            &cases_v1,
            Some(&["01-sample".to_owned()]),
            Some("abc1234"),
            Some("Tester"),
            None,
        ),
        1
    );
    save_review_ledger(&ledger_path, &ledger).expect("save REVIEW.toml");
    let loaded = load_review_ledger(&ledger_path).expect("reload REVIEW.toml");
    assert_eq!(loaded, ledger);
    let info1 = reconcile_case("01-sample", &case_path, v1, &loaded, None);
    assert_eq!(info1.status, CaseReviewStatus::Approved);

    // Edit file -> Changed!
    let info2 = reconcile_case("01-sample", &case_path, v2, &loaded, None);
    assert_eq!(info2.status, CaseReviewStatus::Changed);

    // Pure-Rust unified diff catches exact +2/-2 lines
    let (added, removed, diff) = unified_diff(v1, v2, "old", "new", 1);
    assert_eq!(added, 2);
    assert_eq!(removed, 2);
    assert!(diff.contains("-fn inc(x: U64) -> U64 { x + 1 }"));
    assert!(diff.contains("+fn inc(x: U64) -> U64 { x + 2 }"));

    // Empty waiver reason refused; valid waiver accepted; editing waived file -> StaleWaiver!
    assert!(waive_entry(&mut ledger, &cases_v1, "01-sample", "   ", None, None).is_err());
    waive_entry(
        &mut ledger,
        &cases_v1,
        "01-sample",
        "intentional test waiver",
        Some("abc1234"),
        Some("Tester"),
    )
    .expect("waive ok");
    let info_w = reconcile_case("01-sample", &case_path, v1, &ledger, None);
    assert_eq!(info_w.status, CaseReviewStatus::Waived);
    let info_stale = reconcile_case("01-sample", &case_path, v2, &ledger, None);
    assert_eq!(info_stale.status, CaseReviewStatus::StaleWaiver);

    // Revoke -> back to New
    assert_eq!(revoke_entries(&mut ledger, &["01-sample".to_owned()]), 1);
    let info_rev = reconcile_case("01-sample", &case_path, v1, &ledger, None);
    assert_eq!(info_rev.status, CaseReviewStatus::New);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn grammar_analyzer_proves_ll1_lr1_and_finds_concrete_ambiguity_witness() {
    // 1. Predictive LL(1) prefix grammar -> proved LL(1) & unambiguous
    let prefix_src = r#"
enum SExpr {
    Num(Int),
    Neg(SExpr),
    Pair(SExpr, SExpr),
}
grammar sexpr : Str <-> SExpr {
    token Num : Int = "[0-9]+";
    Num(n) <-> SExpr::Num(n);
    "-" e <-> SExpr::Neg(e);
    "(" a "," b ")" <-> SExpr::Pair(a, b);
}
test t { 0 }
"#;
    let prefix_core =
        check_and_elaborate(&parse_program(prefix_src).expect("parse ll1")).expect("elab ll1");
    let prefix_res =
        analyze_grammar("ll1", &prefix_core.grammars[0], GrammarClassRequirement::Ll1);
    assert_eq!(prefix_res.class, GrammarClass::Ll1);
    assert!(prefix_res.proved_unambiguous);
    assert!(prefix_res.meets_requirement);
    assert!(prefix_res.conflicts.is_empty());

    // 2. Corpus `10-grammar-parse-and-highlight.kayo` (infix + explicit precedence) -> proved LR(1)!
    let infix_src = std::fs::read_to_string(
        repo_root().join("semantics/kayo-lang/corpus/10-grammar-parse-and-highlight.kayo"),
    )
    .expect("read corpus 10");
    let infix_core =
        check_and_elaborate(&parse_program(&infix_src).expect("parse 10")).expect("elab 10");
    let infix_res = analyze_grammar("10", &infix_core.grammars[0], GrammarClassRequirement::Lr1);
    assert_eq!(
        infix_res.class,
        GrammarClass::Lr1,
        "corpus 10 with explicit precedence should be LR(1), conflicts={:?}",
        infix_res.conflicts
    );
    assert!(infix_res.proved_unambiguous);
    assert!(infix_res.meets_requirement);
    assert!(!infix_res.class.satisfies(GrammarClassRequirement::Ll1));

    // 3. Ambiguous infix grammar WITHOUT `precedence` -> Ambiguous + concrete witness!
    let amb_src = r#"
enum Expr {
    Num(Int),
    Add(Expr, Expr),
}
grammar bad_expr : Str <-> Expr {
    token Num : Int = "[0-9]+";
    Num(n) <-> Expr::Num(n);
    a "+" b <-> Expr::Add(a, b);
}
test t { 0 }
"#;
    let amb_core = check_and_elaborate(&parse_program(amb_src).expect("parse amb")).expect("elab amb");
    let amb_adv = analyze_grammar("amb", &amb_core.grammars[0], GrammarClassRequirement::Any);
    assert_eq!(amb_adv.class, GrammarClass::Ambiguous);
    assert!(!amb_adv.proved_unambiguous);
    assert!(amb_adv.meets_requirement, "Any requirement is advisory");
    let witness = amb_adv
        .ambiguity_witness
        .expect("expected concrete ambiguity witness");
    assert!(
        witness.contains("Num") && witness.contains("\"+\""),
        "unexpected witness: {witness}"
    );
    let amb_strict = analyze_grammar("amb", &amb_core.grammars[0], GrammarClassRequirement::Lr1);
    assert!(!amb_strict.meets_requirement, "LR(1) assertion must reject ambiguous grammar");
}

#[test]
fn multi_nonterminal_grammar_proves_lr1_and_executes_identically_in_core_and_native() {
    use kayo_dsl::lang::compare::{CompareLeg, LegVerdict, compare_cases};
    use kayo_dsl::lang::backend::Backend as _;
    use kayo_dsl::lang::backend::tooling::ToolingBackend;
    use std::path::PathBuf;

    let src = r#"
tokens MiniLex {
    #[skip] Ws    = "[ \t\r\n]+",
            Num   : Int = "[0-9]+",
            Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

enum MProg {
    Prog(List<MStmt>, Option<MExpr>),
}

enum MStmt {
    Let(Str, MExpr),
    Fn(Str, List<Str>, MExpr),
}

enum MExpr {
    Lit(Int),
    Var(Str),
    Neg(MExpr),
    Add(MExpr, MExpr),
    Mul(MExpr, MExpr),
}

grammar MiniLang : MiniLex <-> MProg {
    MProg {
        stmts:MStmt* tail:MExpr? <-> MProg::Prog(stmts, tail);
    }

    MStmt {
        "let" Ident(name) "=" val:MExpr ";" <-> MStmt::Let(name, val);
        "fn" Ident(name) "(" ps:{Ident ","}* ")" "{" body:MExpr "}" <-> MStmt::Fn(name, ps, body);
    }

    MExpr {
        "(" e ")" <-> e;
        Num(n) <-> MExpr::Lit(n);
        Ident(x) <-> MExpr::Var(x);
        "-" e <-> MExpr::Neg(e);
        a "*" b <-> MExpr::Mul(a, b);
        a "+" b <-> MExpr::Add(a, b);

        precedence {
            MExpr::Neg;
            left MExpr::Mul;
            left MExpr::Add;
        }
    }
}

test parse_multi_nt {
    let ast = MiniLang_parse_str("fn add(x, y) { x + y } let z = 1 + 2 * 3; -z + 10");
    match ast {
        Option::Some(MProg::Prog(stmts, Option::Some(tail))) => (List::len(stmts), tail),
        _ => (0, MExpr::Lit(0)),
    }
}
"#;

    let core = check_and_elaborate(&parse_program(src).expect("parse multi-nt")).expect("elab multi-nt");
    let proof = analyze_grammar("mini", &core.grammars[0], GrammarClassRequirement::Lr1);
    assert_eq!(
        proof.class,
        GrammarClass::Lr1,
        "expected MiniLang to be proved LR(1), conflicts={:?}",
        proof.conflicts
    );
    assert!(proof.proved_unambiguous);
    assert!(proof.meets_requirement);

    // ToolingLayer emits multi-nonterminal Tree-sitter rules
    let tooling = ToolingBackend.emit(&core).expect("tooling emit");
    let ts_js = tooling
        .files
        .iter()
        .find(|f| f.path.ends_with("grammar.js"))
        .expect("grammar.js");
    assert!(ts_js.contents.contains("mprog: $ =>"));
    assert!(ts_js.contents.contains("mstmt: $ =>"));
    assert!(ts_js.contents.contains("mexpr: $ =>"));

    // CoreEval and NativeLayer agree 100% on executing `MiniLang_parse_str(...)`!
    let cmp = compare_cases(
        &[("multi-nt".to_owned(), PathBuf::from("multi-nt.kayo"), src.to_owned())],
        &[CompareLeg::CoreEval, CompareLeg::Native],
    );
    assert!(
        cmp.cases[0]
            .legs
            .values()
            .all(|r| matches!(r, LegVerdict::Agree)),
        "CoreEval and NativeLayer diverged on multi-nt grammar: {:?}",
        cmp.cases[0]
    );
    let outcome_str = format!("{:?}", cmp.cases[0].reference);
    assert!(
        outcome_str.contains('2') && outcome_str.contains("Add"),
        "unexpected parse result: {outcome_str}"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end audit report assertions across all 5 scorecard sections"
)]
fn fast_audit_on_kayo_lang_flow_produces_all_5_axes_next_list_and_html() {
    let flow = repo_root().join("semantics/kayo-lang");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        run_mutations: true,
        mutation_cap: 4,
        run_prove: true,
        run_fuzz: true,
        next_limit: 10,
        gate: false,
        paranoid: false,
        prune: false,
        prune_domain: None,
    };
    let report = run_audit(&flow, &opts).expect("run fast audit");
    assert_eq!(report.mode, "spec-flow");
    assert!(
        report.soundness_ok,
        "self-hosted kayo-lang spec must pass all soundness proofs: {:?}",
        report.soundness_failures
    );

    let checks = report
        .axes
        .iter()
        .find(|a| a.key == "checks")
        .expect("checks axis");
    let manifest = kayo_dsl::lang::flow::KayoFlowManifest::load(&flow.join("hillclimb.toml"))
        .expect("manifest");
    let gaps = manifest.cases.iter().filter(|c| c.gap.is_some()).count();
    assert_eq!(checks.passed, manifest.cases.len() - gaps);
    assert_eq!((checks.failed, checks.gaps), (0, gaps));
    assert_eq!(
        checks.status,
        if gaps == 0 { AxisStatus::Pass } else { AxisStatus::Warn }
    );

    // Keep the diagnostic and proven-safe counts that distinguish a real witness
    // from a missing proof or an unrelated counterexample.
    for (id, evidence) in [
        (
            "17-law-steps-invariant-term",
            "bounds (2 safe, 1 possible-overflow)",
        ),
        (
            "30-refuse-law-violated",
            "BuggyBank::inflate_transfer counterexample",
        ),
        ("z3-arithmetic", "counterexample:"),
        ("z3-guards", "bounds (6 safe, 1 possible-overflow)"),
    ] {
        let case = report
            .cases
            .iter()
            .find(|c| c.id == id)
            .expect("proof case");
        let proof = case.legs["object:z3"]
            .output
            .as_deref()
            .expect("proof report");
        assert!(proof.contains(evidence), "{id}: {proof}");
    }

    // Structured per-subject check row + active hillclimb.toml projection
    assert!(report.projection_label.contains("static-check (check)"));
    assert!(
        report
            .subjects
            .iter()
            .any(|r| r.name == "static-check:core-eval" && r.does_not_hold == 0)
    );
    assert_eq!(report.subjects[0].name, "core-eval");
    assert_eq!(report.subjects[0].kind, "specification");
    assert_eq!(
        report.subjects[0].runtime_holds,
        manifest.cases.iter().filter(|p| !p.modules()).count()
            - report.subjects[0].static_refusal_holds
    );
    assert_eq!(report.subjects[0].does_not_hold, 0);

    // Dynamic rule/step obligations measured live on `semantics/kayo-lang/spec/`
    let rule_ob = report
        .axes
        .iter()
        .find(|a| a.key == "rule-obligations")
        .expect("dynamic rule obligations axis");
    assert!(rule_ob.total >= 250, "expected >= 250 tracked spec functions");
    assert!(rule_ob.passed >= 240, "expected >= 240 dynamically reached spec functions");

    // Per-production grammar coverage measured live on `semantics/kayo-lang/spec/syntax.kayo` (100%!)
    let gram_cov = report
        .axes
        .iter()
        .find(|a| a.key == "grammar-obligations")
        .expect("grammar-obligations axis");
    let unreached_g: Vec<&str> = report
        .coverage
        .grammar_productions
        .iter()
        .filter(|r| r.hits == 0)
        .map(|r| r.rule.as_str())
        .collect();
    assert_eq!(
        gram_cov.passed, gram_cov.total,
        "all KayoLang grammar productions must be exercised ({}/{} reached); unreached={unreached_g:?}",
        gram_cov.passed, gram_cov.total
    );
    assert_eq!(gram_cov.status, AxisStatus::Pass);

    let diagnostics = report
        .axes
        .iter()
        .find(|a| a.key == "compiler-diagnostics")
        .expect("compiler-diagnostics axis");
    let uncovered: Vec<&str> = report
        .gaps
        .iter()
        .filter(|g| g.axis == "compiler-diagnostics")
        .map(|g| g.id.as_str())
        .collect();
    assert_eq!(
        diagnostics.passed, diagnostics.total,
        "every static refusal code must have a refusing corpus case; uncovered={uncovered:?}"
    );
    assert_eq!(diagnostics.status, AxisStatus::Pass);

    // Every declared hillclimb obligation must be reached.
    let decl_ob = report
        .axes
        .iter()
        .find(|a| a.key == "declared-obligations")
        .expect("declared obligations axis");
    assert_eq!(decl_ob.passed, decl_ob.total, "all FLOW.toml obligations must be reached");
    assert_eq!(decl_ob.status, AxisStatus::Pass);
    assert!(decl_ob.total >= 51);

    // Every curated misunderstanding must be killed by the self-hosted spec.
    let curated = report
        .axes
        .iter()
        .find(|a| a.key == "curated-mutations")
        .expect("curated mutations axis");
    assert_eq!(curated.passed, curated.total, "all MUTATIONS.toml entries must be killed");
    assert!(curated.total >= 47);
    assert_eq!(curated.status, AxisStatus::Pass);

    // User-declared [[property]] entries in FLOW.toml (equivalent_outputs + distinct_outputs)
    let prop_ax = report
        .axes
        .iter()
        .find(|a| a.key == "properties")
        .expect("declared properties axis");
    assert_eq!(prop_ax.passed, report.properties.len());
    assert_eq!(prop_ax.total, report.properties.len());
    assert_eq!(prop_ax.status, AxisStatus::Pass);

    // Formal Proofs target `kayo-lang` itself: Z3 laws (10/10) + `KayoLang` LR(1) grammar unambiguity (1/1)!
    let z3_ax = report
        .axes
        .iter()
        .find(|a| a.key == "z3-laws")
        .expect("z3-laws axis");
    assert_eq!(z3_ax.passed, 10);
    assert_eq!(z3_ax.status, AxisStatus::Pass);

    let gram_ax = report
        .axes
        .iter()
        .find(|a| a.key == "grammar-unambiguity")
        .expect("grammar-unambiguity axis");
    assert_eq!(gram_ax.passed, 1);
    assert_eq!(gram_ax.total, 1);
    assert_eq!(gram_ax.status, AxisStatus::Pass);
    assert_eq!(report.proofs.grammars.len(), 1);
    assert_eq!(report.proofs.grammars[0].grammar_name, "KayoLang");
    assert_eq!(report.proofs.grammars[0].class, GrammarClass::Lr1);
    assert!(report.proofs.grammars[0].proved_unambiguous);

    assert_eq!(
        report.cases.len(),
        manifest.cases.len()
            + report
                .cases
                .iter()
                .filter(|c| c.id.starts_with("spec::"))
                .count()
    );
    assert!(
        report.coverage.static_refusal_codes.len() >= 38,
        "expected >= 38 static refusal codes"
    );

    let bad_law_spec = repo_root().join("semantics/kayo-lang/corpus/16-extern-hook-and-law.kayo");
    let bad_law_rep = run_audit(&bad_law_spec, &opts).expect("audit 16-extern-hook-and-law");
    assert_eq!(bad_law_rep.proofs.laws_unknown, 2);
    assert_eq!(bad_law_rep.proofs.lean_pending_laws.len(), 2);
    if lean_toolchain_available() {
        use kayo_dsl::lang::backend::lean::obligations::Check;
        assert!(
            bad_law_rep
                .proofs
                .lean_checks
                .values()
                .any(|c| matches!(c, Check::Falsified { witness, .. } if witness == "0")),
            "expected a falsified law with witness 0, got {:?}",
            bad_law_rep.proofs.lean_checks
        );
        assert!(!bad_law_rep.soundness_ok);
    }

    let codec_spec = repo_root().join("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo");
    let codec_rep = run_audit(&codec_spec, &opts).expect("audit 08-bidirectional-mapping");
    assert!(codec_rep.axes.iter().any(|a| a.key == "lean-roundtrips"));
    let codec_html = render_audit_html(&codec_rep, false);
    assert!(codec_html.contains("Codec Roundtrips (within declared domains) [Lean 4]"));

    let clean_spec = repo_root().join("semantics/kayo-lang/corpus/69-compose-law-and-z3.kayo");
    let clean_rep = run_audit(&clean_spec, &opts).expect("audit clean spec");
    assert!(
        clean_rep.soundness_ok,
        "expected clean spec soundness_ok, got: {:?}",
        clean_rep.soundness_failures
    );
    assert!(clean_rep.axes.iter().any(|a| a.key == "lean-step-sound"));
    assert!(clean_rep.axes.iter().any(|a| a.key == "z3-bounds"));
    assert!(
        clean_rep.properties.is_empty(),
        "spec with no declared [[property]] should emit zero property rows"
    );
    let clean_html = render_audit_html(&clean_rep, false);
    assert!(clean_html.contains("Step Soundness [Lean 4]"));
    assert!(clean_html.contains("Arithmetic Bounds [Z3, advisory]"));

    let next_txt = render_next_text(&report, 10);
    assert!(next_txt.contains("kayo hillclimb ("));
    assert!(next_txt.contains("Subject Checks (projection: result (end)"));

    let html_static = render_audit_html(&report, false);
    assert!(html_static.contains("const SERVE_MODE = false;"));
    assert!(html_static.contains("score-tbl"));
    assert!(html_static.contains("Checks &amp; Projections (Subjects)"));
    assert!(html_static.contains("Declared Properties (hillclimb.toml)"));
    assert!(html_static.contains("Declared Obligations (hillclimb.toml)"));
    assert!(html_static.contains("Spec Misunderstandings (MUTATIONS.toml)"));
    assert!(html_static.contains("Grammar Unambiguity [LL(1) / LR(1)]"));
    assert!(html_static.contains("KayoLang"));
    assert!(html_static.contains("help-pop"));

    let html_live = render_audit_html(&report, true);
    assert!(html_live.contains("const SERVE_MODE = true;"));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end spec-driven FLOW.toml audit fixture with grammar, mutations, and Z3 law"
)]
fn spec_driven_flow_audits_spec_grammar_coverage_and_mutations_against_corpus() {
    use std::fs;
    let tmp = std::env::temp_dir().join(format!(
        "kayo-spec-flow-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("corpus")).expect("mkdir corpus");

    let spec_src = r#"
tokens CalcLex {
    #[skip] Ws  = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}

enum CProg {
    Run(CExpr),
}

enum CExpr {
    Lit(Int),
    Add(CExpr, CExpr),
    Mul(CExpr, CExpr),
    Div(CExpr, CExpr),
}

grammar Calc : CalcLex <-> CProg {
    CProg {
        e:CExpr <-> CProg::Run(e);
    }

    CExpr {
        "(" e ")" <-> e;
        Num(n) <-> CExpr::Lit(n);
        a "*" b <-> CExpr::Mul(a, b);
        a "/" b <-> CExpr::Div(a, b);
        a "+" b <-> CExpr::Add(a, b);

        precedence {
            left CExpr::Mul, CExpr::Div;
            left CExpr::Add;
        }
    }
}

fn eval_expr(e: CExpr) -> Result<Int, Str> {
    match e {
        CExpr::Lit(n) => Result::Ok(n),
        CExpr::Add(a, b) => Result::Ok(eval_expr(a)? + eval_expr(b)?),
        CExpr::Mul(a, b) => Result::Ok(eval_expr(a)? * eval_expr(b)?),
        CExpr::Div(a, b) => {
            let rhs = eval_expr(b)?;
            if rhs == 0 {
                Result::Err("div-zero")
            } else {
                Result::Ok(eval_expr(a)? / rhs)
            }
        }
    }
}

fn eval_source(src: Str) -> Result<Str, Str> {
    match Calc_parse_str(src) {
        Option::Some(CProg::Run(e)) => {
            let v = eval_expr(e)?;
            Result::Ok(if v == 7 { "7" } else if v == 14 { "14" } else { "other" })
        },
        Option::None => Result::Err("parse-error"),
    }
}

law add_comm_spec: forall x: Int, y: Int .
    (x >= -9223372036854775808 && x <= 9223372036854775807 &&
     y >= -9223372036854775808 && y <= 9223372036854775807) ==> x + y == y + x;

test smoke { eval_source("1 + 2 * 3") }
"#;
    fs::write(tmp.join("calc.kayo"), spec_src).expect("write spec");
    fs::write(tmp.join("corpus/01-prec.calc"), "1 + 2 * 3").expect("write 01");
    fs::write(tmp.join("corpus/02-paren.calc"), "(1 + 2 * 3)").expect("write 02");
    fs::write(tmp.join("corpus/03-refuse-div-zero.calc"), "10 / 0").expect("write 03");

    let flow_toml = r#"
[spec]
entry = "calc.kayo"
driver = "source"
eval = "eval_source"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "expected"
role = "oracle"

[audit]
title = "Calc Language Spec"
grammar_class = "lr1"

[[case]]
id = "01-prec"
file = "corpus/01-prec.calc"
expect = "ok:7"

[[case]]
id = "02-paren"
file = "corpus/02-paren.calc"
expect = "ok:7"

[[case]]
id = "03-refuse-div-zero"
file = "corpus/03-refuse-div-zero.calc"
expect = "refused:div-zero"

[[obligation]]
id = "div-by-zero-refused"
category = "semantics"
refusals = ["div-zero"]

[[property]]
name = "parens-preserve-value"
relation = "equivalent_outputs"
cases = ["01-prec", "02-paren"]
"#;
    fs::write(tmp.join("FLOW.toml"), flow_toml).expect("write FLOW.toml");

    let mut_toml = r#"
[[mutation]]
id = "add-uses-sub"
  [[mutation.edit]]
  file = "calc.kayo"
  find = "Result::Ok(eval_expr(a)? + eval_expr(b)?)"
  replace = "Result::Ok(eval_expr(a)? - eval_expr(b)?)"

[[mutation]]
id = "div-zero-returns-zero"
  [[mutation.edit]]
  file = "calc.kayo"
  find = "Result::Err(\"div-zero\")"
  replace = "Result::Ok(0)"
"#;
    fs::write(tmp.join("MUTATIONS.toml"), mut_toml).expect("write MUTATIONS.toml");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        run_mutations: true,
        mutation_cap: 8,
        run_prove: true,
        run_fuzz: true,
        next_limit: 10,
        gate: false,
        paranoid: false,
        prune: false,
        prune_domain: None,
    };
    let report = run_audit(&tmp.join("FLOW.toml"), &opts).expect("run spec-flow audit");
    let override_opts = AuditOptions {
        legs: vec![CompareLeg::Symbolic],
        legs_source: LegsSource::Cli,
        run_mutations: false,
        run_prove: false,
        ..AuditOptions::default()
    };
    let overridden = run_audit(&tmp, &override_opts).expect("override manifest legs");
    assert_eq!(
        overridden.subjects[0].run_status,
        LegRunStatus::NotRun(NotRunReason::DisabledByCli)
    );
    assert_eq!(overridden.subjects[2].runtime_holds, 3);
    assert_eq!(
        overridden.cases[0].legs["core-eval"].status,
        LegCellStatus::NotRun
    );
    assert_eq!(
        overridden.cases[0].legs["symbolic"].status,
        LegCellStatus::Agree
    );
    let _ = fs::remove_dir_all(&tmp);

    assert_eq!(report.mode, "spec-flow");
    assert!(
        report.soundness_ok,
        "expected spec-flow soundness_ok, failures={:?}",
        report.soundness_failures
    );

    // 1. Spec vs Corpus checks: 3/3 Holds
    let checks = report.axes.iter().find(|a| a.key == "checks").expect("checks");
    assert_eq!(checks.passed, 3);
    assert_eq!(checks.failed, 0);

    // 2. Dynamic coverage of `calc.kayo` functions across all corpus programs
    assert!(
        report
            .coverage
            .rules
            .iter()
            .any(|r| r.scope == "calc" && r.rule == "fn::eval_expr" && r.hits > 0),
        "expected dynamic fn coverage on calc.kayo: {:?}",
        report.coverage.rules
    );

    // 3. Declared refusal obligation reached
    assert!(report.coverage.obligations.iter().all(|o| o.reached));

    // 4. Curated MUTATIONS.toml actually executed against corpus: 2/2 killed!
    let cur = report.curated_mutations.as_ref().expect("curated mutations");
    assert!(cur.executed, "expected MUTATIONS.toml to execute");
    assert_eq!(cur.total, 2);
    assert_eq!(cur.killed, 2, "expected 2/2 killed, survived={:?}", cur.survived);
    assert!(report.axes.iter().any(|a| a.key == "curated-mutations"));

    // 5. Formal proofs targeted `calc.kayo` itself (grammar proved LR(1), law proved by Z3!)
    assert_eq!(report.proofs.grammars.len(), 1);
    assert_eq!(report.proofs.grammars[0].case_id, "calc");
    assert_eq!(report.proofs.grammars[0].grammar_name, "Calc");
    assert_eq!(report.proofs.grammars[0].class, GrammarClass::Lr1);
    assert!(report.proofs.grammars[0].meets_requirement);
    assert_eq!(report.proofs.laws_proved, 1);

    // 6. Metamorphic property holds
    assert_eq!(report.properties.len(), 1);
    assert!(report.properties[0].holds);
}

#[test]
fn self_hosted_spec_tests_pin_smoke_and_private_import() {
    use kayo_dsl::lang::compare::canonicalize_val;
    use kayo_dsl::lang::core_eval::{EvalOutcome, eval_tests_batch_with_wasm_hooks};
    use kayo_dsl::lang::elaborate_project_or_path;

    let core = elaborate_project_or_path(&repo_root().join("semantics/kayo-lang/spec/kayo.toml"))
        .expect("elaborate self-hosted spec/kayo.toml");
    let tests: Vec<_> = core.tests.iter().collect();
    let outcomes = eval_tests_batch_with_wasm_hooks(&core, &tests, &std::collections::BTreeMap::new());
    let got: Vec<(String, String)> = tests
        .iter()
        .zip(&outcomes)
        .map(|(t, o)| match o {
            EvalOutcome::Finished(v) => (t.name.clone(), canonicalize_val(v)),
            other @ (EvalOutcome::Refused(_) | EvalOutcome::Incomplete { .. }) => {
                (t.name.clone(), format!("{other:?}"))
            }
        })
        .collect();
    assert_eq!(
        got,
        vec![
            (
                "self_hosted_kayo_smoke".to_owned(),
                "tuple(ok(str(\"int(42)\")), tuple(err(str(\"non-exhaustive-match\")), ok(str(\"some(int(3))\"))))".to_owned()
            ),
            (
                "self_hosted_private_import".to_owned(),
                "tuple(err(str(\"private-import\")), tuple(ok(str(\"ok\")), tuple(err(str(\"private-import\")), ok(str(\"ok\")))))".to_owned()
            ),
        ]
    );
}

fn default_flow_audit() -> &'static AuditReport {
    static REPORT: std::sync::OnceLock<AuditReport> = std::sync::OnceLock::new();
    REPORT.get_or_init(|| {
        run_audit(
            &repo_root().join("semantics/kayo-lang"),
            &AuditOptions::default(),
        )
        .expect("audit default manifest")
    })
}

#[test]
fn kayo_lang_audit_lists_five_canonical_legs() {
    let report = default_flow_audit();
    assert_eq!(
        report
            .canonical_legs
            .iter()
            .map(|h| h.name.as_str())
            .collect::<Vec<_>>(),
        ["core-eval", "native", "symbolic", "kore-lean", "lean"]
    );
    assert!(
        report
            .subjects
            .iter()
            .any(|r| r.name == "static-check:core-eval" && r.does_not_hold == 0)
    );
    assert_eq!(report.subjects[5].name, "oracle:kayo-dsl");
    assert_eq!(report.canonical_legs[0].run_status, LegRunStatus::Ran);
    assert_eq!(report.canonical_legs[1].run_status, LegRunStatus::Ran);
    for h in &report.canonical_legs[2..] {
        assert_eq!(
            h.run_status,
            LegRunStatus::NotRun(NotRunReason::DisabledByManifest)
        );
    }
    let axis = report
        .axes
        .iter()
        .find(|a| a.key == "canonical-legs")
        .expect("leg axis");
    assert_eq!(
        (axis.status, axis.passed, axis.uncovered),
        (AxisStatus::Warn, 2, 3)
    );
    assert_eq!(
        report
            .gaps
            .iter()
            .filter(|g| g.axis == "canonical-legs")
            .count(),
        3
    );
    let html = render_audit_html(report, false);
    let skipped: Vec<_> = html
        .lines()
        .filter(|l| l.contains("sub-row") && l.contains("NOT RUN"))
        .collect();
    assert_eq!(skipped.len(), 3);
    assert!(skipped.iter().all(|row| !row.contains("100%")));
    assert!(html.contains("Lean 4.37.0") && html.contains("prover-grid"));
    let pkg = report
        .proofs
        .lean_proof_package
        .as_ref()
        .expect("proof package");
    let benchmark: toml::Value = toml::from_str(include_str!(
        "../../../../semantics/kayo-lang/lean/BENCHMARK.toml"
    ))
    .expect("benchmark");
    let current = &benchmark["current"];
    assert_eq!(
        pkg.theorems.and_then(|v| i64::try_from(v).ok()),
        current["theorems"].as_integer()
    );
    assert_eq!(
        pkg.warm_ms.and_then(|v| i64::try_from(v).ok()),
        current["warm_ms"].as_integer()
    );
    // Live `lake check` runs when `laws_unknown > 0` and populates audit_passed/axioms directly
    // from the kernel verifier (never from BENCHMARK.toml).
    assert_eq!(pkg.audit_passed, Some(true));
    assert!(pkg.verified_theorems.is_some_and(|n| n > 0));
    assert_eq!(
        pkg.axioms,
        vec![
            "Classical.choice".to_owned(),
            "Quot.sound".to_owned(),
            "propext".to_owned()
        ]
    );
    assert!(
        report
            .coverage
            .runtime_refusal_codes
            .values()
            .flatten()
            .any(|id| id.starts_with("61-"))
    );
}

#[test]
fn corpus_file_audit_lists_five_legs() {
    let path = repo_root().join("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        ..AuditOptions::default()
    };
    let report = run_audit(&path, &opts).expect("audit single file");
    let timings = report.phase_timings_ms.as_ref().expect("timed audit");
    assert_eq!(
        timings.total_ms,
        timings.flow_ms
            + timings.coverage_ms
            + timings.curated_mutations_ms
            + timings.auto_mutations_ms
            + timings.fuzz_ms
            + timings.proofs_ms
            + timings.fmt_ms
    );
    let mut legacy = serde_json::to_value(&report).expect("serialize audit");
    assert!(
        legacy
            .as_object_mut()
            .expect("audit object")
            .remove("phase_timings_ms")
            .is_some()
    );
    let decoded: AuditReport = serde_json::from_value(legacy).expect("legacy report");
    assert!(decoded.phase_timings_ms.is_none());
    assert_eq!(report.subjects.len(), 5);
    assert_eq!(report.canonical_legs.len(), 5);
    assert_eq!(report.cases[0].legs.len(), 5);
    for h in &report.canonical_legs[1..] {
        assert_eq!(
            h.run_status,
            LegRunStatus::NotRun(NotRunReason::DisabledByCli)
        );
        assert_eq!(report.cases[0].legs[&h.name].status, LegCellStatus::NotRun);
    }
    assert!(report.soundness_ok);
}

#[test]
fn spec_self_tests_run_on_all_legs() {
    let report = default_flow_audit();
    let have_kore_lean = kore_lean_binary().is_some() && lean_toolchain_available();
    assert!(report.soundness_ok, "{:?}", report.soundness_failures);
    let cases: Vec<_> = report
        .cases
        .iter()
        .filter(|c| c.group_key == "spec-self-tests")
        .collect();
    assert_eq!(cases.len(), 2);
    let smoke = cases
        .iter()
        .find(|c| c.id == "spec::self_hosted_kayo_smoke")
        .expect("self-test");
    assert_eq!(
        smoke.outcome_summary,
        r#"tuple(ok(str("int(42)")), tuple(err(str("non-exhaustive-match")), ok(str("some(int(3))"))))"#
    );
    for case in cases {
        assert_eq!(case.legs.len(), 5);
        for leg in CompareLeg::CANONICAL {
            let cell = &case.legs[leg.as_str()];
            match cell.status {
                LegCellStatus::NotRun if leg != CompareLeg::KoreLean || !have_kore_lean => {
                    assert!(
                        cell.detail
                            .as_deref()
                            .is_some_and(|d| d.contains("toolchain"))
                    );
                }
                _ => assert_eq!(
                    cell.status,
                    LegCellStatus::Agree,
                    "{} {leg:?}: {cell:?}",
                    case.id
                ),
            }
        }
    }
}

#[test]
fn per_leg_cell_disagreement_is_isolated() {
    use kayo_dsl::lang::flow::{CasePins, PreparedVector, VectorProjection, grade_vector_leg_outcomes};
    let vector = PreparedVector {
        id: "synthetic".into(),
        kayo_test_src: String::new(),
        test_name: "t".into(),
        oracle_outcome: Some("finished:int(1)".into()),
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Raw,
        limits: kayo_dsl::lang::core_eval::NormativeLimits::DEFAULT,
    };
    let outputs = CompareLeg::CANONICAL
        .into_iter()
        .map(|leg| {
            let value = if leg == CompareLeg::Native {
                "int(2)"
            } else {
                "int(1)"
            };
            (
                leg,
                vec![CanonicalOutcome::Finished {
                    value: value.into(),
                }],
            )
        })
        .collect();
    let flow = grade_vector_leg_outcomes(
        &vector,
        None,
        CasePins::default(),
        &CompareLeg::CANONICAL,
        &outputs,
        0,
    );
    assert!(!flow.holds);
    assert_eq!(flow.leg_verdicts.len(), 5);
    for (name, verdict) in &flow.leg_verdicts {
        let cell = LegCell::from_verdict(verdict, flow.legs.get(name).cloned());
        assert_eq!(
            cell.status,
            if name == "native" {
                LegCellStatus::Disagree
            } else {
                LegCellStatus::Agree
            }
        );
    }
}

#[test]
fn unavailable_only_selection_never_counts_as_agreement() {
    if kore_lean_binary().is_some() && lean_toolchain_available() {
        return;
    }
    let file = repo_root().join("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo");
    let opts = AuditOptions {
        legs_source: LegsSource::Cli,
        legs: vec![CompareLeg::KoreLean],
        run_mutations: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&file, &opts).expect("audit unavailable leg");
    assert!(report.soundness_ok);
    let checks = report.axes.iter().find(|a| a.key == "checks").expect("checks");
    assert_eq!((checks.passed, checks.uncovered, checks.status), (0, 1, AxisStatus::Warn));
    assert_eq!(report.cases[0].legs["kore-lean"].status, LegCellStatus::NotRun);
    if kore_lean_binary().is_none() {
        assert_eq!(report.canonical_legs[3].run_status, LegRunStatus::NotRun(
            NotRunReason::ToolchainMissing { tool: "kore-lean".to_owned() }
        ));
    }
}

fn audit_fixture(path: &str) -> AuditReport {
    run_audit(
        &repo_root().join(path),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: LegsSource::Cli,
            run_mutations: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("audit")
}

#[test]
fn round2_empty_corpus() {
    let report = audit_fixture("lean/kayo-prelude");
    assert!(!report.gate_ok);
    for key in ["checks", "canonical-legs"] {
        let axis = report.axes.iter().find(|a| a.key == key).expect("axis");
        assert_eq!(axis.status, AxisStatus::Warn);
        assert!(axis.pct_display.contains("0 cases"), "{axis:?}");
    }
}

#[test]
fn round2_standalone_imports() {
    let report = audit_fixture("semantics/kayo-lang/spec/main.kayo");
    assert_eq!(report.proofs.laws_proved, 10);
    assert_eq!(report.cases.len(), 2);
    assert!(
        report
            .cases
            .iter()
            .all(|case| case.outcome_kind == "finished")
    );
}

#[test]
fn round2_runtime_refusal_law() {
    let report = audit_fixture("semantics/kayo-lang/corpus/30-refuse-law-violated.kayo");
    assert!(
        report
            .proofs
            .laws
            .iter()
            .any(|law| law.law_name == "supply_conserved" && law.status == "refuted")
    );
    assert!(!report.soundness_ok);
}

#[test]
fn round3_no_tests() {
    let r = audit_fixture("semantics/kayo-lang/spec/ast.kayo");
    let checks = r.axes.iter().find(|a| a.key == "checks").expect("checks");
    assert!(r.soundness_ok && !r.gate_ok && r.cases.is_empty());
    assert_eq!(
        (checks.passed, checks.total, checks.status),
        (0, 0, AxisStatus::Warn)
    );
    assert_eq!(checks.pct_display, "NOT RUN — no tests declared");
    assert!(r.gaps.iter().any(|g| g.id == "no-tests"));
}

#[test]
fn round3_directory_imports() {
    let report = audit_fixture("semantics/kayo-lang/spec");
    assert!(report.gate_ok && report.soundness_ok);
    assert_eq!((report.cases.len(), report.proofs.laws_proved), (2, 10));
    assert!(report.cases.iter().all(|c| c.outcome_kind == "finished"));
}

#[test]
fn round3_unmanifested_directory() {
    use std::fs;
    let dir = std::env::temp_dir().join(format!("kayo-audit-imports-{}", std::process::id()));
    fs::create_dir(&dir).expect("create audit fixtures");
    fs::write(dir.join("lib.kayo"), "pub fn one() -> Int { 1 }").expect("write library");
    let path = dir.to_str().expect("fixture path");
    let empty = audit_fixture(path);
    assert!(empty.soundness_ok && !empty.gate_ok && empty.cases.is_empty());
    assert!(empty.gaps.iter().any(|g| g.id == "no-tests"));
    fs::write(
        dir.join("main.kayo"),
        "import lib::{one}; test a { one() } test b { one() + 1 }",
    )
    .expect("write importer");
    fs::write(dir.join("independent.kayo"), "test c { 3 }").expect("write standalone file");
    let report = audit_fixture(path);
    fs::remove_dir_all(dir).expect("clean audit fixtures");
    assert!(report.gate_ok && report.soundness_ok);
    assert_eq!(report.cases.len(), 3);
    assert!(report.cases.iter().all(|c| c.outcome_kind == "finished"));
}

#[test]
fn round4_zero_test_static_refusals() {
    for path in [
        "semantics/kayo-lang/compiler-refusals/linear-shadowing.kayo",
        "semantics/kayo-lang/compiler-refusals",
    ] {
        let report = audit_fixture(path);
        let checks = report
            .axes
            .iter()
            .find(|a| a.key == "checks")
            .expect("checks");
        assert_eq!(
            (checks.passed, checks.total, checks.status),
            (0, 0, AxisStatus::Warn)
        );
        assert!(!report.gate_ok && report.cases.is_empty());
        assert_eq!(report.spec_properties.len(), 10);
        assert!(report.gaps.iter().any(|g| g.id == "no-tests"));
        assert!(
            report
                .coverage
                .static_refusal_codes
                .contains_key("linear-shadowing")
        );
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end grammar production coverage and gap reporting fixture"
)]
fn grammar_production_coverage_reports_unreached_rules_in_next() {
    use std::fs;
    let tmp = std::env::temp_dir().join(format!(
        "kayo-grammar-cov-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("corpus")).expect("mkdir corpus");

    let spec_src = r#"
tokens MiniLex {
    #[skip] Ws  = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}
enum MExpr {
    Lit(Int),
    Add(MExpr, MExpr),
    Sub(MExpr, MExpr),
}
grammar MiniCalc : MiniLex <-> MExpr {
    MExpr {
        Num(n) <-> MExpr::Lit(n);
        a "+" b <-> MExpr::Add(a, b);
        a "-" b <-> MExpr::Sub(a, b);
        precedence {
            left MExpr::Add, MExpr::Sub;
        }
    }
}
fn eval_e(e: MExpr) -> Int {
    match e {
        MExpr::Lit(n) => n,
        MExpr::Add(a, b) => eval_e(a) + eval_e(b),
        MExpr::Sub(a, b) => eval_e(a) - eval_e(b),
    }
}
fn eval_src(src: Str) -> Result<Str, Str> {
    match MiniCalc_parse_str(src) {
        Option::Some(e) => {
            let v = eval_e(e);
            Result::Ok(if v == 3 { "3" } else { "1" })
        },
        Option::None => Result::Err("parse-error"),
    }
}
test smoke { eval_src("1 + 2") }
"#;
    fs::write(tmp.join("spec.kayo"), spec_src).expect("write spec");
    fs::write(tmp.join("corpus/01-add.txt"), "1 + 2").expect("write 01");
    let manifest_partial = r#"
[spec]
entry = "spec.kayo"
driver = "source"
eval = "eval_src"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "expected"
role = "oracle"

[hillclimb]
title = "MiniCalc Grammar Coverage"
grammar_class = "lr1"

[[case]]
id = "01-add"
file = "corpus/01-add.txt"
expect = "ok:3"
"#;
    fs::write(tmp.join("hillclimb.toml"), manifest_partial).expect("write hillclimb.toml");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        run_mutations: false,
        run_prove: true,
        next_limit: 20,
        gate: true,
        ..AuditOptions::default()
    };
    let r1 = run_audit(&tmp, &opts).expect("audit partial grammar coverage");
    let g1 = r1
        .axes
        .iter()
        .find(|a| a.key == "grammar-obligations")
        .expect("grammar-obligations axis");
    assert_eq!((g1.passed, g1.total, g1.uncovered), (2, 3, 1));
    assert_eq!(g1.status, AxisStatus::Warn);
    assert!(r1.gate_ok, "{:?}", r1.gate_failures);
    let next = render_next_text(&r1, opts.next_limit);
    assert!(
        next.lines().any(|line| line.contains("(grammar-obligations)")
            && line.contains("Sub")
            && line.contains("unreached (0 hits)")),
        "{next}"
    );
    let html = render_audit_html(&r1, false);
    assert!(html.contains("Grammar Productions (dynamic hits)"));

    fs::write(tmp.join("corpus/02-sub.txt"), "3 - 2").expect("write 02");
    let manifest_full = format!(
        "{manifest_partial}\n[[case]]\nid = \"02-sub\"\nfile = \"corpus/02-sub.txt\"\nexpect = \"ok:1\"\n"
    );
    fs::write(tmp.join("hillclimb.toml"), manifest_full).expect("update hillclimb.toml");
    let r2 = run_audit(&tmp, &opts).expect("audit full grammar coverage");
    let g2 = r2
        .axes
        .iter()
        .find(|a| a.key == "grammar-obligations")
        .expect("grammar-obligations axis");
    assert_eq!((g2.passed, g2.total), (3, 3));
    assert_eq!(g2.status, AxisStatus::Pass);
    assert!(r2.gate_ok, "{:?}", r2.gate_failures);
    assert!(!r2.gaps.iter().any(|g| g.axis == "grammar-obligations"));

    let _ = fs::remove_dir_all(&tmp);
}

const GENERICS_GRAMMAR: &str =
    include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-a.kayo");

#[test]
fn contextual_splits_consume_every_residual_closer() {
    use kayo_dsl::lang::compare::CompareLeg;
    let src = GENERICS_GRAMMAR;
    for shift in [">>>", ">>>>"] {
        let nested = if shift == ">>>" {
            "Map<Int, List<List<U8>>>"
        } else {
            "Map<Int, List<List<List<U8>>>>"
        };
        let source = src
            .replace(
                "Map<Int, List<List<U8>>> = 16 >> 2",
                &format!("{nested} = 16 {shift} 2"),
            )
            .replace(r#"a ">>" b"#, &format!(r#"a "{shift}" b"#));
        let reference = kayo_dsl::lang::compare::evaluate_leg(CompareLeg::CoreEval, &source);
        assert!(format!("{reference:?}").contains("Shr"), "{reference:?}");
        assert_eq!(
            kayo_dsl::lang::compare::evaluate_leg(CompareLeg::Symbolic, &source),
            reference
        );
    }
}

#[test]
fn grammar_tiers_and_lossless_cst() {
    use kayo_dsl::lang::{
        eval_spec,
        core_eval::{Val, EvalOutcome},
    };
    // Same-level multi-operator left-associative Pratt parsing (`10 + 3 - 2 == Sub(Add(10, 3), 2)`)
    let pratt = r#"
        tokens Lex { Num : Int = "[0-9]+", }
        enum E { Lit(Int), Add(E, E), Sub(E, E) }
        grammar G : Lex <-> E {
            Num(n) <-> E::Lit(n);
            a "+" b <-> E::Add(a, b);
            a "-" b <-> E::Sub(a, b);
            precedence { left E::Add, E::Sub; }
        }
        test t { G_parse(["10", "+", "3", "-", "2"]) }
    "#;
    let res = eval_spec(pratt).expect("pratt eval");
    assert_eq!(
        res,
        EvalOutcome::Finished(Val::Some(Box::new(Val::Ctor(
            "E".into(),
            "Sub".into(),
            vec![
                Val::Ctor(
                    "E".into(),
                    "Add".into(),
                    vec![
                        Val::Ctor("E".into(), "Lit".into(), vec![Val::Z(10.into())]),
                        Val::Ctor("E".into(), "Lit".into(), vec![Val::Z(3.into())]),
                    ],
                ),
                Val::Ctor("E".into(), "Lit".into(), vec![Val::Z(2.into())]),
            ],
        ))))
    );

    tier_a_context_aware_lr1_splits_nested_generics_and_catches_lexical_clash();
    lossless_cst_span_provenance_and_unparse_roundtrip_agree_across_core_and_native();
    tier_b_world1_scanner_machine_drives_lr1_grammar_and_refuses_emits();
    tier_c_data_dependent_xml_raw_string_and_tlv_bytes_roundtrip();
}

fn tier_a_context_aware_lr1_splits_nested_generics_and_catches_lexical_clash() {
    use kayo_dsl::lang::compare::{CompareLeg, LegVerdict, compare_cases};

    // 1. Nested generics `List<List<List<Int>>>` AND bit-shift `a >> b` in ONE clean LR(1) grammar
    //    (ZERO `KOpenGeneric` / `>>` grammar hacks!) — proved LR(1) + CoreEval == NativeLayer parity!
    let src = GENERICS_GRAMMAR;
    let core = check_and_elaborate(&parse_program(src).expect("parse gen")).expect("elab gen");
    let proof = analyze_grammar("gen", &core.grammars[0], GrammarClassRequirement::Lr1);
    assert_eq!(
        proof.class,
        GrammarClass::Lr1,
        "GenLang must be strictly LR(1) with 0 conflicts & 0 lexical clashes: {:?}",
        proof.conflicts
    );
    assert!(proof.proved_unambiguous && proof.meets_requirement);

    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native];
    legs.push(CompareLeg::Symbolic);
    legs.extend(lean_toolchain_available().then_some(CompareLeg::Lean));
    legs.extend(kore_lean_binary().map(|_| CompareLeg::KoreLean));
    let cmp = compare_cases(
        &[("gen".to_owned(), PathBuf::from("gen.kayo"), src.to_owned())],
        &legs,
    );
    assert!(
        cmp.cases[0]
            .legs
            .values()
            .all(|v| matches!(v, LegVerdict::Agree)),
        "All available execution legs must agree on nested `>>>` + `>>`: {:?}",
        cmp.cases[0]
    );
    let out_s = format!("{:?}", cmp.cases[0].reference);
    assert!(
        out_s.contains("App") && out_s.contains("Shr"),
        "expected nested GTy::App and GExpr::Shr, got {out_s}"
    );

    // 2. Per-state lexical clash: two distinct token classes with identical pattern active in same LR state!
    let clash_src = r#"
tokens ClashLex {
    #[skip] Ws = "[ \t\r\n]+",
            IdA : Str = "[a-z]+",
            IdB : Str = "[a-z]+",
}
enum CNode {
    A(Str),
    B(Str),
}
grammar ClashG : ClashLex <-> CNode {
    CNode {
        IdA(x) <-> CNode::A(x);
        IdB(x) <-> CNode::B(x);
    }
}
test t { 0 }
"#;
    let clash_core =
        check_and_elaborate(&parse_program(clash_src).expect("parse clash")).expect("elab clash");
    let clash_proof =
        analyze_grammar("clash", &clash_core.grammars[0], GrammarClassRequirement::Lr1);
    assert!(
        !clash_proof.meets_requirement,
        "per-state lexical clash must fail LR(1) determinism check"
    );
    assert!(
        clash_proof.conflicts.iter().any(|c| c.contains("lexical clash")),
        "expected lexical clash diagnostic, got {:?}",
        clash_proof.conflicts
    );
}

fn lossless_cst_span_provenance_and_unparse_roundtrip_agree_across_core_and_native() {
    use kayo_dsl::lang::compare::{CompareLeg, LegVerdict, compare_cases};
    use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};

    let src = include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/t08-cst.kayo");
    // 1. CoreEval == NativeLayer 100% parity on `G_parse_cst`, `G_unparse_cst`, `G_unparse`, `cst.span`!
    let cmp = compare_cases(
        &[("t08".to_owned(), PathBuf::from("t08.kayo"), src.to_owned())],
        &[CompareLeg::CoreEval, CompareLeg::Native],
    );
    assert!(
        cmp.cases[0]
            .legs
            .values()
            .all(|v| matches!(v, LegVerdict::Agree)),
        "CoreEval and NativeLayer must agree on CST/Span/unparse: {:?}",
        cmp.cases[0]
    );
    let out_s = format!("{:?}", cmp.cases[0].reference);
    assert!(
        out_s.contains("bool(true)") && out_s.contains("( 1 + 2 ) * ( 10 - ( 3 - 2 ) )"),
        "expected lossless=true, ast_rt=true, minimal parens, got {out_s}"
    );

    // 2. Verify automatic `span_of(child_node)` side-table provenance with zero `span` AST fields!
    let span_src = format!(
        "{}\ntest child_span {{\n    match CalcG_parse_cst(\"10 + 20\") {{\n        Option::Some(cst) => match cst.ast {{\n            CExpr::Add(a, b) => (span_of(a).start, span_of(a).end, span_of(b).start, span_of(b).end),\n            _ => (0, 0, 0, 0),\n        }},\n        Option::None => (0, 0, 0, 0),\n    }}\n}}\n",
        src.split("test cst_and_unparse_laws").next().expect("prefix")
    );
    let core = check_and_elaborate(&parse_program(&span_src).expect("parse span")).expect("elab span");
    let res = eval_program(&core);
    assert_eq!(
        res,
        EvalOutcome::Finished(Val::Tuple(
            Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 0)),
            Box::new(Val::Tuple(
                Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 2)),
                Box::new(Val::Tuple(
                    Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 5)),
                    Box::new(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, 7)),
                )),
            )),
        )),
        "expected exact byte spans (0..2) for `10` and (5..7) for `20`"
    );
}

#[expect(clippy::too_many_lines, reason = "end-to-end Tier-B scanner machine + LR(1) grammar + Z3 refusal integration test")]
fn tier_b_world1_scanner_machine_drives_lr1_grammar_and_refuses_emits() {
    use kayo_dsl::lang::audit::grammar_analysis::{
        GrammarClass, GrammarClassRequirement, analyze_grammar,
    };
    use kayo_dsl::lang::check::check_and_elaborate;
    use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_program};
    use kayo_dsl::lang::parser::parse_program;

    // 1. Valid Tier B World-1 scanner machine (`tokens: List<Tok>` + `terminal Eof`, zero `emits`!)
    //    driving a strictly LR(1) grammar, plus fail-closed rejection on unrecognized chars (`@@@`).
    let src = include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-b.kayo");
    for (element, valid) in [("PyTok", true), ("Str", false)] {
        let source = format!(
            r#"{src} test typed {{ let ts: List<{element}> = PyGrammar_lex("pass"); ts }}"#
        );
        let program = parse_program(&source).expect("parse typed scanner");
        let result = check_and_elaborate(&program);
        assert_eq!(result.is_ok(), valid, "List<{element}>: {:?}", result.err());
    }
    let prog = parse_program(src).expect("parse Tier B program");
    let core = check_and_elaborate(&prog).expect("elaborate Tier B program");
    let mut g_proof = analyze_grammar("t09", &core.grammars[0], GrammarClassRequirement::Lr1);
    assert_eq!(g_proof.class, GrammarClass::Lr1);
    assert_eq!(g_proof.scanner_machine.as_deref(), Some("PyIndentScanner"));
    assert!(
        !g_proof.proved_unambiguous && !g_proof.meets_requirement,
        "Tier B scanner grammar must fail closed before Z3 scanner disjointness proof: {g_proof:?}"
    );
    let expected_pairs = core
        .smt
        .pairs
        .iter()
        .filter(|o| o.machine == "PyIndentScanner")
        .count();
    let z3_rep = kayo_dsl::lang::prove::prove_core_laws_with_z3(&core).expect("z3 scanner proof");
    let rows = z3_rep
        .overlaps
        .iter()
        .filter(|o| o.machine == "PyIndentScanner")
        .map(|o| {
            let status = if matches!(o.status, kayo_dsl::lang::prove::OverlapZ3Status::Disjoint) {
                "disjoint"
            } else {
                "not-disjoint"
            };
            (
                format!("{}::{}", o.rule_a, o.rule_b),
                status.to_owned(),
                o.detail.clone().unwrap_or_default(),
            )
        })
        .collect();
    kayo_dsl::lang::audit::grammar_analysis::upgrade_scanner_row(
        &mut g_proof,
        &kayo_dsl::lang::audit::grammar_analysis::ScannerDisjointness::Checked {
            expected_pairs,
            rows,
        },
    );
    assert!(
        g_proof.proved_unambiguous
            && g_proof.meets_requirement
            && g_proof.scanner_disjoint_proved == Some(true),
        "PyGrammar must be proved strictly LR(1) after Z3 scanner disjointness proof: {g_proof:?}"
    );

    let res = eval_program(&core);
    let EvalOutcome::Finished(Val::Tuple(ok_val, rest_pair)) = res else {
        panic!("expected finished tuple, got {res:?}");
    };
    let Val::Tuple(bad_indent_val, bad_char_val) = *rest_pair else {
        panic!("expected nested pair, got {rest_pair:?}");
    };
    let ok_s = format!("{ok_val:?}");
    assert!(
        ok_s.contains("outer") && ok_s.contains("inner") && ok_s.contains("Pass"),
        "expected nested PyStmt::Def(outer, [Def(inner, [Pass]), Pass]), got {ok_s}"
    );
    assert_eq!(*bad_indent_val, Val::None, "unindented def body must fail to parse");
    assert_eq!(*bad_char_val, Val::None, "unrecognized @@@ must fail closed (never reach Eof)");

    // 2. Negative tests: scanner machine with World-2 `emits` OR missing `tokens: List<Tok>` tape MUST be refused!
    let bad_emits_src = r"
enum Tok { A }
enum Ev { Tick }
enum Node { A }
machine BadScanner emits Ev {
    tapes { src: Str, tokens: List<Tok> }
    states { Scanning, terminal Eof }
    rule done: Scanning -> Eof {}
}
grammar BadG : BadScanner <-> Node {
    Node { Tok::A <-> Node::A; }
}
test t { 0 }
";
    let bad_prog = parse_program(bad_emits_src).expect("parse bad emits scanner");
    let err = check_and_elaborate(&bad_prog).expect_err("scanner with emits must be refused");
    assert!(
        err.to_string().contains("invalid-scanner-machine"),
        "expected invalid-scanner-machine refusal, got {err}"
    );

    let missing_tokens_src = r"
enum Tok { A }
enum Node { A }
machine MissingTokensScanner {
    tapes { src: Str }
    states { Scanning, terminal Eof }
    rule done: Scanning -> Eof {}
}
grammar MissingTokG : MissingTokensScanner <-> Node {
    Node { Tok::A <-> Node::A; }
}
test t { 0 }
";
    let missing_prog = parse_program(missing_tokens_src).expect("parse missing tokens scanner");
    let err2 = check_and_elaborate(&missing_prog).expect_err("scanner without tokens tape must be refused");
    assert!(
        err2.to_string().contains("invalid-scanner-machine"),
        "expected invalid-scanner-machine refusal for missing tokens tape, got {err2}"
    );

    // 3. Multi-mode scanner (`InCode` <-> `InString`) works natively with ZERO extra plumbing!
    let multimode_src =
        include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-b-modes.kayo");
    let mm_core = check_and_elaborate(&parse_program(multimode_src).expect("parse multimode"))
        .expect("elaborate multimode scanner");
    let EvalOutcome::Finished(Val::Tuple(mm_ok, mm_bad)) = eval_program(&mm_core) else {
        panic!("expected tuple from multimode scanner");
    };
    let mm_s = format!("{mm_ok:?}");
    assert!(
        mm_s.contains("Quoted") && mm_s.contains("hi") && mm_s.contains("Word"),
        "expected multi-mode InCode/InString parse result, got {mm_s}"
    );
    assert_eq!(*mm_bad, Val::None, "unterminated string stuck in InString must fail closed");
}

fn tier_c_data_dependent_xml_raw_string_and_tlv_bytes_roundtrip() {
    use kayo_dsl::lang::audit::grammar_analysis::{
        GrammarClass, GrammarClassRequirement, analyze_grammar,
    };
    use kayo_dsl::lang::check::check_and_elaborate;
    use kayo_dsl::lang::core_eval::eval_program;
    use kayo_dsl::lang::parser::parse_program;

    let src = include_str!("../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-c.kayo");
    let prog = parse_program(src).expect("parse Tier C program");
    let core = check_and_elaborate(&prog).expect("elaborate Tier C program");
    assert_eq!(core.grammars.len(), 3);
    for g in &core.grammars {
        let lr1_check = analyze_grammar("t10", g, GrammarClassRequirement::Lr1);
        assert_eq!(lr1_check.class, GrammarClass::DataDependent);
        assert!(
            !lr1_check.meets_requirement,
            "Tier C grammar `{}` must NOT satisfy LR(1)!",
            g.name
        );
        let dd_check = analyze_grammar("t10", g, GrammarClassRequirement::DataDependent);
        assert!(
            dd_check.meets_requirement,
            "Tier C grammar `{}` MUST satisfy DataDependent!",
            g.name
        );
    }

    let res = eval_program(&core);
    let out_s = format!("{res:?}");
    assert!(
        out_s.contains("Ctor(\"RawStr\", \"Lit\", [Str(\"a \\\"b\\\"# c\")])"),
        "expected parsed Rust raw string body, got {out_s}"
    );
    assert!(
        !out_s.contains("Bool(false)"),
        "all Tier C roundtrip & negative assertions must be true, got {out_s}"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "grammar class lattice and grammar_class_overrides gate test")]
fn grammar_class_lattice_and_per_grammar_overrides_enforced_by_gate() {
    use kayo_dsl::lang::audit::grammar_analysis::{GrammarClass, GrammarClassRequirement};
    use kayo_dsl::lang::audit::{AuditOptions, LegsSource, run_audit};

    // 1. Verify strict lattice ordering: ll1 ⊂ lr1 ⊂ glr ⊂ data_dependent ⊂ any
    assert!(GrammarClass::Ll1.satisfies(GrammarClassRequirement::Ll1));
    assert!(!GrammarClass::Lr1.satisfies(GrammarClassRequirement::Ll1));
    assert!(GrammarClass::Lr1.satisfies(GrammarClassRequirement::Lr1));
    assert!(!GrammarClass::GlrConflicts.satisfies(GrammarClassRequirement::Lr1));
    assert!(GrammarClass::GlrConflicts.satisfies(GrammarClassRequirement::Glr));
    assert!(!GrammarClass::DataDependent.satisfies(GrammarClassRequirement::Glr));
    assert!(GrammarClass::DataDependent.satisfies(GrammarClassRequirement::DataDependent));
    assert!(!GrammarClass::Ambiguous.satisfies(GrammarClassRequirement::DataDependent));
    assert!(GrammarClass::Ambiguous.satisfies(GrammarClassRequirement::Any));

    // 2. End-to-end `hillclimb.toml` with global `grammar_class = "lr1"`:
    //    - WITHOUT `grammar_class_overrides`: `XmlGrammar` fails `--gate`!
    //    - WITH `grammar_class_overrides = { XmlGrammar = "data_dependent" }`: `--gate` PASSES!
    let tmp = std::env::temp_dir().join(format!("kayo_grammar_gate_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("corpus")).expect("create corpus dir");

    let spec = r#"
tokens XmlLex {
    #[skip] Ws = "[ \t\r\n]+",
            Ident : Str = "[a-zA-Z_]+",
}
enum XmlNode {
    Elem(Str, List<XmlNode>),
    Text(Str),
}
grammar XmlGrammar : XmlLex <-> XmlNode {
    XmlNode {
        "<" open:Ident ">" kids:XmlNode* "</" close:Ident ">" <-> XmlNode::Elem(open, kids)
            where { requires close == open; };
        t:Ident <-> XmlNode::Text(t);
    }
}
tokens CalcLex {
    #[skip] Ws = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}
enum HExpr {
    Lit(Int),
    Add(HExpr, HExpr),
}
grammar HeaderExpr : CalcLex <-> HExpr {
    HExpr {
        Num(n) <-> HExpr::Lit(n);
        a "+" b <-> HExpr::Add(a, b);
        precedence { left HExpr::Add; }
    }
}
fn run_case(src: Str) -> Result<Str, Str> {
    match XmlGrammar_parse_str(src) {
        Option::Some(_) => Result::Ok("xml"),
        Option::None => match HeaderExpr_parse_str(src) {
            Option::Some(_) => Result::Ok("expr"),
            Option::None => Result::Err("parse-error"),
        },
    }
}
"#;
    std::fs::write(tmp.join("spec.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("corpus/01-xml.txt"), "<a>hi</a>").expect("write xml");
    std::fs::write(tmp.join("corpus/02-expr.txt"), "1 + 2").expect("write expr");

    let manifest_strict = r#"
[spec]
entry = "spec.kayo"
driver = "source"
eval = "run_case"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "expected"
role = "oracle"

[hillclimb]
title = "Strict LR1"
grammar_class = "lr1"

[[case]]
id = "01-xml"
file = "corpus/01-xml.txt"
expect = "ok:xml"

[[case]]
id = "02-expr"
file = "corpus/02-expr.txt"
expect = "ok:expr"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest_strict).expect("write strict manifest");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Fast,
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let rep_fail = run_audit(&tmp, &opts).expect("audit strict lr1 without override");
    assert!(
        !rep_fail.soundness_ok && !rep_fail.gate_ok,
        "XmlGrammar without override must fail grammar_class = \"lr1\""
    );

    let manifest_override = format!(
        "{manifest_strict}\n"
    ).replace(
        "grammar_class = \"lr1\"",
        "grammar_class = \"lr1\"\ngrammar_class_overrides = { XmlGrammar = \"data_dependent\" }",
    );
    std::fs::write(tmp.join("hillclimb.toml"), manifest_override).expect("write override manifest");

    let rep_ok = run_audit(&tmp, &opts).expect("audit lr1 with XmlGrammar override");
    assert!(
        rep_ok.soundness_ok && rep_ok.gate_ok,
        "XmlGrammar with explicit override must pass --gate! failures={:?}",
        rep_ok.gate_failures
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

fn external_semantics_dir(name: &str) -> PathBuf {
    if let Some(root) = std::env::var_os("KAYO_EXTERNAL_SEMANTICS_DIR") {
        return PathBuf::from(root).join(name);
    }
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join("semantics")
        .join(name)
}

#[test]
#[expect(clippy::too_many_lines, reason = "end-to-end showcase gate test for external mini-python and wire-and-ddg specs")]
fn showcase_specs_mini_python_and_wire_ddg_pass_full_hillclimb_gate() {
    use kayo_dsl::lang::audit::grammar_analysis::GrammarClass;
    use kayo_dsl::lang::audit::{AuditOptions, LegsSource, run_audit};

    let py_dir = external_semantics_dir("mini-python");
    let wire_dir = external_semantics_dir("wire-and-ddg");
    if !py_dir.join("hillclimb.toml").is_file() || !wire_dir.join("hillclimb.toml").is_file() {
        eprintln!(
            "skipping external showcase specs test (dirs not visible): {}, {}",
            py_dir.display(),
            wire_dir.display()
        );
        return;
    }

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Fast,
        run_mutations: true,
        mutation_cap: 8,
        run_prove: true,
        gate: true,
        ..AuditOptions::default()
    };

    // Showcase Spec #2: `../semantics/mini-python` (Tier B INDENT/DEDENT scanner + strictly LR(1) grammar)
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
    // 78 total pairs across 13 `Scanning` rules: 28 (`at_bol: true` vs `false`) are eliminated
    // statically by literal tape pattern matching, and all 50 remaining pairs are proved `Disjoint`
    // by live Z3 with sound pure-function UF (`found = 0`, `unknown = 0`)!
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

    // Showcase Spec #3: `../semantics/wire-and-ddg` (Tier A LR(1) + XML + Rust Raw Strings + TLV Bytes)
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

#[test]
fn pure_functions_emit_fuel_monotonicity_and_list_advisory_roots() {
    let dir = tempfile::tempdir().expect("project");
    let path = dir.path().join("pure.kayo");
    std::fs::write(
        &path,
        "partial fn count(n: Int) -> Int { if n > 0 { count(n - 1) } else { n } } test t { count(1) }",
    )
    .expect("source");
    let lean = dir.path().join("lean");
    std::fs::create_dir(&lean).expect("package");
    std::fs::write(lean.join("lakefile.lean"), "").expect("lakefile");
    std::fs::write(
        lean.join("freeze.txt"),
        "kayo-freeze/v3\nroots /\"Proofs\"\"count_ok\"/\"KayoSpec\"\"kayo_count_fuel_mono\"\n",
    )
    .expect("legacy roots");
    let report = run_audit(
        &path,
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: LegsSource::Fast,
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("audit");
    assert!(
        report.gate_ok && report.soundness_ok,
        "{:?}",
        report.gate_failures
    );
    assert!(report.proofs.lean_theorems.iter().any(|t| {
        t.kind == "fuel-monotonicity" && t.theorem_name.ends_with("_fuel_mono") && !t.zero_sorry
    }));
    assert!(
        report
            .axes
            .iter()
            .any(|a| a.key == "lean-fuel-mono" && a.uncovered > 0)
    );
    let package = report.proofs.lean_proof_package.as_ref().expect("package");
    assert_eq!(package.audit_passed, None);
    assert_eq!(
        package.theorem_names,
        ["KayoSpec.kayo_count_fuel_mono", "Proofs.count_ok"]
    );
    assert!(report.axes.iter().any(|a| a.key == "lean-proof-package"
        && !a.strict
        && a.uncovered == 2
        && a.failed == 0
        && a.passed == 0));
    let html = render_audit_html(&report, false);
    assert!(html.contains("Advisory · unverified · 2 theorems"));
    assert!(html.contains("1 handwritten · 1 auto-generated"));
}

#[test]
fn kernel_checked_package_lists_every_theorem_and_its_origin() {
    let report = default_flow_audit();
    let package = report.proofs.lean_proof_package.as_ref().expect("package");
    assert_eq!(
        package.audit_passed,
        Some(true),
        "{:?}",
        package.audit_detail
    );
    assert_eq!(package.verified_theorems, Some(package.theorem_names.len()));
    assert!(
        package
            .theorem_names
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    );
    let axis = report
        .axes
        .iter()
        .find(|a| a.key == "lean-proof-package")
        .expect("package axis");
    assert!(axis.strict && axis.failed == 0 && axis.passed == package.theorem_names.len());
    assert!(
        report
            .axes
            .iter()
            .any(|a| a.key == "lean-fuel-mono" && a.passed > 0)
    );
    let html = render_audit_html(report, false);
    assert!(html.contains("Lean Proof Package [Lean 4]"));
    let fold = html
        .split_once("<h2>Proof package</h2>")
        .expect("package panel")
        .1
        .split_once("<details class=\"fold-bar fold-ok\">")
        .expect("verified fold")
        .1
        .split_once("</details>")
        .expect("end fold")
        .0;
    assert!(fold.contains("KayoLangProofs.") && fold.contains("KayoSpec."));
    for name in &package.theorem_names {
        let origin = if name.starts_with("KayoSpec.") {
            "Auto-generated"
        } else {
            "Handwritten"
        };
        assert!(
            fold.contains(&format!("<code>{name}</code></td><td>{origin}</td>")),
            "{name}"
        );
    }
    let dir = tempfile::tempdir().expect("scratch");
    let path = dir.path().join("report.js");
    let js = html
        .split_once("<script>")
        .expect("script")
        .1
        .split_once("</script>")
        .expect("end")
        .0;
    std::fs::write(&path, js).expect("script file");
    assert!(
        kayo_process::ProcessSpec::new("node")
            .arg("--check")
            .arg(path)
            .run()
            .expect("node")
            .success()
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end verification of grammar unparse edges, Van Wyk cross-leg parity, and tooling gate"
)]
fn grammar_unparse_edges_van_wyk_parity_and_tooling_gate() {
    use kayo_dsl::lang::audit::{AuditOptions, LegsSource, run_audit};
    use kayo_dsl::lang::compare::{CompareLeg, evaluate_leg};

    // 1. TDD corpus fixture: multi-NT TypedNonTerm prec parens, U256 hex unparse,
    //    Comment-before-Ws join_sep, mutual pass-through cycle guard, and EBNF Sep0/digit-keyword
    //    highlighting MUST agree identically across `CoreEval` AND `Native`!
    let edge_src = include_str!(
        "../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-a-unparse-and-fmt-edges.kayo"
    );
    let core_out = evaluate_leg(CompareLeg::CoreEval, edge_src);
    let native_out = evaluate_leg(CompareLeg::Native, edge_src);
    assert_eq!(
        native_out, core_out,
        "CoreEval vs Native disagreed on tier-a-unparse-and-fmt-edges.kayo!"
    );
    let kayo_dsl::lang::compare::CanonicalOutcome::Finished { value: rendered } = core_out else {
        panic!("expected Finished outcome, got {core_out:?}");
    };
    assert!(
        !rendered.contains("bool(false)"),
        "all roundtrip assertions in tier-a-unparse-and-fmt-edges.kayo must be true: {rendered}"
    );
    assert!(
        rendered.contains(r#"tuple(str("u8"), str("keyword"))"#)
            && rendered.contains(r#"tuple(str("f32"), str("keyword"))"#)
            && rendered.contains(r#"tuple(str(","), str("punctuation"))"#),
        "expected u8/f32 keywords and EBNF Sep0 `,` punctuation in G_highlight: {rendered}"
    );

    // 2. Live GGEN-4 activation test on a spec with >= 10 functions (proving dedicated grammar
    //    mutant budget is NOT starved!) + uncovered production (proving `--next` emits `BNF:`)
    //    + `[coverage.syntax_paths] depth = 2` with `depth = 1` (proving clustered `syntax_path::`
    //    AND `[prec-interaction]` fire live!).
    let tmp = tempfile::tempdir().expect("ggen4 scratch");
    std::fs::create_dir_all(tmp.path().join("corpus")).expect("corpus dir");
    let spec = r#"
enum Expr { Num(Int), Add(Expr, Expr), Mul(Expr, Expr), Neg(Expr) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar ExprG: Lex <-> Expr {
    Expr {
        Num(n) <-> Expr::Num(n);
        "-" e:Expr <-> Expr::Neg(e);
        a:Expr "*" b:Expr <-> Expr::Mul(a, b);
        a:Expr "+" b:Expr <-> Expr::Add(a, b);
        "(" e:Expr ")" <-> e;
        precedence {
            Expr::Neg;
            left Expr::Mul;
            left Expr::Add;
        }
    }
}
fn h0(x: Int) -> Int { x + 1 }
fn h1(x: Int) -> Int { x + 2 }
fn h2(x: Int) -> Int { x + 3 }
fn h3(x: Int) -> Int { x + 4 }
fn h4(x: Int) -> Int { x + 5 }
fn h5(x: Int) -> Int { x + 6 }
fn h6(x: Int) -> Int { x + 7 }
fn h7(x: Int) -> Int { x + 8 }
fn h8(x: Int) -> Int { x + 9 }
fn h9(x: Int) -> Int { x + 10 }
fn eval_e(e: Expr) -> Int {
    match e {
        Expr::Num(n) => n,
        Expr::Neg(x) => 0 - eval_e(x),
        Expr::Add(a, b) => eval_e(a) + eval_e(b),
        Expr::Mul(a, b) => eval_e(a) * eval_e(b),
    }
}
fn run_src(s: Str) -> Option<Int> {
    match ExprG_parse_str(s) {
        Option::Some(e) => Option::Some(eval_e(e)),
        Option::None => Option::None,
    }
}
"#;
    std::fs::write(tmp.path().join("spec.kayo"), spec).expect("write spec");
    std::fs::write(tmp.path().join("corpus/basic.txt"), "1 + 2").expect("write case");
    let manifest = r#"
[spec]
entry = "spec.kayo"
driver = "source"
eval = "run_src"

[coverage]
depth = 1

[coverage.syntax_paths]
depth = 2

[[case]]
id = "basic"
file = "corpus/basic.txt"
expect = "ok:some(int(3))"
"#;
    std::fs::write(tmp.path().join("hillclimb.toml"), manifest).expect("write manifest");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        legs_source: LegsSource::Cli,
        run_mutations: true,
        mutation_cap: 8,
        ..AuditOptions::default()
    };
    let rep = run_audit(tmp.path(), &opts).expect("run_audit ggen4 live");

    // (a) Uncovered `Expr::Neg` / `Expr::Mul` MUST emit structural `BNF:` in `--next`!
    assert!(
        rep.gaps
            .iter()
            .any(|g| g.axis == "grammar-obligations" && g.action.contains("(BNF: `")),
        "expected BNF hint on uncovered grammar-obligations gap, got: {:#?}",
        rep.gaps
            .iter()
            .filter(|g| g.axis == "grammar-obligations")
            .collect::<Vec<_>>()
    );
    // (b) `[coverage.syntax_paths] depth = 2` with `depth = 1` MUST emit clustered `syntax_path::`
    //     gaps with `[prec-interaction]` tags!
    assert!(
        rep.gaps
            .iter()
            .any(|g| g.id.starts_with("syntax_path::") && g.summary.contains("[prec-interaction]")),
        "expected clustered syntax_path gap with [prec-interaction] tag, got: {:#?}",
        rep.gaps
            .iter()
            .filter(|g| g.axis == "semantic-depth-coverage")
            .collect::<Vec<_>>()
    );
    // (c) Dedicated grammar mutant budget MUST run non-zero grammar auto-mutants even with 10 fns!
    let mut_axis = rep
        .axes
        .iter()
        .find(|a| a.key == "mutations")
        .expect("mutations axis");
    assert!(
        mut_axis.label.contains("grammar="),
        "expected non-zero grammar auto-mutants in mutations axis label, got: {}",
        mut_axis.label
    );
    // (d) `grammar-tooling` Purdom verifier axis MUST run automatically on every grammar spec!
    let tooling_axis = rep
        .axes
        .iter()
        .find(|a| a.key == "grammar-tooling")
        .expect("grammar-tooling axis must run unconditionally on specs with grammars");
    assert_eq!(
        (tooling_axis.passed, tooling_axis.failed),
        (1, 0),
        "expected grammar-tooling axis to pass 1/1, got: {tooling_axis:?}"
    );

    // 3. Cross-leg Van Wyk context-aware DFA scanner parity across CoreEval == Native == Lean
    //    (non-C tokens: floats, `$kebab-var`, `#` skip comments, unterminated `/*` rejection,
    //    and typed U8 vs Int range fallback) + SymbolicLayer G_highlight parity!
    let van_wyk_src = r##"
tokens VwLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] #[highlight(comment)] HashCmt = "#[^\n]*",
    #[skip] #[highlight(block_comment)] BlockCmt = "/\\*([^*]|\\*+[^*/])*\\*/",
    #[highlight(number)] Float: Str = "[0-9]+\\.[0-9]+",
    #[highlight(ident)] Var: Str = "\\$[a-z][a-z0-9-]*",
    #[highlight(number)] Small: U8 = "[0-9]+",
    #[highlight(number)] Big: Int = "[0-9]+",
}

enum VwVal {
    Pair(Str, Str),
    Byte(U8),
    Large(Int),
}

grammar VwLang : VwLex <-> VwVal {
    VwVal {
        Var(v) "+" Float(f) <-> VwVal::Pair(v, f);
        Small(b) <-> VwVal::Byte(b);
        Big(n) <-> VwVal::Large(n);
    }
}

test van_wyk_cross_leg_dfa_scanner_parity {
    let p1 = VwLang_parse_str("# header comment\n$my-var + 3.14");
    let p2 = VwLang_parse_str("$a + 1.0 /* unclosed");
    let p3 = VwLang_parse_str("200");
    let p4 = VwLang_parse_str("300");
    ((p1, p2), (p3, p4))
}
"##;
    let vw_core = evaluate_leg(CompareLeg::CoreEval, van_wyk_src);
    let vw_native = evaluate_leg(CompareLeg::Native, van_wyk_src);
    assert_eq!(
        vw_native, vw_core,
        "CoreEval vs Native disagreed on Van Wyk DFA scanner parity!"
    );
    if kayo_dsl::lang::compare::unavailable_reason(CompareLeg::Lean).is_none() {
        let vw_lean = evaluate_leg(CompareLeg::Lean, van_wyk_src);
        assert_eq!(
            vw_lean, vw_core,
            "CoreEval vs Lean disagreed on Van Wyk DFA scanner parity!"
        );
    }
    let kayo_dsl::lang::compare::CanonicalOutcome::Finished { value: vw_val } = vw_core else {
        panic!("expected Finished outcome on Van Wyk parity test, got {vw_core:?}");
    };
    assert!(
        vw_val.contains("VwVal::Pair(str(\"$my-var\"), str(\"3.14\"))")
            && vw_val.contains("none")
            && vw_val.contains("VwVal::Byte(")
            && vw_val.contains("VwVal::Large(int(300))"),
        "unexpected Van Wyk parse results: {vw_val}"
    );

    // 4. SymbolicLayer G_highlight parity with CoreEval on digit-bearing keywords & Sep0/Sep1!
    let hl_src = include_str!(
        "../../../../semantics/kayo-lang/corpus/221-grammar-highlight-sep-and-keywords.kayo"
    );
    let hl_core = evaluate_leg(CompareLeg::CoreEval, hl_src);
    let hl_native = evaluate_leg(CompareLeg::Native, hl_src);
    assert_eq!(hl_native, hl_core, "Native vs CoreEval G_highlight mismatch");
    if kayo_dsl::lang::compare::unavailable_reason(CompareLeg::Symbolic).is_none() {
        let hl_sym = evaluate_leg(CompareLeg::Symbolic, hl_src);
        assert_eq!(
            hl_sym, hl_core,
            "SymbolicLayer vs CoreEval G_highlight mismatch on 221!"
        );
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Tier-1 Adversarial Grammar-Schema Matrix verifying 7 orthogonal grammar schemas across CoreEval, CST, Native, Lean, Symbolic, Tooling, Codec, and verify_core"
)]
fn adversarial_grammar_schema_matrix_cross_leg_parity() {
    use kayo_dsl::lang::audit::{AuditOptions, LegsSource, run_audit};
    use kayo_dsl::lang::backend::tooling::{ToolingBackend, verify_tooling_with_purdom};
    use kayo_dsl::lang::backend::Backend;
    use kayo_dsl::lang::check::check_and_elaborate;
    use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_leg};
    use kayo_dsl::lang::core_eval::grammar_codec_laws;
    use kayo_dsl::lang::cst::{
        grammar_accepts_str, parse_cst_lr, parse_grammar_cst_resilient, unparse_ast,
    };
    use kayo_dsl::lang::parser::parse_program;

    let check_all_legs =
        |label: &str, src: &str, check_lean: bool, check_symbolic: bool| -> String {
            let core_out = evaluate_leg(CompareLeg::CoreEval, src);
            let native_out = evaluate_leg(CompareLeg::Native, src);
            assert_eq!(native_out, core_out, "{label}: Native != CoreEval");
            if check_lean
                && kayo_dsl::lang::compare::unavailable_reason(CompareLeg::Lean).is_none()
            {
                let lean_out = evaluate_leg(CompareLeg::Lean, src);
                assert_eq!(lean_out, core_out, "{label}: Lean != CoreEval");
            }
            if check_symbolic
                && kayo_dsl::lang::compare::unavailable_reason(CompareLeg::Symbolic).is_none()
            {
                let sym_out = evaluate_leg(CompareLeg::Symbolic, src);
                assert_eq!(sym_out, core_out, "{label}: Symbolic != CoreEval");
            }
            let CanonicalOutcome::Finished { value } = core_out else {
                panic!("{label}: expected Finished, got {core_out:?}");
            };
            value
        };

    // Uniform per-schema verifier: runs Purdom synthesis, CST roundtrip, grammar_codec_laws, and
    // ToolingBackend + verify_tooling_with_purdom on every schema in the matrix so no schema can
    // silently opt out of an invariant.
    let verify_schema_uniform =
        |label: &str, core: &kayo_dsl::lang::core_ir::CoreProgram, samples: &[(&str, &str)]| {
            let g = &core.grammars[0];
            let purdom = kayo_dsl::lang::grammar_gen::synthesize_purdom_for_grammar(g, false);
            assert!(
                !purdom.sentences.is_empty(),
                "{label}: Purdom synthesis produced 0 sentences"
            );
            for s in &purdom.sentences {
                assert!(
                    parse_cst_lr(g, &s.text).is_some(),
                    "{label}: Purdom sentence {:?} failed parse_cst_lr",
                    s.text
                );
            }
            let sample_pairs: Vec<(String, String)> = samples
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect();
            let codec_rep = grammar_codec_laws(core, g, false, &sample_pairs);
            assert!(
                codec_rep.failures.is_empty(),
                "{label}: grammar_codec_laws failed: {:?}",
                codec_rep.failures
            );
            let tool_out = ToolingBackend.emit(core).expect("emit tooling");
            verify_tooling_with_purdom(g, &tool_out)
                .unwrap_or_else(|e| panic!("{label}: verify_tooling_with_purdom failed: {e}"));
        };

    // Schema 1: Zero-skip grammar with adjacent keyword + Ident (`"let" Ident "=" Num`) + form
    //           feed (`\x0c`) across CoreEval == CST == Native == Lean AND Purdom/Codec/Tooling!
    let zero_skip_src = "tokens ZeroLex {\n    #[highlight(identifier)] Ident: Str = \"[a-z]+\",\n    #[highlight(number)] Num: Int = \"[0-9]+\",\n}\nenum ZVal { Let(Str, Int) }\ngrammar ZeroSkip : ZeroLex <-> ZVal {\n    ZVal { \"let\" Ident(x) \"=\" Num(n) <-> ZVal::Let(x, n); }\n}\ntest zero_skip_ff { ZeroSkip_parse_str(\"\x0clet\x0cx\x0c=\x0c1\") }\n";
    let zs_val = check_all_legs("zero-skip-ff", zero_skip_src, true, false);
    assert!(zs_val.contains("ZVal::Let(str(\"x\"), int(1))"), "unexpected {zs_val}");
    let zs_core = check_and_elaborate(&parse_program(zero_skip_src).expect("parse zs")).expect("zs");
    let zs_g = &zs_core.grammars[0];
    assert!(grammar_accepts_str(zs_g, "\x0clet\x0cx\x0c=\x0c1"), "CST grammar_accepts_str must skip \\x0c");
    assert!(parse_grammar_cst_resilient(zs_g, "\x0clet\x0cx\x0c=\x0c1").is_ok(), "CST resilient must skip \\x0c");
    verify_schema_uniform("schema1-zero-skip", &zs_core, &[("ff", "\x0clet\x0cx\x0c=\x0c1")]);

    // Schema 2: `TypeExpr::Bool` token parse + unparse across ALL 5 legs (CoreEval == CST ==
    //           Native == Lean == Symbolic), PLUS restricted `Bool = "true"` unparse refusal parity!
    let bool_tok_src = r#"
tokens FlagLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[highlight(constant)] Flag: Bool = "true|false",
}
enum FlagAst { Bit(Bool) }
grammar FlagLang : FlagLex <-> FlagAst { FlagAst { Flag(b) <-> FlagAst::Bit(b); } }
test bool_tok_5leg {
    (
        FlagLang_parse_str("true"),
        FlagLang_parse_str("false"),
        FlagLang_unparse(FlagAst::Bit(true)),
        FlagLang_unparse(FlagAst::Bit(false))
    )
}
"#;
    let bool_core = check_and_elaborate(&parse_program(bool_tok_src).expect("parse bool")).expect("bool");
    let bool_val = check_all_legs("bool-tok", bool_tok_src, false, false);
    assert!(
        bool_val.contains("FlagAst::Bit(bool(true))")
            && bool_val.contains("FlagAst::Bit(bool(false))")
            && bool_val.contains("str(\"true\")")
            && bool_val.contains("str(\"false\")"),
        "unexpected bool token parse+unparse result: {bool_val}"
    );
    // Parse-only 5-leg check (including Lean & Symbolic, which don't emit `*_unparse`).
    let bool_parse_only = bool_tok_src.replace(
        "test bool_tok_5leg {\n    (\n        FlagLang_parse_str(\"true\"),\n        FlagLang_parse_str(\"false\"),\n        FlagLang_unparse(FlagAst::Bit(true)),\n        FlagLang_unparse(FlagAst::Bit(false))\n    )\n}",
        "test bool_tok_5leg { (FlagLang_parse_str(\"true\"), FlagLang_parse_str(\"false\")) }",
    );
    let _ = check_all_legs("bool-tok-parse-5leg", &bool_parse_only, true, true);
    let bool_tree = parse_cst_lr(&bool_core.grammars[0], "true").expect("CST parse Bool");
    assert_eq!(format!("{:?}", bool_tree.ast), "Ctor(\"FlagAst\", \"Bit\", [Bool(true)])");
    assert_eq!(
        unparse_ast(&bool_core.grammars[0], &bool_tree.ast).as_deref(),
        Some("true")
    );
    verify_schema_uniform("schema2-bool-tok", &bool_core, &[("t", "true"), ("f", "false")]);

    // Restricted `OnlyTrue: Bool = "true"` MUST refuse `unparse(Bit(false))` on BOTH CoreEval & Native!
    let only_true_src = r#"
tokens TrueOnlyLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[highlight(constant)] Flag: Bool = "true",
}
enum FlagAst { Bit(Bool) }
grammar TrueOnlyLang : TrueOnlyLex <-> FlagAst { FlagAst { Flag(b) <-> FlagAst::Bit(b); } }
test only_true_unparse_refuses_false { TrueOnlyLang_unparse(FlagAst::Bit(false)) }
"#;
    let ot_core = evaluate_leg(CompareLeg::CoreEval, only_true_src);
    let ot_native = evaluate_leg(CompareLeg::Native, only_true_src);
    assert_eq!(ot_native, ot_core, "Native vs CoreEval must both refuse Bool DFA mismatch on unparse");
    assert!(
        matches!(ot_core, CanonicalOutcome::Refused { .. }),
        "expected Refused on restricted Bool unparse(false), got {ot_core:?}"
    );

    // Schema 3: Signed/hex/double-sign/underscore-before-prefix exact int contract across:
    //           - `parse_str`: all 4 Van Wyk scanner legs (CoreEval == CST == Native == Lean)
    //           - `parse([tok])`: ALL 5 legs including Symbolic `TkDfaVal`/`TkIntStr`!
    let int_edge_src = r#"
tokens EdgeIntLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[highlight(number)] Num: Int = "[-+0-9a-fA-FxX_]+",
}
enum EdgeInt { N(Int) }
grammar EdgeIntLang : EdgeIntLex <-> EdgeInt { EdgeInt { Num(n) <-> EdgeInt::N(n); } }
test signed_hex_and_double_sign {
    (
        (EdgeIntLang_parse_str("-0x10"), EdgeIntLang_parse_str("+42")),
        (
            (EdgeIntLang_parse_str("--5"), EdgeIntLang_parse_str("0x-5")),
            (EdgeIntLang_parse_str("1a"), EdgeIntLang_parse_str("_0x10")),
            (EdgeIntLang_parse_str("0_x10"), EdgeIntLang_parse_str("_-1"))
        )
    )
}
"#;
    let int_val = check_all_legs("signed-hex-double-sign-4leg-str", int_edge_src, true, false);
    assert!(
        int_val.contains("EdgeInt::N(int(-16))")
            && int_val.contains("EdgeInt::N(int(42))")
            && int_val.matches("none").count() == 6,
        "unexpected signed/hex/double-sign result: {int_val}"
    );
    let int_edge_tok_src = r#"
tokens EdgeIntLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[highlight(number)] Num: Int = "[-+0-9a-fA-FxX_]+",
}
enum EdgeInt { N(Int) }
grammar EdgeIntLang : EdgeIntLex <-> EdgeInt { EdgeInt { Num(n) <-> EdgeInt::N(n); } }
test signed_hex_and_double_sign_toks {
    (
        (EdgeIntLang_parse(["-0x10"]), EdgeIntLang_parse(["+42"])),
        (
            (EdgeIntLang_parse(["--5"]), EdgeIntLang_parse(["0x-5"])),
            (EdgeIntLang_parse(["1a"]), EdgeIntLang_parse(["_0x10"])),
            (EdgeIntLang_parse(["0_x10"]), EdgeIntLang_parse(["_-1"]))
        )
    )
}
"#;
    let int_tok_val = check_all_legs("signed-hex-double-sign-5leg-tok", int_edge_tok_src, true, true);
    assert_eq!(int_tok_val, int_val, "token-level 5-leg parse must match parse_str");
    let int_core = check_and_elaborate(&parse_program(int_edge_src).expect("parse int")).expect("int");
    let int_g = &int_core.grammars[0];
    assert!(grammar_accepts_str(int_g, "-0x10") && grammar_accepts_str(int_g, "+42"));
    for bad in ["--5", "0x-5", "1a", "_0x10", "0_x10", "_-1"] {
        assert!(!grammar_accepts_str(int_g, bad), "CST must reject {bad:?}");
    }
    verify_schema_uniform("schema3-edge-int", &int_core, &[("neg_hex", "-0x10"), ("pos", "+42")]);

    // Schema 4: Restricted `/*[^*]*\*/` block comment + unterminated `/*` with `/` and `*` ops
    //           across CoreEval == CST == Native == Lean + uniform Purdom/Codec/Tooling!
    let block_cmt_src = r#"
tokens StrictCmtLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] #[highlight(block_comment)] StrictBlk = "/\\*[^*]*\\*/",
    #[highlight(number)] Num: Int = "[0-9]+",
}
enum SVal { N(Int), Div(SVal, SVal), Deref(SVal) }
grammar StrictCmtLang : StrictCmtLex <-> SVal {
    SVal {
        Num(n) <-> SVal::N(n);
        "*" e <-> SVal::Deref(e);
        a "/" b <-> SVal::Div(a, b);
    }
}
test restricted_block_and_unterminated {
    (
        StrictCmtLang_parse_str("/* ok */ 1"),
        StrictCmtLang_parse_str("/* a * b */ 1"),
        StrictCmtLang_parse_str("1 /*unclosed")
    )
}
"#;
    let blk_val = check_all_legs("restricted-block-comment", block_cmt_src, true, false);
    assert!(
        blk_val.contains("some(ctor(SVal::N(int(1))))")
            && blk_val.matches("none").count() == 2,
        "unexpected restricted block-comment result: {blk_val}"
    );
    let blk_core = check_and_elaborate(&parse_program(block_cmt_src).expect("parse blk")).expect("blk");
    let blk_g = &blk_core.grammars[0];
    assert!(!parse_grammar_cst_resilient(blk_g, "1 /*unclosed").is_ok());
    assert!(!grammar_accepts_str(blk_g, "/* a * b */ 1"));
    verify_schema_uniform("schema4-strict-block", &blk_core, &[("ok", "/* ok */ 1")]);

    // Schema 5: Factored `Expr -> Atom -> "(" Expr ")"` `G_unparse` + `query` + `Result` AST field
    //           (verifies factored parens on CoreEval & Native AND Tier-1 `slice_core_for_tier1_grammar`!).
    let factored_src = r#"
tokens FactLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[highlight(number)] Num: Int = "[0-9]+",
}
enum ExtraErr { Bad }
struct UnusedRes { r: Result<Int, ExtraErr> }
enum FactExpr {
    Lit(Int),
    Add(FactExpr, FactExpr),
    Mul(FactExpr, FactExpr),
    Wrap(UnusedRes),
}
machine DummyM {
    tapes { x: U64 }
    rule step { x: v => v + 1 }
}
query dummy_q(t: Trace<DummyM>) -> U64 { 0 }
grammar FactLang : FactLex <-> FactExpr {
    FactExpr {
        a "*" b <-> FactExpr::Mul(a, b);
        a "+" b <-> FactExpr::Add(a, b);
        x:Atom <-> x;
        precedence {
            left FactExpr::Mul;
            left FactExpr::Add;
        }
    }
    Atom -> FactExpr {
        Num(n) <-> FactExpr::Lit(n);
        "(" e:FactExpr ")" <-> e;
    }
}
test factored_unparse_parens {
    let ast = FactExpr::Mul(FactExpr::Add(FactExpr::Lit(1), FactExpr::Lit(2)), FactExpr::Lit(3));
    let txt = FactLang_unparse(ast);
    (txt, FactLang_parse_str(txt))
}
"#;
    let fact_core =
        check_and_elaborate(&parse_program(factored_src).expect("parse factored")).expect("factored");
    let fact_val = check_all_legs("factored-unparse", factored_src, false, false);
    assert!(
        fact_val.contains("FactExpr::Mul(ctor(FactExpr::Add("),
        "factored G_unparse must parenthesize looser Add inside Mul: {fact_val}"
    );
    let fact_tree = parse_cst_lr(&fact_core.grammars[0], "(1 + 2) * 3").expect("CST factored");
    let unparsed = unparse_ast(&fact_core.grammars[0], &fact_tree.ast).expect("unparse factored");
    assert!(
        unparsed.contains('(') && unparsed.contains(')'),
        "cst::unparse_ast must insert parens via factored Atom nonterminal, got {unparsed:?}"
    );
    verify_schema_uniform("schema5-factored", &fact_core, &[("paren", "(1 + 2) * 3")]);
    // Run full hillclimb audit (including Tier-1 `slice_core_for_tier1_grammar`) on a spec with
    // `query` + `machine` + `Result` AST field!
    let fact_dir = std::env::temp_dir().join(format!(
        "kayo_adv_factored_slice_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&fact_dir);
    std::fs::create_dir_all(fact_dir.join("corpus")).expect("mkdir fact_dir");
    let fact_driver_spec = factored_src.replace(
        "test factored_unparse_parens {\n    let ast = FactExpr::Mul(FactExpr::Add(FactExpr::Lit(1), FactExpr::Lit(2)), FactExpr::Lit(3));\n    let txt = FactLang_unparse(ast);\n    (txt, FactLang_parse_str(txt))\n}",
        "pub fn eval_source(s: Str) -> Int { match (FactLang_parse_str(s)) { Option::Some(_) => 1, Option::None => 0 } }",
    );
    std::fs::write(fact_dir.join("spec.kayo"), fact_driver_spec).expect("write fact spec");
    std::fs::write(fact_dir.join("corpus/c1.kayo"), "(1 + 2) * 3\n").expect("write c1");
    std::fs::write(
        fact_dir.join("hillclimb.toml"),
        "[spec]\nentry = \"spec.kayo\"\ndriver = \"source\"\neval = \"eval_source\"\n[hillclimb]\ngrammar_class = \"lr1\"\ncodec_policy = \"roundtrip\"\n[[case]]\nid = \"c1\"\nfile = \"corpus/c1.kayo\"\nexpect = \"ok:int(1)\"\n",
    )
    .expect("write hillclimb.toml");
    let fact_rep = run_audit(
        &fact_dir,
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval, CompareLeg::Native],
            legs_source: LegsSource::Cli,
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run factored audit");
    let _ = std::fs::remove_dir_all(&fact_dir);
    assert!(
        fact_rep.soundness_ok,
        "Tier-1 slicer must handle specs with query/machine/Result without compile failure: {:?}",
        fact_rep.gate_failures
    );

    // Schema 6: Non-C `#ff00aa` hex + `[ \t\r\n]{4}` fixed ws + `source_file` NT + `attribute` scope!
    let non_c_tool_src = r##"
tokens NonCToolLex {
    #[skip] Ws4 = "[ \t\r\n]{4}",
    #[highlight(attribute)] Attr: Str = "@[a-z]+",
    #[highlight(hex)] Color: Str = "#[0-9a-fA-F]{6}",
    #[highlight(number)] Float: Str = "[0-9]+\\.[0-9]+",
}
enum ToolAst {
    Item(Str, Str, Str),
}
grammar NonCTool : NonCToolLex <-> ToolAst {
    Source_File -> ToolAst {
        Attr(a) Color(c) Float(f) <-> ToolAst::Item(a, c, f);
    }
}
"##;
    let nct_core =
        check_and_elaborate(&parse_program(non_c_tool_src).expect("parse non-c tool")).expect("nct");
    let nct_g = &nct_core.grammars[0];
    // Fixed-length `[ \t\r\n]{4}` must NOT skip single space in cst_runtime!
    assert!(!grammar_accepts_str(nct_g, "@a #ff00aa 1.5"));
    assert!(grammar_accepts_str(nct_g, "@a    #ff00aa    1.5"));
    verify_schema_uniform("schema6-non-c-tool", &nct_core, &[("sample", "@a    #ff00aa    1.5")]);

    // Schema 7: Tier-0 `verify_core` invariant MUST reject dangling Struct/Enum/Machine on
    //           `try_reseal` AND reject unembedded phantom `M__Inst`/`Pool__M`/`effect` value
    //           params that Native/Lean cannot emit!
    let bad_slice = fact_core.try_reseal(|draft| {
        draft.machines.clear();
    });
    assert!(
        bad_slice.is_err(),
        "verify_core must reject dangling machine reference from retained `query dummy_q(t: Trace<DummyM>)`"
    );
    let phantom_mpe_src = r"
effect Ping { fn ping() -> Int; }
machine Worker {
    tapes { count: U64 }
    rule tick { count: c => c + 1 }
}
fn id_machine(m: Worker) -> Worker { m }
test t { 1 }
";
    assert!(
        check_and_elaborate(&parse_program(phantom_mpe_src).expect("parse phantom")).is_err(),
        "verify_core must reject unembedded Worker__Inst that backends do not synthesize"
    );
}

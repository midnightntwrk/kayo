//! Tests for the zero-lies Lighthouse `kayo dsl audit` engine and `REVIEW.toml` sign-off ledger.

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
    AuditOptions, AxisScore, AxisStatus, compute_floor_pct_tenths, format_floor_pct,
    render_next_text, run_audit,
};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::CompareLeg;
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
grammar sexpr -> SExpr {
    token Num : Int = "[0-9]+";
    Num(n) => SExpr::Num(n);
    "-" e => SExpr::Neg(e);
    "(" a "," b ")" => SExpr::Pair(a, b);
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
grammar bad_expr -> Expr {
    token Num : Int = "[0-9]+";
    Num(n) => Expr::Num(n);
    a "+" b => Expr::Add(a, b);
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

grammar MiniLang -> MProg {
    ..MiniLex;

    MProg -> MProg {
        stmts: MStmt* tail: MExpr? => MProg::Prog(stmts, tail);
    }

    MStmt -> MStmt {
        "let" Ident(name) "=" val: MExpr ";" => MStmt::Let(name, val);
        "fn" Ident(name) "(" ps: Ident,* ")" "{" body: MExpr "}" => MStmt::Fn(name, ps, body);
    }

    MExpr -> MExpr {
        "(" e ")" => e;
        Num(n) => MExpr::Lit(n);
        Ident(x) => MExpr::Var(x);
        "-" e => MExpr::Neg(e);
        a "*" b => MExpr::Mul(a, b);
        a "+" b => MExpr::Add(a, b);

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
        run_mutations: true,
        mutation_cap: 4,
        run_prove: true,
        next_limit: 10,
        gate: false,
    };
    let report = run_audit(&flow, &opts).expect("run fast audit");
    assert_eq!(report.mode, "spec-flow");
    assert!(
        report.soundness_ok,
        "self-hosted kayo-lang spec must pass all soundness proofs: {:?}",
        report.soundness_failures
    );

    // Checks axis is 100% Holds (101/101 self-hosted spec vs rust kayo-dsl oracle)
    let checks = report
        .axes
        .iter()
        .find(|a| a.key == "checks")
        .expect("checks axis");
    assert_eq!(checks.passed, 101);
    assert_eq!(checks.failed, 0);
    assert_eq!(checks.status, AxisStatus::Pass);

    // Structured per-subject check row + active FLOW.toml projection
    assert_eq!(report.projection_label, "result (end)");
    assert_eq!(report.subjects.len(), 1);
    assert_eq!(report.subjects[0].name, "spec:kayo vs oracle:kayo-dsl");
    assert_eq!(report.subjects[0].kind, "specification");
    assert_eq!(report.subjects[0].runtime_holds, 101);
    assert_eq!(report.subjects[0].does_not_hold, 0);

    // Dynamic rule/step obligations measured live on `semantics/kayo-lang/spec/`
    let rule_ob = report
        .axes
        .iter()
        .find(|a| a.key == "rule-obligations")
        .expect("dynamic rule obligations axis");
    assert!(rule_ob.total >= 250, "expected >= 250 tracked spec functions");
    assert!(rule_ob.passed >= 240, "expected >= 240 dynamically reached spec functions");

    // Declared [[obligation]] entries read directly from `semantics/kayo-lang/FLOW.toml` (all 47 reached!)
    let decl_ob = report
        .axes
        .iter()
        .find(|a| a.key == "declared-obligations")
        .expect("declared obligations axis");
    assert_eq!(decl_ob.passed, decl_ob.total, "all FLOW.toml obligations must be reached");
    assert_eq!(decl_ob.status, AxisStatus::Pass);
    assert!(decl_ob.total >= 51);

    // Live curated Spec Misunderstandings (`MUTATIONS.toml`) executed against the self-hosted spec (47/47 killed!)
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
    assert_eq!(prop_ax.passed, 2);
    assert_eq!(prop_ax.total, 2);
    assert_eq!(prop_ax.status, AxisStatus::Pass);

    // Formal Proofs target `kayo-lang` itself: Z3 laws (2/2) + `KayoLang` LR(1) grammar unambiguity (1/1)!
    let z3_ax = report
        .axes
        .iter()
        .find(|a| a.key == "z3-laws")
        .expect("z3-laws axis");
    assert_eq!(z3_ax.passed, 2);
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

    assert_eq!(report.cases.len(), 101);
    assert!(
        report.coverage.static_refusal_codes.len() >= 38,
        "expected >= 38 static refusal codes"
    );

    // Single-spec audit checks: Z3 law refutation (16), Lean 4 roundtrips (08), & clean compose + Lean/Z3 bounds (69)
    let bad_law_spec = repo_root().join("semantics/kayo-lang/corpus/16-extern-hook-and-law.kayo");
    let bad_law_rep = run_audit(&bad_law_spec, &opts).expect("audit 16-extern-hook-and-law");
    assert!(
        bad_law_rep
            .proofs
            .laws
            .iter()
            .any(|e| e.status == "refuted"),
        "expected Z3 to flag the genuine counterexample in 16-extern-hook-and-law"
    );
    assert!(
        !bad_law_rep.soundness_ok,
        "soundness_ok must be false when any positive law is refuted by Z3"
    );

    let codec_spec = repo_root().join("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo");
    let codec_rep = run_audit(&codec_spec, &opts).expect("audit 08-bidirectional-mapping");
    assert!(codec_rep.axes.iter().any(|a| a.key == "lean-roundtrips"));
    let codec_html = render_audit_html(&codec_rep, false);
    assert!(codec_html.contains("Codec Roundtrips [Lean 4]"));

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
    assert!(next_txt.contains("Subject Checks (projection: result (end))"));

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

grammar Calc -> CProg {
    ..CalcLex;

    CProg -> CProg {
        e: CExpr => CProg::Run(e);
    }

    CExpr -> CExpr {
        "(" e ")" => e;
        Num(n) => CExpr::Lit(n);
        a "*" b => CExpr::Mul(a, b);
        a "/" b => CExpr::Div(a, b);
        a "+" b => CExpr::Add(a, b);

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

law add_comm_spec: forall x: Int, y: Int . x + y == y + x;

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

[oracle]
kind = "expected"

[audit]
title = "Calc Language Spec"
grammar_class = "lr1"

[[program]]
id = "01-prec"
file = "corpus/01-prec.calc"
expect = "ok:7"

[[program]]
id = "02-paren"
file = "corpus/02-paren.calc"
expect = "ok:7"

[[program]]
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
        run_mutations: true,
        mutation_cap: 8,
        run_prove: true,
        next_limit: 10,
        gate: false,
    };
    let report = run_audit(&tmp.join("FLOW.toml"), &opts).expect("run spec-flow audit");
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

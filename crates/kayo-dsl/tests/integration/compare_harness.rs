//! End-to-end verification of the differential compare & anti-shortcut hill-climb harness.

use kayo_dsl::lang::compare::{
    AdapterFrameRequest, CompareLeg, CompareReport, KAYO_ADAPTER_PROTOCOL, LegVerdict,
    compare_cases, handle_adapter_request, lean_toolchain_available, load_kayo_cases,
};
use kayo_dsl::lang::hillclimb::{
    run_core_ir_mutations, run_differential_mutants, run_metamorphic_properties,
};
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn differential_scoreboard_properties_and_mutations_on_flow_corpus() {
    std::thread::Builder::new()
        .name("compare-harness-flow".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(differential_scoreboard_properties_and_mutations_on_flow_corpus_inner)
        .expect("spawn 64 MiB stack thread")
        .join()
        .expect("compare harness thread");
}

fn assert_executing_legs(report: &CompareReport, runtime: usize, refused: usize) {
    // Every other runtime case must execute on every leg: only these reference a Tier B/C grammar.
    let tier_bc = [
        "guard-eval-and-backtracking",
        "guard-params-left-rec-and-depth",
        "guard-ebnf-order-and-skip-parity",
        "guard-tokens-word-boundary-and-scale",
    ];
    for name in ["native", "symbolic"] {
        let not_applicable: Vec<_> = report
            .cases
            .iter()
            .filter(|c| matches!(c.legs.get(name), Some(LegVerdict::NotApplicable)))
            .map(|c| c.id.as_str())
            .collect();
        assert_eq!(not_applicable, tier_bc, "{name}");
    }

    for (name, not_applicable) in
        [("core-eval", 0), ("native", tier_bc.len()), ("symbolic", tier_bc.len())]
    {
        let counts = &report.summaries[name];
        assert_eq!(counts.not_applicable, not_applicable, "{name}");
        assert_eq!(counts.runtime_agree, runtime - not_applicable, "{name}");
        assert_eq!(counts.runtime_total, runtime - not_applicable, "{name}");
        assert_eq!(counts.static_refusal_agree, refused);
        assert_eq!(
            (counts.incomplete, counts.disagree, counts.error),
            (0, 0, 0)
        );
    }
}

fn differential_scoreboard_properties_and_mutations_on_flow_corpus_inner() {
    let flow = repo_root().join("semantics/kayo-lang/hillclimb.toml");
    let cases = load_kayo_cases(&flow).expect("load hillclimb.toml cases");
    let manifest = kayo_dsl::lang::flow::KayoFlowManifest::load(&flow).expect("manifest");
    assert_eq!(
        cases.len(),
        manifest.cases.iter().filter(|p| !p.modules()).count()
    );
    let runtime = cases
        .iter()
        .filter(|(_, _, src)| kayo_dsl::lang::elaborate_spec(src).is_ok())
        .count();
    let refused = cases.len() - runtime;

    let legs = [
        CompareLeg::CoreEval,
        CompareLeg::Symbolic,
        CompareLeg::Native,
        CompareLeg::Lean,
        CompareLeg::KoreLean,
        CompareLeg::Tooling,
    ];
    let report = compare_cases(&cases, &legs);
    let lean_runs = lean_toolchain_available();
    assert!(report.is_consistent(), "{}", report.render_text());

    assert_executing_legs(&report, runtime, refused);
    let lean = &report.summaries["lean"];
    if kayo_dsl::lang::compare::kore_lean_binary().is_none() {
        let kore = &report.summaries["kore-lean"];
        assert_eq!(kore.not_run, cases.len());
        assert_eq!(kore.disagree, 0);
    }
    if lean_runs {
        assert_eq!(lean.static_refusal_agree, refused);
    } else {
        assert_eq!(lean.not_run, cases.len());
        assert_eq!(lean.incomplete, 0);
    }
    assert!(!lean.blockers.contains_key("lean-stubbed-machine-step"));
    assert!(!lean.blockers.contains_key("lean-stubbed-laws"));
    assert!(!lean.blockers.contains_key("lean-no-eval-entry"));
    if lean_runs {
        assert_eq!(lean.runtime_agree, lean.runtime_total);
        assert_eq!(lean.runtime_total + lean.not_applicable, runtime);
        assert_eq!(lean.incomplete, 0);
        assert_eq!(lean.disagree, 0);
        assert_eq!(lean.error, 0);
    }

    let tooling = &report.summaries["tooling"];
    // Grammar + effect specs (`10`, `16`, `34`, `44`, `99`, `101`, `115`, `118`, ...)
    assert!(tooling.runtime_agree >= 6, "tooling agree={}", tooling.runtime_agree);
    assert_eq!(tooling.disagree, 0);

    // Anti-shortcut properties MUST all pass cleanly
    let props = run_metamorphic_properties(&cases);
    assert_eq!(props.len(), 3);
    for p in &props {
        assert!(
            p.failures.is_empty(),
            "metamorphic property `{}` failed: {:?}",
            p.name,
            p.failures
        );
        assert!(p.checked > 0, "property `{}` checked 0 cases", p.name);
    }

    // Surface AST + Core-IR mutation kill suite runs cleanly and kills genuine semantic mutants
    let muts = run_core_ir_mutations(&cases, 8);
    assert!(
        muts.total >= 100,
        "expected >= 100 surface+Core-IR mutants, got {}",
        muts.total
    );
    assert!(
        muts.killed >= 85,
        "expected >= 85 killed mutants, got {}",
        muts.killed
    );

    // Differential anti-hardcoding mutant probes produce strong coverage and zero disagreements
    let diff = run_differential_mutants(&cases, &report, &legs);
    let min_agreed = if lean_toolchain_available() { 80 } else { 50 };
    assert!(
        diff.agreed >= min_agreed,
        "expected >= {min_agreed} agreeing differential mutant probes, got {}/{}",
        diff.agreed,
        diff.checked
    );
    assert!(
        diff.disagreements.is_empty(),
        "anti-hardcoding differential disagreement: {:?}",
        diff.disagreements
    );
}

#[test]
fn record_variant_keys_render_in_declaration_order_on_every_leg() {
    let example = "semantics/kayo-lang-ir/examples/variant-record-order.kayo";
    let cases = load_kayo_cases(&repo_root().join(example)).expect("load example");
    let report = compare_cases(
        &cases,
        &[
            CompareLeg::CoreEval,
            CompareLeg::Symbolic,
            CompareLeg::Native,
            CompareLeg::Lean,
            CompareLeg::KoreLean,
        ],
    );
    assert!(report.is_consistent(), "{}", report.render_text());
    assert_eq!(report.summaries["symbolic"].runtime_agree, 1);
}

#[test]
fn self_hosted_and_stage1_grammars_agree_across_core_native_symbolic_tooling() {
    let legs = [
        CompareLeg::CoreEval,
        CompareLeg::Symbolic,
        CompareLeg::Native,
        CompareLeg::Lean,
        CompareLeg::Tooling,
    ];
    for rel in [
        "semantics/k-in-kayo/k-in-kayo.kayo",
        "semantics/kayo-lang/corpus/10-grammar-parse-and-highlight.kayo",
    ] {
        let cases = load_kayo_cases(&repo_root().join(rel)).expect("load grammar spec");
        let report = compare_cases(&cases, &legs);
        assert!(
            report.is_consistent(),
            "parity failed for {rel}:\n{}",
            report.render_text()
        );
        for leg_name in ["core-eval", "native", "symbolic", "tooling"] {
            let s = &report.summaries[leg_name];
            assert_eq!(s.runtime_agree, 1, "{rel}: {leg_name} runtime_agree");
            assert_eq!(s.incomplete, 0, "{rel}: {leg_name} incomplete");
            assert_eq!(s.disagree, 0, "{rel}: {leg_name} disagree");
            assert_eq!(s.error, 0, "{rel}: {leg_name} error");
        }
        if lean_toolchain_available() {
            let s = &report.summaries["lean"];
            assert_eq!(s.runtime_agree, 1, "{rel}: lean runtime_agree");
            assert_eq!(s.incomplete, 0, "{rel}: lean incomplete");
            assert_eq!(s.disagree, 0, "{rel}: lean disagree");
            assert_eq!(s.error, 0, "{rel}: lean error");
        }
    }
}

#[test]
fn kayo_adapter_protocol_handles_ok_incomplete_and_bad_protocol() {
    let req = AdapterFrameRequest {
        protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
        id: 1,
        case: "smoke".to_owned(),
        input: "fn inc(x: U8) -> U8 { x + 1 } test t { inc(41) }".to_owned(),
    };
    let ok_resp = handle_adapter_request(CompareLeg::CoreEval, &req);
    assert_eq!(ok_resp.status, "ok");
    assert_eq!(
        ok_resp.value,
        Some(serde_json::json!({ "Text": "finished:int(42)" }))
    );
    assert!(ok_resp.output_digest.is_some());

    // Compiled symbolic & native legs agree with core-eval bit-for-bit on output_digest!
    for leg in [CompareLeg::Symbolic, CompareLeg::Native] {
        let leg_resp = handle_adapter_request(leg, &req);
        assert_eq!(leg_resp.status, "ok", "leg={}", leg.as_str());
        assert_eq!(leg_resp.value, ok_resp.value, "leg={}", leg.as_str());
        assert_eq!(
            leg_resp.output_digest,
            ok_resp.output_digest,
            "leg={}",
            leg.as_str()
        );
    }

    // Lean leg agrees bit-for-bit when `lean` is installed, or reports `incomplete` cleanly in sandbox
    let lean_resp = handle_adapter_request(CompareLeg::Lean, &req);
    if lean_toolchain_available() {
        assert_eq!(lean_resp.status, "ok", "lean adapter failed: {lean_resp:?}");
        assert_eq!(lean_resp.value, ok_resp.value);
        assert_eq!(lean_resp.output_digest, ok_resp.output_digest);
    } else {
        assert_eq!(lean_resp.status, "incomplete");
        assert_ne!(lean_resp.message.as_deref(), Some("lean-no-eval-entry"));
    }

    // Wrong protocol version is rejected cleanly
    let mut bad = req;
    bad.protocol = "kayo-adapter/99".to_owned();
    let err_resp = handle_adapter_request(CompareLeg::CoreEval, &bad);
    assert_eq!(err_resp.status, "error");
}

#[test]
fn k_in_kayo_exact_output() {
    use kayo_dsl::lang::core_eval::{Val, EvalOutcome};
    fn tok_pair(a: &str, b: &str) -> Val {
        Val::Tuple(Box::new(Val::Str(a.into())), Box::new(Val::Str(b.into())))
    }
    let src = include_str!("../../../../semantics/k-in-kayo/k-in-kayo.kayo");
    let EvalOutcome::Finished(vk) = kayo_dsl::lang::eval_spec(src).expect("bootstrap") else {
        panic!("bootstrap refused")
    };
    assert_eq!(
        vk,
        Val::Tuple(
            Box::new(Val::List(vec![Val::Str(
                "axiom{} \\rewrites{SortInt{}}(Lbl'_Plus_'{}(X:SortInt{}, \\dv{SortInt{}}(\"0\")), X:SortInt{})".into()
            )].into())),
            Box::new(Val::Tuple(
                Box::new(Val::Ctor("KAst".into(), "Lit".into(), vec![Val::Z(7.into())])),
                Box::new(Val::List(vec![
                    tok_pair("rule", "keyword"),
                    tok_pair("X", "ident"),
                    tok_pair("+", "operator"),
                    tok_pair("0", "number"),
                    tok_pair("=>", "operator"),
                    tok_pair("X", "ident"),
                ].into())),
            )),
        )
    );
}

#[test]
fn manifest_loader_expands_v2_owners_and_never_returns_nothing() {
    let dir = tempfile::tempdir().expect("scratch");
    let write = |path: &str, text: &str| {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, text).expect("write");
    };
    for path in ["solo.kayo", "c/b.kayo", "c/a.kayo", "c/draft.kayo", "m/main.kayo"] {
        write(path, path);
    }
    let load = |manifest: &str| {
        write("hillclimb.toml", manifest);
        load_kayo_cases(&dir.path().join("hillclimb.toml"))
    };
    let cases = load(
        r#"
[[corpus]]
name = "c"
glob = "c/*.kayo"
exclude = ["c/draft.kayo"]

[[case]]
id = "solo"
file = 'solo.kayo' # any TOML string form

[[case]]
id = "graph"
files = ["m/main.kayo"]
"#,
    )
    .expect("cases");
    let loaded: Vec<_> = cases.iter().map(|(id, _, src)| (id.as_str(), src.as_str())).collect();
    assert_eq!(loaded, [("solo", "solo.kayo"), ("a", "c/a.kayo"), ("b", "c/b.kayo")]);

    for (manifest, needle) in [
        ("[[program]]\nid = \"solo\"\nfile = \"solo.kayo\"\n", "`program` was removed"),
        ("[spec]\nentry = \"spec.kayo\"\n", "no single-file `[[case]]`"),
        ("[[corpus]]\nname = \"c\"\nglob = \"c/*.txt\"\n", "discovers no file"),
    ] {
        let err = load(manifest).expect_err(needle).to_string();
        assert!(err.contains(needle), "{err}");
    }
}

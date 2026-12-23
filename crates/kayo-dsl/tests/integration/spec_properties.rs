//! End-to-end specification policies in source-driven hillclimb manifests.
use kayo_dsl::lang::{
    audit::{
        AuditOptions, AuditReport, LegsSource, html::render_audit_html, render_next_text, run_audit,
    },
    backend::lean::LeanBackend,
    compare::CompareLeg,
};
use kayo_process::ProcessSpec;
use std::{fs, path::Path};
use tempfile::tempdir;

fn run(dir: &Path, source: &str, settings: &str, input: &str) -> AuditReport {
    fs::write(
        dir.join("spec.kayo"),
        format!("{source}\nfn run_case(src: Str) -> Result<Str, Str> {{ Result::Ok(\"ok\") }}"),
    )
    .expect("spec");
    fs::write(dir.join("input.txt"), input).expect("input");
    fs::write(
        dir.join("hillclimb.toml"),
        format!(
            r#"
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
{settings}
[[case]]
id = "positive"
file = "input.txt"
expect = "ok:ok"
"#
        ),
    )
    .expect("manifest");
    run_audit(
        dir,
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            legs_source: LegsSource::Fast,
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("audit")
}

fn audit_spec(source: &str, settings: &str) -> AuditReport {
    run(
        tempdir().expect("project").path(),
        source,
        settings,
        "  12 ",
    )
}

fn pass(report: &AuditReport) {
    assert!(report.gate_ok, "{:?}", report.gate_failures);
    assert!(report.spec_properties.iter().all(|p| p.holds));
}

fn fail(report: &AuditReport, key: &str, needle: &str) {
    assert!(
        !report.gate_ok,
        "expected {key} failure, got {:?}",
        report.spec_properties
    );
    assert!(
        report.gate_failures.iter().any(|g| g.contains(needle)),
        "{:?}",
        report.gate_failures
    );
    assert!(
        report
            .gaps
            .iter()
            .any(|g| g.axis == key && g.summary.contains(needle)),
        "{:?}",
        report.gaps
    );
    assert!(render_next_text(report, 100).contains(needle));
    let json = serde_json::to_value(report).expect("report JSON");
    assert!(
        json["spec_properties"]
            .as_array()
            .expect("rows")
            .iter()
            .any(|p| p["policy"] == key && p["holds"] == false)
    );
}

const CLEAN: &str = r"
machine Boxed {
  tapes { x: U8, }
  states { Start, terminal Done }
  rule low: Start -> Done { x: n => 0, } where { requires n < 10; }
  rule high: Start -> Done { x: n => n, } where { requires n >= 10; }
}
law reflexive: forall n: U8. n == n;
";

#[test]
fn advisory_measurements_are_visible_and_never_count_as_gates() {
    let spec = "partial fn pick() -> Int { unconstrained<Int>() }";
    let report = audit_spec(spec, "allowed_effects=[]");
    pass(&report);
    assert!(report.soundness_ok);
    let axis = report
        .axes
        .iter()
        .find(|a| a.key == "spec-properties")
        .expect("axis");
    assert_eq!(
        (axis.total, axis.passed, axis.waived, axis.failed),
        (1, 1, 0, 0)
    );
    let json = serde_json::to_value(&report).expect("json");
    let rows = json["spec_properties"].as_array().expect("properties");
    assert_eq!(rows.len(), 10);
    let html = render_audit_html(&report, false);
    let table = html
        .split_once("Spec Property Assertions</h2>")
        .expect("panel")
        .1
        .split_once("</table>")
        .expect("table")
        .0;
    assert_eq!(table.matches("ADVISORY").count(), 9);
    assert!(table.find("GATED: PASS").expect("gate") < table.find("ADVISORY").expect("advisory"));
    for (key, evidence) in [
        ("allowed_effects", "0 external effect(s)"),
        ("totality", "1 partial fn(s): pick"),
        ("determinism", "1 unconstrained<T>(), 0 machines"),
        ("progress", "not applicable (0 machines)"),
        ("step_complexity", "not applicable (0 machines)"),
        ("codec_policy", "0 mappings, 0 grammar(s)"),
        ("lean_proofs", "no lean/ proof package found"),
        ("laws", "0 laws declared"),
        ("bounds", "0 checked fixed-width ops"),
        ("noninterference", "no secret_tapes configured"),
    ] {
        let row = rows.iter().find(|r| r["policy"] == key).expect("property");
        assert_eq!(row["gated"], key == "allowed_effects");
        assert_eq!(row["holds"], true);
        assert_eq!(row["failures"], serde_json::json!([]));
        assert!(
            row["evidence"][0]
                .as_str()
                .expect("measurement")
                .contains(evidence),
            "{row}"
        );
        assert!(table.contains(&format!("<code>{key} = ")));
        assert!(!report.gaps.iter().any(|g| g.axis == key));
    }
    let mut legacy = rows[0].clone();
    legacy.as_object_mut().expect("row").remove("gated");
    assert!(
        serde_json::from_value::<kayo_dsl::lang::audit::SpecProperty>(legacy)
            .expect("legacy")
            .gated
    );
    let default = audit_spec(spec, "");
    pass(&default);
    assert!(default.spec_properties.iter().all(|p| !p.gated));
    assert!(!default.axes.iter().any(|a| a.key == "spec-properties"));
}

#[test]
fn advisory_machine_findings_stay_in_evidence() {
    let source = PRIVATE.replace("emit c", "emit k");
    let report = audit_spec(&source, "secret_tapes={Isolated=['key']}");
    pass(&report);
    let evidence = |key| {
        report
            .spec_properties
            .iter()
            .find(|p| p.policy == key)
            .expect("row")
            .evidence
            .join(" ")
    };
    assert!(evidence("noninterference").contains("event leak"));
    assert!(evidence("progress").contains("states reachable"));
    assert!(evidence("step_complexity").contains("O(1)"));
    let source =
        "machine Work { tapes { xs: List<Int> } rule reverse() { xs: ys => List::reverse(ys) } }";
    let report = audit_spec(source, "");
    pass(&report);
    assert!(
        report
            .spec_properties
            .iter()
            .any(|p| p.policy == "step_complexity" && p.evidence[0].contains("List::reverse"))
    );
}

#[test]
fn strict_and_ordered_dispatch() {
    let strict = "determinism='strict'";
    pass(&audit_spec(CLEAN, strict));
    let overlap = CLEAN.replace("n >= 10", "n >= 9");
    fail(&audit_spec(&overlap, strict), "determinism", "overlapping");
    pass(&audit_spec(&overlap, "determinism='ordered'"));
    pass(&audit_spec(
        &overlap,
        "determinism='strict'\ndeterminism_overrides={Boxed='ordered'}",
    ));
    let choice = CLEAN.replace("n => 0", "n => unconstrained<U8>()");
    for req in [strict, "determinism='ordered'"] {
        fail(&audit_spec(&choice, req), "determinism", "unconstrained");
    }
    pass(&audit_spec(&choice, "determinism='any'"));
    fail(
        &audit_spec("law uncertain: unconstrained<Bool>();", strict),
        "determinism",
        "unconstrained choice in law uncertain",
    );
}

#[test]
fn progress_graph_feasibility_and_coverage() {
    let full = "progress='deadlock_free'";
    pass(&audit_spec(CLEAN, full));
    let dead = CLEAN
        .replace("n < 10", "n < 0")
        .replace("terminal Done }", "terminal Done, terminal Lost }");
    let result = audit_spec(&dead, "progress='no_dead_rules'");
    fail(&result, "progress", "dead rule low (UNSAT)");
    fail(&result, "progress", "unreachable state Lost");
    let hole = CLEAN.replace("n >= 10", "n > 10");
    fail(
        &audit_spec(&hole, full),
        "progress",
        "stuck state Start witness",
    );
    pass(&audit_spec(
        &hole,
        "progress='deadlock_free'\nprogress_overrides={Boxed='no_dead_rules'}",
    ));
}

#[test]
fn partiality_recursion_and_fold_are_independent() {
    let plain = "fn identity(x: Int) -> Int { x }";
    pass(&audit_spec(plain, "totality='total_fns'"));
    fail(
        &audit_spec(&format!("partial {plain}"), "totality='total_fns'"),
        "totality",
        "partial fn identity",
    );
    let unmeasured_rec = "fn length(xs: List<Int>) -> Int { match xs { [] => 0, [_, tail @ ..] => 1 + length(tail), } }";
    fail(
        &audit_spec(unmeasured_rec, "totality='total_fns'"),
        "totality",
        "unmeasured recursive fn length",
    );
    let measured_rec =
        "#[decreases(n)] fn count(n: Int) -> Int { if n > 0 { count(n - 1) } else { n } }";
    pass(&audit_spec(measured_rec, "totality='total_fns'"));
    let step = "step_complexity='o1'";
    pass(&audit_spec(CLEAN, step));
    let rec = r"
    #[decreases(n)]
    fn count(n: Int) -> Int { if n > 0 { count(n - 1) } else { n } }
    fn wrapper(x: Int) -> Int { count(x) }
    machine Work { tapes { x: Int } rule act { x: n => wrapper(n) } }
    ";
    fail(
        &audit_spec(rec, step),
        "step_complexity",
        "recursive fn count",
    );
    pass(&audit_spec(
        rec,
        "step_complexity='o1'\nstep_complexity_overrides={Work='any'}",
    ));
    let fold = "machine Work { tapes { xs: List<Int>, y: Int } rule act { xs: ns, y: _ => List::fold(ns, 0, |a, b| a + b) } }";
    fail(&audit_spec(fold, step), "step_complexity", "List::fold");
}

#[test]
fn effects_and_checked_arithmetic() {
    let host = "effect InputPort { fn read() -> Int; }";
    pass(&audit_spec(CLEAN, "allowed_effects=[]\nbounds='strict'"));
    pass(&audit_spec(host, "allowed_effects=['InputPort']"));
    fail(
        &audit_spec(host, "allowed_effects=[]"),
        "allowed_effects",
        "unexpected external effect InputPort",
    );
    let overflow = "fn add(x: U8) -> U8 { x + 1 }";
    for policy in [
        "bounds='strict'",
        "bounds='any'\nfail_on_bounds_warnings=true",
    ] {
        fail(
            &audit_spec(overflow, policy),
            "bounds",
            "arithmetic bounds warning",
        );
    }
}

#[test]
fn mappings_are_checked_in_both_directions() {
    let strict = "codec_policy='bijective'";
    let one = "enum Flag { Set } mapping flag : U8 <-> Flag { bits![1:8] <-> Flag::Set, }";
    pass(&audit_spec(one, strict));
    let alias = one.replace("Flag::Set,", "Flag::Set, bits![2:8] <-> Flag::Set,");
    fail(
        &audit_spec(&alias, strict),
        "codec_policy",
        "malleable witness",
    );
    pass(&audit_spec(
        &alias,
        "codec_policy='bijective'\ncodec_policy_overrides={flag='roundtrip'}",
    ));
    let loss =
        "enum Pair { Data(U8) } mapping pair : U8 <-> Pair { bits![1:1, x:7] <-> Pair::Data(x), }";
    fail(
        &audit_spec(loss, "codec_policy='roundtrip'"),
        "codec_policy",
        "roundtrip witness",
    );
}

#[test]
fn grammar_uses_real_positive_source_cases() {
    let spec = r#"
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num : Int = "[0-9]+", }
enum Term { Lit(Int) }
grammar Text : Lex <-> Term { Term { Num(n) <-> Term::Lit(n); } }
"#;
    let policy = "codec_policy='roundtrip'";
    let dir = tempdir().expect("grammar");
    let clean = run(dir.path(), spec, policy, "12");
    let manifest = dir.path().join("hillclimb.toml");
    let text = fs::read_to_string(&manifest).expect("manifest");
    let rerun = || {
        run_audit(
            dir.path(),
            &AuditOptions {
                run_mutations: false,
                run_prove: false,
                gate: true,
                ..AuditOptions::default()
            },
        )
        .expect("rerun")
    };
    fs::write(&manifest, format!("{text}\nwaive='reviewed'\n")).expect("stale waive");
    let stale = rerun();
    assert!(
        !stale.gate_ok
            && stale
                .gate_failures
                .iter()
                .any(|g| g.contains("`positive`: XPass")),
        "{:?}",
        stale.gate_failures
    );
    assert!(stale.spec_properties.iter().all(|p| p.holds));
    fs::write(&manifest, text.replace("ok:ok", "refused:bad")).expect("no positives");
    fail(&rerun(), "codec_policy", "no positive source cases");
    pass(&clean);
    assert!(clean.spec_properties[0].evidence[0].contains("1 positive"));
    fail(
        &run(tempdir().expect("project").path(), spec, policy, "?"),
        "codec_policy",
        "AST parse refused",
    );
}

const PRIVATE: &str = r"
machine Isolated emits U8 {
    tapes { key: U8, cycles: U8 }
    rule tick { key: k => k ^ 3, cycles: c => c } where { emit c; }
}";
const ISOLATE: &str = "noninterference='strict'\nsecret_tapes={Isolated=['key']}";

#[test]
fn relational_timing_tape_and_event_checks() {
    pass(&audit_spec(PRIVATE, ISOLATE));
    fail(
        &audit_spec(PRIVATE, &ISOLATE.replace("key", "typo")),
        "noninterference",
        "unknown secret tape",
    );
    fail(
        &audit_spec(PRIVATE, &ISOLATE.replace("Isolated", "Missing")),
        "noninterference",
        "unknown machine",
    );
    for (change, old, needle) in [
        ("c => k", "c => c", "public output"),
        ("emit k", "emit c", "event leak"),
        ("requires k == 0; emit c", "emit c", "timing leak"),
    ] {
        let bad = audit_spec(&PRIVATE.replace(old, change), ISOLATE);
        fail(&bad, "noninterference", needle);
        for state in ["cfg1.key", "cfg2.key"] {
            assert!(bad.gate_failures.join(" ").contains(state));
        }
        let html = render_audit_html(&bad, false);
        assert!(html.contains("Spec Property Assertions") && html.contains("cfg2.key"));
        let dir = tempdir().expect("js");
        let path = dir.path().join("report.js");
        let js = html
            .split_once("<script>")
            .expect("script")
            .1
            .split_once("</script>")
            .expect("end")
            .0;
        fs::write(&path, js).expect("write JS");
        assert!(
            kayo_process::run(&ProcessSpec::new("node").arg("--check").arg(path))
                .expect("node")
                .success()
        );
    }
}

const UNKNOWN: &str =
    "law identity_list: forall xs: List<Int>. List::len(List::concat(xs, [])) == List::len(xs);";

#[test]
fn law_waiver_is_explicit_and_scoped() {
    let dir = tempdir().expect("project");
    let check = || run(dir.path(), UNKNOWN, "laws='all_proved'", "");
    fail(&check(), "laws", "identity_list unknown");
    fs::write(
        dir.path().join("REVIEW.toml"),
        "[law_waivers]\n'spec::identity_list'='Reviewed pending proof'",
    )
    .expect("waive");
    let waived = check();
    pass(&waived);
    assert!(!waived.spec_properties[0].waivers.is_empty());
    let axis = waived
        .axes
        .iter()
        .find(|a| a.key == "spec-properties")
        .expect("axis");
    assert_eq!((axis.total, axis.waived, axis.passed), (1, 1, 0));
    assert!(render_audit_html(&waived, false).contains("GATED: WAIVED"));
    assert!(waived.proofs.lean_pending_laws.is_empty());
    fail(
        &run(
            dir.path(),
            "law identity_list: forall n: Int. n != n;",
            "laws='all_proved'",
            "",
        ),
        "laws",
        "refuted",
    );
}

#[test]
fn live_frozen_lean_package_discharges_unknown_only_while_verified() {
    let dir = tempdir().expect("project");
    let policy = "lean_proofs='verified'\nlaws='all_proved'";
    let source = format!("{CLEAN}\n{UNKNOWN}");
    let check = || run(dir.path(), &source, policy, "");
    fail(
        &audit_spec(CLEAN, "lean_proofs='verified'"),
        "lean_proofs",
        "missing Lean",
    );
    fail(&check(), "lean_proofs", "missing Lean");
    let lean = dir.path().join("lean");
    fs::create_dir(&lean).expect("package");
    let prelude = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lean/kayo-prelude")
        .canonicalize()
        .expect("prelude");
    let core = kayo_dsl::lang::compile_project_or_path(&dir.path().join("spec.kayo"))
        .expect("core")
        .core;
    LeanBackend::write_modular_project(&core, &lean, &prelude).expect("emit");
    let lakefile = lean.join("lakefile.lean");
    let lake = fs::read_to_string(&lakefile).expect("lake");
    fs::write(
        lakefile,
        format!("{lake}\n@[default_target] lean_lib Proofs\n"),
    )
    .expect("lakefile");
    let module = lean.join("Proofs.lean");
    let theorem = "import Spec\nopen KayoSpec\ntheorem law_identity_list : KayoSpec.law_identity_list := by\n  intro xs\n  simp [__kayo_law_identity_list, Bind.bind, Pure.pure, Outcome.bind]\n";
    let unrelated = "import Spec\nnamespace Unrelated\ntheorem law_identity_list : True := trivial\nend Unrelated\n";
    fs::write(&module, unrelated).expect("unrelated");
    let negative = check();
    fail(&negative, "laws", "identity_list unknown");
    fail(&negative, "lean_proofs", "lake comparator");
    fs::write(&module, theorem).expect("theorem");
    let ok = check();
    pass(&ok);
    let timings = ok.phase_timings_ms.as_ref().expect("timed live audit");
    assert!(timings.proof_worker_ms > 0 && timings.proof_worker_ms <= timings.total_ms);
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
    let json = serde_json::to_value(&ok).expect("serialize live audit");
    assert_eq!(
        json["phase_timings_ms"]["proof_worker_ms"],
        timings.proof_worker_ms
    );
    let html = render_audit_html(&ok, false);
    assert!(html.contains(&format!(
        "Concurrent Lean audit worker {} ms",
        timings.proof_worker_ms
    )));
    assert!(html.contains("0 sorry (kernel audit passed)"));
    assert!(!render_audit_html(&negative, false).contains("0 sorry (kernel audit passed)"));
    assert_eq!(ok.proofs.laws_unknown, 1);
    assert!(ok.proofs.lean_pending_laws.is_empty());
    assert!(
        ok.spec_properties
            .iter()
            .any(|r| r.evidence.iter().any(|e| e.contains("law_identity_list")))
    );
    let stale = run(dir.path(), CLEAN, "lean_proofs='verified'", "");
    fail(&stale, "lean_proofs", "stale generated module");
    let package = stale.proofs.lean_proof_package.as_ref().expect("package");
    let detail = package.audit_detail.as_deref().expect("diagnostic");
    assert!(detail.starts_with("missing or stale generated module "));
    let html = render_audit_html(&stale, false);
    let panel = html
        .split_once("<h2>Proof package</h2>")
        .expect("package panel")
        .1;
    assert!(panel.contains("fail-box") && panel.contains(detail));
    assert!(
        stale
            .axes
            .iter()
            .any(|a| a.key == "lean-proof-package" && a.strict && a.failed == 1)
    );
    fs::write(
        &module,
        format!("{theorem}theorem tampered : True := by sorry\n"),
    )
    .expect("tamper");
    let invalid = check();
    fail(&invalid, "lean_proofs", "lake check");
    fail(&invalid, "laws", "identity_list unknown");
    fs::write(&module, unrelated).expect("drift");
    fail(&check(), "lean_proofs", "lake comparator");
}

#[test]
fn solver_uncertainty_never_certifies_an_asserted_policy() {
    let spec = r"
machine Queue {
    tapes { items: List<Int> }
    rule first {items: [head, tail @ ..] => tail }
    rule second {items: [item, rest @ ..] => rest }
}";
    fail(
        &audit_spec(spec, "determinism='strict'"),
        "determinism",
        "unknown rules",
    );
    pass(&audit_spec(spec, "determinism='ordered'"));
    fail(
        &audit_spec(spec, "progress='no_dead_rules'"),
        "progress",
        "outside typed SMT fragment",
    );
}

#[test]
fn guard_bindings_and_observable_constructors() {
    let complete = CLEAN.replace("requires n < 10;", "let copy = n; requires copy < 10;");
    pass(&audit_spec(&complete, "progress='deadlock_free'"));
    let tagged = format!(
        "enum Signal {{ Early, Late }}\n{}",
        PRIVATE.replace("emits U8", "emits Signal").replace(
            "emit c;",
            "emit if k == 0 { Signal::Early } else { Signal::Late };"
        )
    );
    fail(
        &audit_spec(&tagged, ISOLATE),
        "noninterference",
        "event leak witness",
    );
    pass(&audit_spec(&tagged.replace("k == 0", "c == 0"), ISOLATE));
    pass(&audit_spec(
        &PRIVATE.replace("emit c;", "emit k ^ k;"),
        ISOLATE,
    ));
    fail(
        &audit_spec(&PRIVATE.replace("k ^ 3", "k + 1"), ISOLATE),
        "noninterference",
        "witness",
    );
}

#[test]
fn module_codec_checks_each_positive_member_independently() {
    let dir = tempdir().expect("scratch");
    let base = dir.path();
    fs::create_dir(base.join("spec")).expect("spec directory");
    fs::write(
        base.join("spec/main.kayo"),
        r#"
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Num : Int = "[0-9]+", }
enum Term { Lit(Int) }
grammar Text : Lex <-> Term { Term { Num(n) <-> Term::Lit(n); } }
fn check_files(files: List<(Str, Str)>) -> Result<Str, Str> { Result::Ok("ok") }
"#,
    )
    .expect("spec");
    fs::write(
        base.join("hillclimb.toml"),
        r#"
[spec]
entry = "spec/main.kayo"
driver = "source"
eval = "check_files"
[[projection]]
name = "files"
domain = { shape = "modules" }
[[subject]]
kind = "core-eval"

[[subject]]
kind = "expected"
role = "oracle"
[hillclimb]
codec_policy = "roundtrip"
[[case]]
id = "bundle"
files = ["main.kayo", "dep.kayo"]
expect = "ok:ok"
"#,
    )
    .expect("manifest");
    fs::write(base.join("main.kayo"), "1\n").expect("entry");
    let audit = |dep| {
        fs::write(base.join("dep.kayo"), dep).expect("dependency");
        run_audit(
            base,
            &AuditOptions {
                run_mutations: false,
                run_prove: false,
                gate: true,
                ..AuditOptions::default()
            },
        )
        .expect("module audit")
    };
    let report = audit(" 2 ");
    pass(&report);
    assert!(report.spec_properties[0].evidence[0].contains("2 positive"));
    fail(
        &audit("?"),
        "codec_policy",
        "bundle::dep.kayo AST parse refused",
    );
}

#[test]
fn ordered_refusals_and_lexical_events_are_observable() {
    let policy = "noninterference='strict'\nsecret_tapes={M=['key']}";
    let event = "machine M emits U8 { tapes { key: U8, pubx: U8 } rule top { key: k, pubx: 0 => 1 } where { emit k; let k = 0; } }";
    fail(
        &audit_spec(event, policy),
        "noninterference",
        "event leak witness",
    );
    for body in [
        "requires k + 1 == 0;",
        "let v = k + 1; requires false;",
        "emit k + 1; requires false;",
    ] {
        let spec = format!(
            "machine M emits U8 {{ tapes {{ key: U8, pubx: U8 }} rule top {{ key: k }} where {{ {body} }} rule fallback {{ pubx: 0 => 1 }} }}"
        );
        fail(
            &audit_spec(&spec, policy),
            "noninterference",
            "timing leak witness",
        );
    }
    let reasons =
        "machine M { tapes { key: U8 } rule top { key: k => if k == 0 { k - 1 } else { k / 0 } } }";
    fail(
        &audit_spec(reasons, policy),
        "noninterference",
        "timing leak witness",
    );
    let shadowed = "machine M { tapes { key: U8, pubx: U8 } rule first { pubx: _ => 1 } rule hidden { key: k, pubx: _ => k } }";
    pass(&audit_spec(shadowed, policy));
    fail(
        &audit_spec(shadowed, "progress='no_dead_rules'"),
        "progress",
        "dead rule hidden",
    );
}

#[test]
fn progress_requires_completed_transitions() {
    for rhs in ["Option::None?", "n / 0"] {
        let spec = format!("machine M {{ tapes {{ x: U8 }} rule top {{ x: n => {rhs} }} }}");
        for policy in ["progress='deadlock_free'", "progress='no_dead_rules'"] {
            fail(
                &audit_spec(&spec, policy),
                "progress",
                "dead rule top (UNSAT)",
            );
        }
    }
    let stuck = "machine M { tapes { x: U8 } rule top { x: n } where { requires n + 1 == 1; } rule backup { x: _ => 0 } }";
    fail(
        &audit_spec(stuck, "progress='deadlock_free'"),
        "progress",
        "stuck state",
    );
}

#[test]
fn declaration_kinds_and_typed_costs() {
    let collision = "const f: Int = 0; fn f() -> Int { unconstrained<Int>() } machine M { tapes { x: Int } rule r { x: _ => f() } }";
    fail(
        &audit_spec(collision, "determinism='strict'"),
        "determinism",
        "unconstrained",
    );
    let reverse =
        "machine Work { tapes { xs: List<Int> } rule reverse() { xs: ys => List::reverse(ys) } }";
    fail(
        &audit_spec(reverse, "step_complexity='o1'"),
        "step_complexity",
        "List::reverse",
    );
    for (op, args) in [("concat", "ys, ys"), ("take", "ys, 1"), ("drop", "ys, 1")] {
        let call = format!("List::{op}");
        let spec = reverse.replace("List::reverse(ys)", &format!("{call}({args})"));
        fail(
            &audit_spec(&spec, "step_complexity='o1'"),
            "step_complexity",
            &call,
        );
    }
    let entries = "machine Work { tapes { xs: Map<Int, Int> } rule scan() { xs: ys } where { let items = Map::entries(ys); } }";
    fail(
        &audit_spec(entries, "step_complexity='o1'"),
        "step_complexity",
        "Map::entries",
    );
    let indirect = "const xs: List<Int> = List::reverse([1,2]); fn f() -> List<Int> { xs } machine M { tapes { x: List<Int> } rule r { x: _ => f() } }";
    fail(
        &audit_spec(indirect, "step_complexity='o1'"),
        "step_complexity",
        "List::reverse",
    );
}

#[test]
fn effects_and_manifest_targets_cannot_be_ignored() {
    fail(
        &audit_spec(
            "effect E { fn read() -> U8; law impossible: false; }",
            "laws='all_proved'",
        ),
        "laws",
        "E::impossible refuted",
    );
    fail(
        &audit_spec(
            "machine M [Ghost] { tapes { x: U8 } rule act { x: _ => 0 } }",
            "allowed_effects=[]",
        ),
        "allowed_effects",
        "Ghost",
    );
    for (key, value) in [
        ("determinism", "strict"),
        ("progress", "deadlock_free"),
        ("step_complexity", "o1"),
        ("codec_policy", "roundtrip"),
        ("grammar_class", "lr1"),
    ] {
        fail(
            &audit_spec(CLEAN, &format!("{key}_overrides={{Typo='{value}'}}")),
            key,
            "unknown override target Typo",
        );
    }
    fail(
        &audit_spec(CLEAN, "noninterference='strict'\nsecret_tapes={Boxed=[]}"),
        "noninterference",
        "empty secret_tapes",
    );
    for src in [
        "fn bad() -> U8 { let x: U8 = 255; x + 1 }",
        "fn bad(x: U8) -> U8 requires x + 1 == 0 { x }",
    ] {
        fail(
            &audit_spec(src, "bounds='strict'"),
            "bounds",
            "arithmetic bounds warning",
        );
    }
}

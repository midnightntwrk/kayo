//! End-to-end specification policies in source-driven hillclimb manifests.
use kayo_dsl::lang::{
    audit::{
        AuditOptions, AuditReport, LegsSource, html::render_audit_html, render_next_text, run_audit,
    },
    backend::lean::{
        TOOLCHAIN,
        audit::{self, Mode},
    },
    compare::CompareLeg,
};
use std::{fs, path::Path, process::Command};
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
legs = ["core-eval"]
[oracle]
kind = "expected"
[hillclimb]
{settings}
[[program]]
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
            run_prove: false,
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
    let clean = audit_spec(spec, policy);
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
            Command::new("node")
                .arg("--check")
                .arg(path)
                .status()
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
    let check = || run(dir.path(), UNKNOWN, policy, "");
    fail(
        &audit_spec(CLEAN, "lean_proofs='verified'"),
        "lean_proofs",
        "missing Lean",
    );
    let lean = dir.path().join("lean");
    fs::create_dir(&lean).expect("package");
    let prelude = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lean/kayo-prelude")
        .canonicalize()
        .expect("prelude");
    fs::write(lean.join("lean-toolchain"), TOOLCHAIN).expect("pin");
    fs::write(lean.join("lakefile.lean"),format!("import Lake\nopen Lake DSL\npackage proofs\nrequire «kayo-prelude» from \"{}\"\n@[default_target] lean_lib Proofs\n",prelude.display())).expect("lakefile");
    let module = lean.join("Proofs.lean");
    let theorem =
        "theorem law_identity_list (xs : List Int) : (xs ++ []).length = xs.length := by simp\n";
    fs::write(&module, theorem).expect("theorem");
    let freeze = lean.join("freeze.txt");
    audit::run(&lean, Mode::Record(&freeze), None).expect("record");
    let ok = check();
    pass(&ok);
    assert_eq!(ok.proofs.laws_unknown, 1);
    assert!(ok.proofs.lean_pending_laws.is_empty());
    assert!(
        ok.spec_properties
            .iter()
            .any(|r| r.evidence.iter().any(|e| e.contains("law_identity_list")))
    );
    pass(&run(dir.path(), CLEAN, "lean_proofs='verified'", ""));
    fs::write(&module, theorem.replace("by simp", "by sorry")).expect("tamper");
    let invalid = check();
    fail(&invalid, "lean_proofs", "forbidden token");
    fail(&invalid, "laws", "identity_list unknown");
    fs::write(&module, theorem.replace("List Int", "List Nat")).expect("drift");
    fail(
        &run(dir.path(), CLEAN, "lean_proofs='verified'", ""),
        "lean_proofs",
        "drift",
    );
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
    fs::write(
        base.join("spec.kayo"),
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
entry = "spec.kayo"
driver = "source"
eval = "check_files"
[[projection]]
name = "files"
applies_to = "modules"
[oracle]
kind = "expected"
[hillclimb]
codec_policy = "roundtrip"
[[program]]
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

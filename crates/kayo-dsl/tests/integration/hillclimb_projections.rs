//! Behavioral checks for source projections, proof expectations, and shared cache reuse.

use kayo_dsl::lang::{
    audit::{AuditOptions, GapSeverity, ObjectOptions, run_audit, run_audit_with_objects},
    cache::MemoryCache,
    flow::{KayoFlowManifest, source_corpus_files},
};
use std::fs;

const FLOW: &str = r#"
[spec]
entry = "spec.kayo"
driver = "source"
[[subject]]
kind = "core-eval"
[[subject]]
kind = "expected"
role = "oracle"
[[subject]]
kind = "core-eval"
role = "object"
jobs = 2
prove = true
[[projection]]
name = "result"
eval = "eval_source"
domain = { shape = "single" }
[[projection]]
name = "static-check"
eval = "check_source"
domain = { shape = "single" }
oracle = "kayo-dsl-check"
[[case]]
id = "a"
file = "a.kayo"
expect = "ok:constant"
expected_laws = { negative = "refuted" }
[[case]]
id = "b"
file = "b.kayo"
expect = "ok:constant"
[[property]]
name = "same"
relation = "equivalent_outputs"
cases = ["a", "b"]
"#;

#[test]
fn projection_properties_cache_invalidation_and_expected_refutations() {
    let dir = tempfile::tempdir().expect("scratch");
    let base = dir.path();
    let manifest = base.join("hillclimb.toml");
    let spec = base.join("spec.kayo");
    let body = r#"
        fn eval_source(src: Str) -> Result<Str, Str> { Result::Ok("constant") }
        fn check_source(src: Str) -> Result<Str, Str> { Result::Ok("ok") }
    "#;
    fs::write(&manifest, FLOW).expect("manifest");
    fs::write(&spec, body).expect("specification");
    fs::write(base.join("a.kayo"), "law negative: 1 == 2; test a { 1 }").expect("a");
    fs::write(base.join("b.kayo"), "test b { 2 }").expect("b");
    let cache = MemoryCache::new();
    let options = AuditOptions {
        run_mutations: false,
        gate: true,
        ..AuditOptions::default()
    };
    let objects = ObjectOptions {
        cache: Some(&cache),
        ..ObjectOptions::default()
    };
    let audit = || run_audit_with_objects(&manifest, &options, &objects).expect("source audit");
    let cold = audit();
    assert!(cold.soundness_ok, "{:?}", cold.soundness_failures);
    assert_eq!(cold.cases.len(), 2);
    assert!(cold.cases[0].legs.contains_key("static-check:core-eval"));
    assert_eq!((cold.cache_hits, cold.cache_misses), (0, 3));
    let warm = audit();
    assert_eq!((warm.cache_hits, warm.cache_misses), (3, 0));

    // Property evaluation must use the actual evaluator even when both pins are identical.
    fs::write(&spec, body.replace("\"constant\"", "src")).expect("change evaluator");
    let changed = audit();
    assert!(!changed.properties[0].holds);
    assert_eq!((changed.cache_hits, changed.cache_misses), (2, 1));

    fs::write(&spec, body).expect("restore evaluator");
    fs::write(base.join("b.kayo"), "test b { 3 }").expect("change one object");
    let changed = audit();
    assert_eq!((changed.cache_hits, changed.cache_misses), (1, 2));
    fs::write(&manifest, FLOW.replace("refuted", "proved")).expect("change proof expectation");
    let mismatch = audit();
    assert!(!mismatch.gate_ok && !mismatch.soundness_ok);
    assert!(
        mismatch
            .gaps
            .iter()
            .any(|g| g.severity == GapSeverity::Soundness && g.id == "a")
    );
    fs::write(base.join("MUTATIONS.toml"), "[[mutation]").expect("invalid TOML");
    let err = run_audit(&manifest, &AuditOptions::default()).expect_err("malformed mutations");
    assert!(err.to_string().contains("MUTATIONS.toml"), "{err}");
}

#[test]
fn module_review_tracks_every_member_and_ignores_order() {
    let dir = tempfile::tempdir().expect("scratch");
    let base = dir.path();
    let manifest = base.join("hillclimb.toml");
    fs::write(base.join("a.kayo"), "fn f() -> Int { 1 }").expect("dependency");
    fs::write(base.join("main.kayo"), "import a::{f}; test t { f() }").expect("main");
    fs::write(
        &manifest,
        r#"
[spec]
entry = "spec.kayo"
driver = "source"
[[case]]
id = "bundle"
files = ["a.kayo", "main.kayo"]
"#,
    )
    .expect("manifest");
    let mut flow = KayoFlowManifest::load(&manifest).expect("flow");
    let entry = &mut flow.cases[0];
    let before = entry.review_source(base).expect("bundle");
    assert_eq!(before.0, base.join("main.kayo"));
    assert_eq!(source_corpus_files(base).expect("paths").len(), 2);
    entry.files.reverse();
    assert_eq!(entry.review_source(base).expect("reordered"), before);
    fs::write(base.join("a.kayo"), "fn f() -> Int { 2 }").expect("changed");
    assert_ne!(entry.review_source(base).expect("changed"), before);
}

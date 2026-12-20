use super::*;
use crate::lang::compare::{CompareLeg, RefusalPhase, evaluate_core_leg_batch_with_hooks};
use crate::lang::elaborate_spec;
use std::collections::BTreeMap;

fn scratch() -> tempfile::TempDir {
    let root = cache_dir().expect("cache root");
    fs::create_dir_all(&root).expect("create root");
    tempfile::tempdir_in(root).expect("isolated cache")
}

#[test]
fn compiler_runtime_and_emitter_are_key_inputs() {
    let original = key("world", "rustc", "rt", "lib", "driver");
    for other in [
        key("world", "rustc2", "rt", "lib", "driver"),
        key("world", "rustc", "rt2", "lib", "driver"),
        key("world", "rustc", "rt", "lib2", "driver"),
        key("world", "rustc", "rt", "lib", "driver2"),
    ] {
        assert_ne!(original, other);
    }
}

#[test]
fn reuse_across_vectors_and_rebuild_on_function_edit() {
    let cache = scratch();
    let mut builds = 0;
    let mut paths = Vec::new();
    let version = rustc_version().expect("rustc");
    for (delta, tests) in [
        (1, "test a { add(42) }"),
        (1, "test a { add(42) }"),
        (1, "test b { add(73) } test c { add(0) }"),
        (2, "test b { add(73) } test c { add(0) }"),
    ] {
        let core = elaborate_spec(&format!(
            "fn add(x: Int) -> Int requires x > 0 {{ x + {delta} }} {tests}"
        ))
        .expect("valid program");
        let lib = emit_runner_lib(&core);
        assert!(!lib.contains("__kayo_test"));
        assert!(!lib.contains("__kayo_vec"));
        validate_native_lib(&core, &lib).expect("hygiene");
        let driver = driver(&core);
        let key = key(&core.semantic_digest, version, RUNTIME, &lib, &driver);
        let path = cached(cache.path(), &key, |dir| {
            builds += 1;
            compile(dir, &lib, &driver)
        })
        .expect("build");
        let cases: Vec<_> = core.tests.iter().collect();
        let calls: Vec<_> = cases
            .iter()
            .map(|t| request(&core, t).expect("entry call"))
            .collect();
        let results = run(&path, &calls).expect("run");
        assert_eq!(
            results,
            evaluate_core_leg_batch_with_hooks(
                CompareLeg::CoreEval,
                &core,
                &cases,
                &BTreeMap::new()
            )
        );
        if results.len() == 2 {
            assert_eq!(
                results[1],
                CanonicalOutcome::Refused {
                    code: "fn-requires-failed".into(),
                    phase: RefusalPhase::Runtime
                }
            );
        }
        paths.push(path);
    }
    assert_eq!(builds, 2);
    assert_eq!(paths[0], paths[1]);
    assert_eq!(paths[1], paths[2]);
    assert_ne!(paths[2], paths[3]);
}

#[test]
fn jsonl_batches_preserve_escaping_order_and_refusals() {
    let core = elaborate_spec(
        r#"
        fn echo(xs: List<(Str, Str)>, b: Bool) -> List<(Str, Str)> requires b { xs }
        fn wide(n: Int) -> Int { n }
        test a { echo([("sentinel", "λ\n\"\\")], true) }
        test b { echo([], false) }
        test c { wide(12345678901234567890123456789012345678901234567890) }
    "#,
    )
    .expect("valid program");
    let tests: Vec<_> = core.tests.iter().cycle().take(1024).collect();
    assert!(!emit_runner_lib(&core).contains("sentinel"));
    let expected =
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &BTreeMap::new());
    assert_eq!(evaluate(&core, &tests).expect("runner"), expected);
    assert_eq!(
        evaluate_core_leg_batch_with_hooks(
            CompareLeg::Native,
            &core,
            &tests[..1],
            &BTreeMap::new()
        ),
        expected[..1]
    );
    let inline = elaborate_spec("test t { 1 + 2 }").expect("inline");
    assert!(evaluate(&inline, &[&inline.tests[0]]).is_none());
}

#[test]
fn concurrent_publication_exposes_one_complete_runner() {
    let cache = scratch();
    let barrier = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        for byte in [0, 1] {
            let barrier = &barrier;
            let root = cache.path();
            scope.spawn(move || {
                let path = cached(root, "race", |dir| {
                    fs::write(dir.join("runner"), [byte; 4096]).expect("write");
                    barrier.wait();
                    Ok(())
                })
                .expect("publish");
                let bytes = fs::read(path).expect("read");
                assert!(bytes == [0; 4096] || bytes == [1; 4096]);
            });
        }
    });
    assert_eq!(fs::read_dir(cache.path()).expect("cache").count(), 1);
}

#[test]
fn multiple_lines_and_malformed_requests_are_independent() {
    let core = elaborate_spec("const value: U8 = 17; fn get() -> U8 { value } test t { get() }")
        .expect("zero-argument function");
    let root = scratch();
    compile(root.path(), &emit_runner_lib(&core), &driver(&core)).expect("compile");
    let out = ProcessSpec::new(root.path().join("runner"))
        .stdin_bytes(b"[\"get\"]\n[\n[\"unknown\"]\n[[\"get\"],[\"get\"]]\n")
        .run()
        .expect("JSONL");
    assert!(out.success());
    let rows: Vec<CanonicalOutcome> = out
        .stdout_lossy()
        .lines()
        .map(|s| serde_json::from_str(s).expect("outcome"))
        .collect();
    assert_eq!(rows.len(), 5);
    assert_eq!(
        rows[0],
        CanonicalOutcome::Finished {
            value: "int(17)".into()
        }
    );
    assert!(matches!(rows[1], CanonicalOutcome::Error { .. }));
    assert!(matches!(rows[2], CanonicalOutcome::Error { .. }));
    assert_eq!(rows[3], rows[0]);
    assert_eq!(rows[4], rows[0]);
}

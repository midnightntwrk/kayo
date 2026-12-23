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
        let results = run::<CanonicalOutcome>(&path, &calls).expect("run");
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

#[test]
fn coverage_cache_reuses_binary_and_invalidates_world_and_slot_changes() {
    let cache = scratch();
    let mut builds = 0;
    let mut paths = Vec::new();
    for (delta, arg) in [(1, 3), (1, 3), (1, 7), (2, 7)] {
        let core = elaborate_spec(&format!(
            "fn add(x: Int) -> Int {{ x + {delta} }} test t {{ add({arg}) }}"
        ))
        .expect("valid spec");
        let production = emit_runner_lib(&core);
        assert!(!production.contains("__cov"));
        assert!(!production.contains("extern crate std"));
        validate_native_lib(&core, &production).expect("production hygiene");
        let (lib, slots) = emit_coverage_lib(&core);
        let driver = driver_source(&core, COVERAGE_RESPONSE);
        let key = coverage_key(&core, &lib, &driver, &slots.digest()).expect("rustc");
        assert!(key.ends_with("-cov"));
        assert_ne!(
            Some(&key),
            coverage_key(&core, &lib, &driver, "changed").as_ref()
        );
        let path = cached_locked(cache.path(), &key, |dir| {
            builds += 1;
            compile(dir, &lib, &driver)
        })
        .expect("publish coverage runner");
        let request = request(&core, &core.tests[0]).expect("entry");
        let mut rows = run::<Response>(&path, &[request]).expect("coverage response");
        let row = rows.pop().expect("one case");
        assert_eq!(
            row.outcome,
            CanonicalOutcome::Finished {
                value: format!("int({})", arg + delta)
            }
        );
        assert_eq!(slots.decode(row.hits, row.mcdc).expect("slots").fn_hits["add"], 1);
        paths.push(path);
    }
    assert_eq!(builds, 2);
    assert_eq!(paths[0], paths[1]);
    assert_eq!(paths[1], paths[2]);
    assert_ne!(paths[2], paths[3]);
}

#[test]
fn coverage_isolated_across_workers_batches_and_refusals() {
    let core = elaborate_spec(
        r"
        fn plus(x: Int) -> Int { x + 1 }
        fn choose(x: Int) -> Int requires x > 0 {
            if x == 1 { plus(x) } else { plus(plus(x)) }
        }
        fn nibbles(b: U8) -> U8 {
            match b {
                bits![hi: 4, lo: 4] => hi + lo,
                _ => 0,
            }
        }
        test a { choose(1) }
        test b { choose(0) }
        test c { choose(9) }
        test d { plus(0) }
        test e { nibbles(18) }
    ",
    )
    .expect("heterogeneous inputs");
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
    let tests: Vec<_> = core.tests.iter().collect();
    let outcomes =
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &BTreeMap::new());
    let expected: Vec<_> = outcomes
        .into_iter()
        .zip(tests.iter().map(|t| {
            crate::lang::core_eval::eval_test_with_shared_schema(
                &core,
                t,
                &schema,
                &BTreeMap::new(),
            )
            .1
        }))
        .collect();
    assert_eq!(expected[4].1.bits_hits.len(), 1);
    std::thread::scope(|scope| {
        for offset in 0..3 {
            let expected = &expected;
            let core = &core;
            let calls: Vec<_> = tests
                .iter()
                .copied()
                .cycle()
                .skip(offset)
                .take(513)
                .collect();
            scope.spawn(move || {
                let rows = evaluate_native_coverage(core, &calls, &BTreeMap::new())
                    .expect("runner")
                    .expect("literal calls");
                assert_eq!(rows.len(), calls.len());
                for (i, row) in rows.iter().enumerate() {
                    assert_eq!(row, &expected[(i + offset) % expected.len()]);
                }
            });
        }
    });
    let inline = elaborate_spec("test inline { 1 + 2 }").expect("inline test");
    assert!(
        evaluate_native_coverage(&inline, &[&inline.tests[0]], &BTreeMap::new())
            .expect("fallback")
            .is_none()
    );
}

#[test]
fn coverage_distinguishes_cst_parse_unparse_and_partial_reductions() {
    let core = elaborate_spec(
        r#"
        tokens Lex { Num: Int = "[0-9]+", }
        enum Tree { Num(Int), Add(Tree, Tree) }
        grammar ExprG: Lex <-> Tree {
            Tree {
                "(" e ")" <-> e;
                Num(n) <-> Tree::Num(n);
                a "+" b <-> Tree::Add(a,b);
                precedence { left Tree::Add; }
            }
        }
        fn roundtrip(s: Str) -> Str {
            match ExprG_parse_cst(s) {
                Option::Some(c) => ExprG_unparse(c.ast),
                Option::None => "",
            }
        }
        fn parse(s: Str) -> Option<Tree> { ExprG_parse_str(s) }
        test a { roundtrip("(1+2)+3") }
        test b { roundtrip("1+") }
        test c { parse("(1+2)+3") }
        test d { parse("1+") }
    "#,
    )
    .expect("grammar");
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
    let tests: Vec<_> = core.tests.iter().collect();
    let rows = evaluate_native_coverage(&core, &tests, &BTreeMap::new())
        .expect("runner")
        .expect("supported");
    for (test, (_, rc)) in tests.iter().zip(&rows) {
        let expected = crate::lang::core_eval::eval_test_with_shared_schema(
            &core,
            test,
            &schema,
            &BTreeMap::new(),
        )
        .1;
        assert_eq!(rc, &expected, "{}", test.name);
    }
    assert!(!rows[0].1.grammar_unparse_hits.is_empty());
    assert!(rows[1].1.grammar_label_hits.is_empty());
    assert!(!rows[2].1.syntax_paths_hit.is_empty());
    assert!(!rows[3].1.grammar_label_hits.is_empty());
}

#[test]
fn coverage_for_machine_rollbacks_effects_and_distinct_runs() {
    let core = elaborate_spec(
        r"
        effect Sensor { fn read(n: Int) -> Int; }
        machine Sampler[Sensor] {
            states { Start, Next, terminal Done }
            tapes { x: Int }
            rule skip: Start -> Done { x: n => n } where {
                let v = Sensor::read(n);
                requires v == 0;
            }
            rule sample: Start -> Next { x: n => n + 1 } where {
                let v = Sensor::read(n);
                requires v == 7;
            }
            rule finish: Next -> Done { x: n => n * 2 }
        }
        test t with { Sensor::read(1) => 7 } {
            let a = Sampler::run({ x: 1 });
            let b = Sampler::run({ x: 1 });
            a.last.tapes.x + b.last.tapes.x
        }
    ",
    )
    .expect("machine");
    let (_, expected) =
        crate::lang::core_eval::eval_program_with_rich_coverage(&core, &BTreeMap::new());
    assert_eq!(expected.rule_matched["Sampler::skip"], 2);
    assert!(!expected.rule_fired.contains_key("Sampler::skip"));
    assert_eq!(expected.effect_edges_hit.len(), 1);
    assert_eq!(expected.rule_windows_hit.len(), 1);
    // Inline World-2 bodies are outside the JSONL protocol. Drive the generated
    // machine directly to check the same hook bindings and run boundaries.
    let (lib, slots) = emit_coverage_lib(&core);
    let root = scratch();
    compile(root.path(), &lib, r#"
        fn main() {
            let mut hooks = spec::__KayoHooks::default();
            hooks.sensor.read_entries.push((spec::KayoInt::from(1i128),spec::KayoInt::from(7i128)));
            for _ in 0..2 {
                let tapes = spec::SamplerTapes { x: std::sync::Arc::new(spec::KayoInt::from(1i128)) };
                spec::SamplerTrace::run_auto(tapes,hooks.clone()).unwrap();
            }
            for (i,n) in spec::__cov::take() { println!("H:[{i},{n}]"); }
            for (g,v) in spec::__cov::take_mcdc() { println!("M:[{g},{v}]"); }
        }
    "#).expect("compile generated machine");
    let out = ProcessSpec::new(root.path().join("runner"))
        .run()
        .expect("machine driver");
    assert!(out.success(), "{}", out.stderr_lossy());
    let mut hits = Vec::new();
    let mut mcdc = Vec::new();
    for line in out.stdout_lossy().lines() {
        if let Some(rest) = line.strip_prefix("H:") {
            hits.push(serde_json::from_str(rest).expect("hit"));
        } else if let Some(rest) = line.strip_prefix("M:") {
            mcdc.push(serde_json::from_str(rest).expect("mcdc"));
        }
    }
    assert_eq!(slots.decode(hits, mcdc).expect("slots"), expected);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end CoreEval vs Native run_handled isolation for both MTrace::<input_rule> and typestate handle resume()"
)]
fn nested_trace_input_rule_preserves_enclosing_run_handled_rule_windows() {
    let core = elaborate_spec(
        r"
        machine M2 {
            tapes { y: Int, }
            rule go() { y: v => v + 1, }
        }
        machine M1 {
            states { Init, Wait, terminal Done }
            tapes { x: Int, }
            rule r1: Init -> Wait { x: v => v + 1, }
            rule step(d: Int): Wait -> Done { x: v => v + d, }
        }
        test t_nested {
            let tr = M1::run({ x: 10 }) handle {
                Wait => step(M2::init({ y: 5 }).go().last.tapes.y),
            };
            tr.last.tapes.x == 17
        }
    ",
    )
    .expect("nested_core");
    let (_, expected) =
        crate::lang::core_eval::eval_program_with_rich_coverage(&core, &BTreeMap::new());
    assert!(
        expected.rule_windows_hit.contains("rule_win::M1::r1->step"),
        "expected rule_win::M1::r1->step in CoreEval: {:?}",
        expected.rule_windows_hit
    );
    let (lib, slots) = emit_coverage_lib(&core);
    let root = scratch();
    compile(
        root.path(),
        &lib,
        r#"
        fn main() {
            let hooks = spec::__KayoHooks::default();
            let tapes = spec::M1Tapes { x: std::sync::Arc::new(spec::KayoInt::from(10i128)) };
            let tr = spec::M1Trace::run_handled(tapes, hooks.clone(), |t, st, h| {
                if matches!(st, spec::M1State::Wait) {
                    let m2 = spec::M2Trace::init(
                        spec::M2Tapes { y: std::sync::Arc::new(spec::KayoInt::from(5i128)) },
                        h.clone(),
                    )
                    .__kayo_rule_go()
                    .unwrap();
                    let d = (*m2.steps().last().unwrap().tapes.y).clone();
                    spec::__kayo_input_M1_step(t, st, d, h)
                } else {
                    Ok(None)
                }
            })
            .unwrap();
            assert_eq!(*tr.steps().last().unwrap().tapes.x, spec::KayoInt::from(17i128));
            for (i, n) in spec::__cov::take() { println!("H:[{i},{n}]"); }
            for (g, v) in spec::__cov::take_mcdc() { println!("M:[{g},{v}]"); }
        }
    "#,
    )
    .expect("compile nested machine");
    let out = ProcessSpec::new(root.path().join("runner"))
        .run()
        .expect("nested runner");
    assert!(out.success(), "{}", out.stderr_lossy());
    let mut hits = Vec::new();
    let mut mcdc = Vec::new();
    for line in out.stdout_lossy().lines() {
        if let Some(rest) = line.strip_prefix("H:") {
            hits.push(serde_json::from_str(rest).expect("hit"));
        } else if let Some(rest) = line.strip_prefix("M:") {
            mcdc.push(serde_json::from_str(rest).expect("mcdc"));
        }
    }
    let actual = slots.decode(hits, mcdc).expect("slots");
    assert_eq!(
        actual.rule_windows_hit, expected.rule_windows_hit,
        "Native MTrace::<input_rule> must not corrupt enclosing run_handled rule_windows"
    );
    assert_eq!(actual, expected);

    // Round 10 Lens B P0-1: typestate handle `M1Init::init(...).resume()` must record its own
    // `rule_windows` standalone AND stay isolated when nested inside another machine's run_handled.
    let ts_core = elaborate_spec(
        r"
        machine M2 {
            states { S0, S1, terminal S2 }
            tapes { y: Int, }
            rule a: S0 -> S1 { y: v => v + 1, }
            rule b: S1 -> S2 { y: v => v + 2, }
        }
        machine M1 {
            states { Init, Wait, terminal Done }
            tapes { x: Int, }
            rule r1: Init -> Wait { x: v => v + 1, }
            rule step(d: Int): Wait -> Done { x: v => v + d, }
        }
        test t { true }
    ",
    )
    .expect("ts_core");
    let (ts_lib, ts_slots) = emit_coverage_lib(&ts_core);
    let ts_root = scratch();
    compile(
        ts_root.path(),
        &ts_lib,
        r#"
        fn main() {
            let hooks = spec::__KayoHooks::default();
            let tapes = spec::M1Tapes { x: std::sync::Arc::new(spec::KayoInt::from(10i128)) };
            let _ = spec::M1Trace::run_handled(tapes, hooks.clone(), |t, st, h| {
                if matches!(st, spec::M1State::Wait) {
                    let yld = spec::M2S0::init(spec::M2Tapes {
                        y: std::sync::Arc::new(spec::KayoInt::from(5i128)),
                    })
                    .resume();
                    let d = match yld {
                        spec::M2Yield::S2(s2) => (*s2.tapes.y).clone(),
                        _ => panic!("expected M2Yield::S2"),
                    };
                    spec::__kayo_input_M1_step(t, st, d, h)
                } else {
                    Ok(None)
                }
            })
            .unwrap();
            for (i, n) in spec::__cov::take() { println!("H:[{i},{n}]"); }
            for (g, v) in spec::__cov::take_mcdc() { println!("M:[{g},{v}]"); }
        }
    "#,
    )
    .expect("compile typestate resume");
    let ts_out = ProcessSpec::new(ts_root.path().join("runner"))
        .run()
        .expect("typestate runner");
    assert!(ts_out.success(), "{}", ts_out.stderr_lossy());
    let mut ts_hits = Vec::new();
    let mut ts_mcdc = Vec::new();
    for line in ts_out.stdout_lossy().lines() {
        if let Some(rest) = line.strip_prefix("H:") {
            ts_hits.push(serde_json::from_str(rest).expect("hit"));
        } else if let Some(rest) = line.strip_prefix("M:") {
            ts_mcdc.push(serde_json::from_str(rest).expect("mcdc"));
        }
    }
    let ts_cov = ts_slots
        .decode(ts_hits, ts_mcdc)
        .expect("typestate resume nested in run_handled must produce valid same-machine slots");
    assert!(
        ts_cov.rule_windows_hit.contains("rule_win::M1::r1->step")
            && ts_cov.rule_windows_hit.contains("rule_win::M2::a->b")
            && ts_cov.rule_windows_hit.len() == 2,
        "expected exact windows {{M1::r1->step, M2::a->b}}, got {:?}",
        ts_cov.rule_windows_hit
    );
}

#[test]
fn streamed_schemata_match_the_batch_build_and_keep_campaign_indices() {
    let spec = |body: &str| {
        elaborate_spec(&format!(
            "fn add(x: Int) -> Int {{ {body} }} test t {{ add(7) }} test z {{ add(0) }}"
        ))
        .expect("program")
    };
    let base = spec("x + 1");
    let foreign = elaborate_spec(
        "struct S { a: Int } fn add(x: Int) -> Int { x + 5 } test t { add(7) } test z { add(0) }",
    )
    .expect("incompatible");
    let mutants = [spec("x + 2"), foreign, spec("x * 3")];
    let batch = MutantSchemata::build(&base, &mutants.iter().collect::<Vec<_>>())
        .expect("batch")
        .expect("compatible");
    let mut builder = SchemataBuilder::new(&base).expect("builder");
    for (index, mutant) in mutants.iter().enumerate() {
        builder.push_mutant(index * 2, mutant).expect("push");
    }
    let streamed = builder.finish().expect("stream").expect("compatible");
    assert_eq!(streamed.path, batch.path);
    for (index, mutant) in mutants.iter().enumerate() {
        let id = streamed.id(index * 2);
        assert_eq!(id, batch.id(index));
        assert_eq!(id.is_none(), index == 1);
        let Some(id) = id else { continue };
        let calls: Vec<_> = base.tests.iter().map(|t| (id, t)).collect();
        let outcomes = streamed.batch(&base, &calls).expect("streamed run");
        assert_eq!(outcomes, batch.batch(&base, &calls).expect("batch run"));
        for (outcome, test) in outcomes.iter().zip(&mutant.tests) {
            let one = mutant.with_tests(vec![test.clone()]).expect("one test");
            assert_eq!(
                outcome,
                &crate::lang::compare::evaluate_core_leg(CompareLeg::CoreEval, &one)
            );
        }
    }
    assert_eq!(streamed.id(1), None);
    assert_eq!(streamed.id(99), None);
}

#[test]
fn schemata_reuse_only_matching_variants_and_leave_production_clean() {
    use crate::lang::backend::{Backend as _, native::NativeBackend};

    let cache = scratch();
    let spec = |n| {
        elaborate_spec(&format!(
            "fn add(x: Int) -> Int {{ x + {n} }} test t {{ add(7) }}"
        ))
        .expect("program")
    };
    let base = spec(1);
    let mutant = spec(2);
    let cold = MutantSchemata::build_in(&base, &[&mutant], cache.path(), compile)
        .expect("compile")
        .expect("compatible");
    let warm = MutantSchemata::build_in(&base, &[&mutant], cache.path(), |_, _, _| {
        panic!("schemata cache hit invoked the compiler")
    })
    .expect("reuse")
    .expect("compatible");
    assert_eq!(cold.path, warm.path);
    assert!(warm.path.ends_with("runner"));
    assert!(
        warm.path
            .parent()
            .expect("cache directory")
            .file_name()
            .expect("key")
            .to_string_lossy()
            .ends_with("-schemata")
    );
    let changed = MutantSchemata::build_in(&base, &[&spec(3)], cache.path(), compile)
        .expect("rebuild")
        .expect("compatible");
    assert_ne!(warm.path, changed.path);
    let test = &base.tests[0];
    let outputs = warm
        .batch(&base, &[(1, test), (0, test), (1, test)])
        .expect("dispatch");
    for (actual, program) in outputs.iter().zip([&mutant, &base, &mutant]) {
        assert_eq!(
            actual,
            &crate::lang::compare::evaluate_core_leg(CompareLeg::CoreEval, program)
        );
    }
    let output = NativeBackend.emit(&base).expect("production");
    let lib = &output
        .files
        .iter()
        .find(|f| f.path == "src/lib.rs")
        .expect("library")
        .contents;
    validate_native_lib(&base, lib).expect("no_std and safe");
    assert!(lib.starts_with("#![no_std]"));
    for forbidden in [
        "MUTANT_ID",
        "__mutant_",
        "extern crate std",
        "thread_local!",
        "unsafe ",
    ] {
        assert!(!lib.contains(forbidden), "{forbidden}");
    }
}

#[test]
fn runtime_optimization_is_fingerprinted() {
    let without_opt: Vec<_> = RUNTIME_FLAGS
        .iter()
        .copied()
        .filter(|&f| f != "-O")
        .collect();
    let mut flags = COMPILE_FLAGS.to_vec();
    flags[0] = &without_opt;
    assert_ne!(
        key("w", "v", "rt", "lib", "driver"),
        key_with_flags("w", "v", "rt", "lib", "driver", &flags)
    );
}

#[test]
fn jsonl_rejects_signed_escapes_and_non_json_whitespace() {
    let core = elaborate_spec("fn echo(s: Str) -> Str { s } test t { echo(\"1\") }").expect("echo");
    let root = scratch();
    compile(root.path(), &emit_runner_lib(&core), &driver(&core)).expect("compile");
    let input = [
        r#"["echo","\u+031"]"#,
        "\u{a0}[\"echo\",\"1\"]",
        "[\"echo\",\u{b}\"1\"]",
        "[\"echo\",\"1\"]\u{2003}",
        " \t[\"echo\",\r\"\\u0031\"]\t",
    ]
    .join("\n");
    let out = ProcessSpec::new(root.path().join("runner"))
        .stdin_bytes(input.as_bytes())
        .run()
        .expect("JSONL");
    assert!(out.success());
    let rows: Vec<CanonicalOutcome> = out
        .stdout_lossy()
        .lines()
        .map(|s| serde_json::from_str(s).expect("response"))
        .collect();
    assert_eq!(rows.len(), 5);
    assert!(
        rows[..4]
            .iter()
            .all(|r| matches!(r, CanonicalOutcome::Error { .. }))
    );
    assert_eq!(
        rows[4],
        CanonicalOutcome::Finished {
            value: "str(\"1\")".into()
        }
    );
}

fn native_parity(core: &CoreProgram) -> Vec<(CanonicalOutcome, RichCaseCoverage)> {
    let tests: Vec<_> = core.tests.iter().collect();
    let hooks = BTreeMap::new();
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(core));
    let expected = evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, core, &tests, &hooks);
    assert_eq!(evaluate(core, &tests).expect("ordinary runner"), expected);
    let rows = evaluate_native_coverage(core, &tests, &hooks)
        .expect("runner")
        .expect("coverage");
    assert_eq!(rows.len(), tests.len());
    for (i, test) in tests.iter().enumerate() {
        assert_eq!(rows[i].0, expected[i], "{}", test.name);
        assert_eq!(
            rows[i].1,
            crate::lang::core_eval::eval_test_with_shared_schema(core, test, &schema, &hooks).1,
            "{}",
            test.name
        );
    }
    rows
}

#[test]
fn recursive_key_order_matches_core_in_all_emitters() {
    let src = r"
        enum Key { K(Option<Int>) }
        struct Record { z: List<Key>, a: Int }
        fn enums() -> List<(Key, Int)> {
            let a = Map::insert(Map::empty(), Key::K(Option::None), 0);
            Map::entries(Map::insert(a, Key::K(Option::Some(1)), 1))
        }
        fn tuples() -> List<((Int, Option<Int>), Int)> {
            let a: Map<(Int, Option<Int>), Int> = Map::insert(Map::empty(), (1, Option::None), 0);
            Map::entries(Map::insert(a, (1, Option::Some(1)), 1))
        }
        fn nested() -> Set<Map<Set<Record>, Int>> {
            let a = Set::insert(Set::empty(), new Record { z: [Key::K(Option::None)], a: 0 });
            let b = Set::insert(Set::empty(), new Record { z: [Key::K(Option::Some(1))], a: 1 });
            let s = Set::insert(Set::empty(), Map::insert(Map::empty(), a, 0));
            Set::insert(s, Map::insert(Map::empty(), b, 1))
        }
        test a { enums() }
        test b { tuples() }
        test c { nested() }
    ";
    let core = elaborate_spec(src).expect("keys");
    let rows = native_parity(&core);
    let mutant = elaborate_spec(&src.replace("None), 0", "None), 9")).expect("mutant");
    let runner = MutantSchemata::build(&core, &[&mutant])
        .expect("build")
        .expect("schemata");
    let calls: Vec<_> = core.tests.iter().map(|test| (0, test)).collect();
    assert_eq!(
        runner.batch(&core, &calls).expect("batch"),
        rows.into_iter().map(|r| r.0).collect::<Vec<_>>()
    );
}

#[test]
fn requires_precedes_negative_decreases() {
    let core = elaborate_spec(
        "#[decreases(n - 1)] fn check(n: Int) -> Int requires n > 0 { n } test t { check(0) }",
    )
    .expect("check");
    assert_eq!(
        native_parity(&core)[0].0,
        CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: "fn-requires-failed".into()
        }
    );
}

#[test]
fn lazy_constants_share_only_the_first_call_edge_per_case() {
    let core = elaborate_spec(
        "
        fn initialize() -> Int { 7 }
        const SHARED: Int = initialize();
        fn first() -> Int { SHARED }
        fn second() -> Int { SHARED }
        fn both() -> Int { first() + second() }
        test a { both() } test b { both() }",
    )
    .expect("lazy constant");
    let expected = native_parity(&core);
    assert_eq!(expected[0].1.fn_hits["initialize"], 1);
    assert_eq!(expected[0].1.call_edges_hit.len(), 3);
    let tests: Vec<_> = core.tests.iter().cycle().take(32).collect();
    let rows = evaluate_native_coverage(&core, &tests, &BTreeMap::new())
        .expect("runner")
        .expect("coverage");
    assert_eq!(
        rows,
        expected.into_iter().cycle().take(32).collect::<Vec<_>>()
    );
}

#[test]
fn public_lexer_does_not_extend_decimal_tokens() {
    let core = elaborate_spec(
        r#"
        tokens Lex { Decimal: Str = "[0-9]+[.][0-9]+", }
        enum Tree { Number(Str) }
        grammar G: Lex <-> Tree { Tree { Decimal(n) <-> Tree::Number(n); } }
        fn lex(s: Str) -> List<Str> { G_lex(s) }
        test t { lex("1.2") }
    "#,
    )
    .expect("decimal");
    assert_eq!(
        native_parity(&core)[0].0,
        CanonicalOutcome::Finished {
            value: r#"list([str("1"), str("."), str("2")])"#.into()
        }
    );
}

#[test]
fn runner_key_binds_every_compile_flag_and_its_stage() {
    let original = key("w", "v", "rt", "lib", "driver");
    for (i, group) in COMPILE_FLAGS.iter().enumerate() {
        for j in 0..group.len() {
            let mut changed = group.to_vec();
            changed.remove(j);
            let mut stages = COMPILE_FLAGS.to_vec();
            stages[i] = &changed;
            assert_ne!(
                original,
                key_with_flags("w", "v", "rt", "lib", "driver", &stages)
            );
        }
    }
}

#[test]
fn native_call_fuel_stops_before_lazy_initializer_and_resets_per_case() {
    let src = "
        fn initialize() -> Int { 7 }
        const LATE: Int = initialize();
        partial fn tree(n: Int) -> Int {
            if n == 0 { 1 } else { tree(n - 1) + tree(n - 1) }
        }
        fn run(n: Int) -> Int { tree(n) + LATE }
        test exhausted { run(16) }
        test fresh { run(1) }";
    let core = elaborate_spec(src).expect("binary recursion");
    let rows = native_parity(&core);
    let exhausted = CanonicalOutcome::Incomplete {
        reason: "call-fuel-exhausted".into(),
    };
    assert_eq!(rows[0].0, exhausted);
    assert!(!rows[0].1.fn_hits.contains_key("initialize"));
    assert_eq!(rows[1].1.fn_hits["initialize"], 1);
    let mutant = elaborate_spec(&src.replace("{ 7 }", "{ 9 }")).expect("mutant");
    let runner = MutantSchemata::build(&core, &[&mutant])
        .expect("build")
        .expect("supported");
    let id = runner.id(0).expect("mutation id");
    assert_eq!(
        runner.batch(&core, &[(id, &core.tests[0])]).expect("run"),
        [exhausted]
    );
}

#[test]
fn native_undef_label_matches_core_eval() {
    let core = elaborate_spec(
        r#"fn pick(b: Bool) -> U8 { if b { 7 } else { undef("neg_index") } }
        fn wrap(b: Bool) -> List<U8> { [pick(b), 1] }
        test value { pick(true) }
        test direct { pick(false) }
        test nested { wrap(false) }
        fn strict(x: U8) -> U8 { let _ = undef("unused"); x }
        test strict { strict(1) }"#,
    )
    .expect("undef");
    let rows = native_parity(&core);
    let undef = |label: &str| CanonicalOutcome::Refused {
        phase: RefusalPhase::Runtime,
        code: format!("undef:{label}"),
    };
    assert!(matches!(rows[0].0, CanonicalOutcome::Finished { .. }));
    assert_eq!(rows[1].0, undef("neg_index"));
    assert_eq!(rows[2].0, undef("neg_index"));
    assert_eq!(rows[3].0, undef("unused"));
}

const LANES: &str = "struct Word<N> { bits: List<Bool> }
struct Pair<N, T> { l: Word<N>, r: Word<N + 1>, v: T }
machine Lanes<const N: Nat> { tapes { w: Word<N>, p: Pair<N, U8>, n: U8 } rule step() { n: x => x } }
law keeps: forall [a, b] in Lanes::steps. a.tapes.n == b.tapes.n;
relation wider(a: Lanes<2>, b: Lanes<4>);
fn width(x: Word<2>) -> U64 { List::len(x.bits) }
fn flip(x: Word<2>) -> Word<2> { new Word { bits: [false, true] } }
fn run(x: U64) -> U64 { width(flip(new Word { bits: [true] })) + x }
test t { run(1) }
";

#[test]
fn native_runs_const_nat_generic_machine_instances_like_core_eval() {
    let core = elaborate_spec(LANES).expect("generic machine");
    assert!(core.machines.iter().any(|m| !m.generic_params.is_empty()));
    let rows = native_parity(&core);
    assert_eq!(
        rows[0].0,
        CanonicalOutcome::Finished {
            value: "int(3)".into()
        }
    );
    let out = crate::lang::backend::Backend::emit(&crate::lang::backend::native::NativeBackend, &core)
        .expect("native emit instantiates generic machines");
    let lib = out
        .files
        .iter()
        .find(|f| f.path.ends_with("lib.rs"))
        .expect("lib.rs");
    assert!(lib.contents.contains("Lanes__2") && lib.contents.contains("Lanes__4"));

    let template = elaborate_spec(&LANES.replace("relation wider(a: Lanes<2>, b: Lanes<4>);\n", ""))
        .expect("unused template");
    let err = crate::lang::backend::Backend::emit(&crate::lang::backend::native::NativeBackend, &template)
        .expect_err("an uninstantiated template is refused");
    assert!(err.to_string().contains("no closed instance"), "{err}");
    let tests: Vec<_> = template.tests.iter().collect();
    let native =
        evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &template, &tests, &BTreeMap::new());
    assert!(
        matches!(&native[0], CanonicalOutcome::Error { message } if message.contains("no closed instance")),
        "{native:?}"
    );
}

#[test]
fn native_runs_the_generic_abi_refinement_corpus_like_core_eval() {
    let src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/corpus/15-abi-refinement-v2.kayo"),
    )
    .expect("corpus 15");
    let core = elaborate_spec(&src).expect("corpus 15 elaborates");
    let tests: Vec<_> = core.tests.iter().collect();
    let hooks = BTreeMap::new();
    let expected = evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks);
    assert!(matches!(expected[0], CanonicalOutcome::Finished { .. }), "{expected:?}");
    assert_eq!(
        evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &hooks),
        expected
    );
}

#[test]
fn public_lexer_prioritizes_exact_declared_comment_literals() {
    let core = elaborate_spec(
        r#"
        tokens Lex { Word: Str = "[a-z]+", }
        enum Tree { Line, Block }
        grammar G: Lex <-> Tree {
            Tree { "//" <-> Tree::Line; "/*" <-> Tree::Block; }
        }
        fn lex(s: Str) -> List<Str> { G_lex(s) }
        test t { lex("// a /* b") }
    "#,
    )
    .expect("comment literals");
    assert_eq!(
        native_parity(&core)[0].0,
        CanonicalOutcome::Finished {
            value: r#"list([str("//"), str("a"), str("/*"), str("b")])"#.into()
        }
    );
}

#[test]
fn bytes_zeros_over_budget_is_incomplete_on_core_eval_and_native() {
    let core = elaborate_spec(
        "fn zeros_len(n: U64) -> U64 { Bytes::len(Bytes::zeros(n)) }
        test small { zeros_len(3) }
        test huge { zeros_len(1099511627776) }",
    )
    .expect("bytes zeros");
    let tests: Vec<_> = core.tests.iter().collect();
    let expected =
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &BTreeMap::new());
    assert_eq!(
        expected[1],
        CanonicalOutcome::Incomplete {
            reason: crate::lang::stdlib_pure::BYTES_ALLOC_LIMIT_REASON.into()
        }
    );
    assert_eq!(evaluate(&core, &tests).expect("runner"), expected);
}

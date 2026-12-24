use super::*;
use crate::lang::compare::{CompareLeg, RefusalPhase, evaluate_core_leg_batch_with_hooks};
use crate::lang::elaborate_spec;
use std::collections::BTreeMap;

fn defaults(count: usize) -> Vec<NormativeLimits> {
    vec![NormativeLimits::DEFAULT; count]
}

fn finished(value: &str) -> CanonicalOutcome {
    CanonicalOutcome::Finished {
        value: value.into(),
    }
}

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
    assert_eq!(evaluate(&core, &tests, &defaults(tests.len())).expect("runner"), expected);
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
    assert!(evaluate(&inline, &[&inline.tests[0]], &defaults(1)).is_none());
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

/// Sends raw lines to a worker and returns its `(id, body)` frames.
fn raw_frames(runner: &Path, input: &str) -> Vec<(Option<u64>, CanonicalOutcome)> {
    #[derive(serde::Deserialize)]
    struct Frame {
        id: Option<u64>,
        body: CanonicalOutcome,
    }
    let out = ProcessSpec::new(runner)
        .stdin_bytes(input.as_bytes())
        .run()
        .expect("worker");
    assert!(out.success());
    out.stdout_lossy()
        .lines()
        .map(|s| serde_json::from_str(s).expect("frame"))
        .map(|f: Frame| (f.id, f.body))
        .collect()
}

#[test]
fn frames_carry_ids_and_malformed_requests_are_independent() {
    let core = elaborate_spec("const value: U8 = 17; fn get() -> U8 { value } test t { get() }")
        .expect("zero-argument function");
    let root = scratch();
    compile(root.path(), &emit_runner_lib(&core), &driver(&core)).expect("compile");
    let rows = raw_frames(
        &root.path().join("runner"),
        "[\"7\",[\"get\"]]\n[\n[\"8\",[\"unknown\"]]\n[\"get\"]\n[\"9\",[\"get\"]]\n",
    );
    let ids: Vec<_> = rows.iter().map(|(id, _)| *id).collect();
    assert_eq!(ids, [Some(7), None, Some(8), None, Some(9)]);
    for (i, (_, outcome)) in rows.iter().enumerate() {
        if i % 4 == 0 {
            assert_eq!(*outcome, finished("int(17)"));
        } else {
            assert!(matches!(outcome, CanonicalOutcome::Error { .. }));
        }
    }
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
        let (lib, slots) = emit_coverage_lib(&core, &core);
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
    let (lib, slots) = emit_coverage_lib(&core, &core);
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
    reason = "verifies CoreEval and Native coverage parity across primitives and rule bodies"
)]
fn rule_bodies_and_primitives_have_equal_core_and_native_coverage() {
    use crate::lang::coverage::{BranchKind, CoverageSchema, branch_records};
    use std::collections::BTreeSet;

    let cases = [
        (6, 8, 1),
        (1, 8, 2),
        (2, 8, 3),
        (2, 8, 9),
        (0, 8, 101),
        (5, 8, 1),
        (1, 8, 0),
    ];
    let mut src = String::from(
        "fn half(a: U8, b: U8) -> U8 { if b > 100 { 0 } else { a / b } }
         machine M emits U8 {
             tapes { x: U8, y: U8, }
             states { Idle, Busy { n: U8 }, terminal Done, }
             rule step(d: U8): Idle -> match d {
                 9 => Done,
                 _ => if d > 1 { Busy { n: d - 1 } } else { Idle },
             } {
                 x: n => if n == 2 { n << d } else {
                     match U8::checked_div(n, d) { Option::Some(q) => q, Option::None => 0, }
                 },
                 y: m => half(m, d),
             } where {
                 let k = if n > 5 { n % 4 } else { n };
                 requires 100 / (k + 1) > 25;
                 emit (match k { 0 => 1, _ => k, });
             }
         }\n",
    );
    for (i, (x, y, d)) in cases.iter().enumerate() {
        let _ = writeln!(src, "test t{i} {{ M::init({{ x: {x}, y: {y} }}).step({d}).last }}");
    }
    let core = elaborate_spec(&src).expect("machine");
    let schema = std::sync::Arc::new(CoverageSchema::from_program(&core));
    let expected: Vec<RichCaseCoverage> = core
        .tests
        .iter()
        .map(|test| {
            crate::lang::core_eval::eval_test_with_shared_schema(
                &core,
                test,
                &schema,
                &BTreeMap::new(),
            )
            .1
        })
        .collect();

    let (lib, slots) = emit_coverage_lib(&core, &core);
    let root = scratch();
    let driver = format!(
        r#"
        fn main() {{
            for (x, y, d) in {cases:?} {{
                let tapes = spec::MTapes {{ x: std::sync::Arc::new(x), y: std::sync::Arc::new(y) }};
                let _ = spec::MTrace::init(tapes, spec::__KayoHooks::default()).__kayo_rule_step(d);
                println!("C:");
                for (i, n) in spec::__cov::take() {{ println!("H:[{{i}},{{n}}]"); }}
                for (g, v) in spec::__cov::take_mcdc() {{ println!("M:[{{g}},{{v}}]"); }}
            }}
        }}
    "#
    );
    compile(root.path(), &lib, &driver).expect("compile machine");
    let out = ProcessSpec::new(root.path().join("runner"))
        .run()
        .expect("machine driver");
    assert!(out.success(), "{}", out.stderr_lossy());
    let mut rows = Vec::new();
    for line in out.stdout_lossy().lines() {
        if line == "C:" {
            rows.push((Vec::new(), Vec::new()));
            continue;
        }
        let (hits, mcdc) = rows.last_mut().expect("case");
        if let Some(rest) = line.strip_prefix("H:") {
            hits.push(serde_json::from_str(rest).expect("hit"));
        } else if let Some(rest) = line.strip_prefix("M:") {
            mcdc.push(serde_json::from_str(rest).expect("mcdc"));
        }
    }
    let actual: Vec<RichCaseCoverage> = rows
        .into_iter()
        .map(|(hits, mcdc)| slots.decode(hits, mcdc).expect("slots"))
        .collect();
    assert_eq!(actual, expected);

    let hits: BTreeSet<String> = expected
        .iter()
        .flat_map(|r| r.branch_hits.keys().cloned())
        .collect();
    let records: BTreeSet<String> = branch_records(&core)
        .into_iter()
        .filter(|b| !matches!(b.kind, BranchKind::RuleFire | BranchKind::RuleReject))
        .map(|b| b.id)
        .collect();
    assert!(hits.is_subset(&records), "{hits:?}");
    assert_eq!(
        records.difference(&hits).map(String::as_str).collect::<Vec<_>>(),
        [
            "prim::rule::M::step#0::rem::trap",
            "prim::rule::M::step#1::div::trap",
        ],
        "only the traps of non-zero divisors stay open"
    );
    assert!(!expected[6].rule_fired.contains_key("M::step"));
    assert!(expected[6].branch_hits.contains_key("prim::fn::half#0::div::trap"));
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
    let (lib, slots) = emit_coverage_lib(&core, &core);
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
    let (ts_lib, ts_slots) = emit_coverage_lib(&ts_core, &ts_core);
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
        let calls: Vec<_> = base
            .tests
            .iter()
            .map(|t| (id, t, kayo_budget::NormativeLimits::DEFAULT))
            .collect();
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
        .batch(&base, &[(1, test, NormativeLimits::DEFAULT), (0, test, NormativeLimits::DEFAULT), (1, test, NormativeLimits::DEFAULT)])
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
        r#"["0",["echo",["str","\u+031"]]]"#,
        "\u{a0}[\"1\",[\"echo\",[\"str\",\"1\"]]]",
        "[\"2\",[\"echo\",\u{b}[\"str\",\"1\"]]]",
        "[\"3\",[\"echo\",[\"str\",\"1\"]]]\u{2003}",
        " \t[\"4\",[\"echo\",[\"str\",\r\"\\u0031\"]]]\t",
    ]
    .join("\n");
    let rows = raw_frames(&root.path().join("runner"), &input);
    assert_eq!(rows.len(), 5);
    assert!(
        rows[..4]
            .iter()
            .all(|(id, r)| id.is_none() && matches!(r, CanonicalOutcome::Error { .. }))
    );
    assert_eq!(rows[4], (Some(4), finished("str(\"1\")")));
}

fn native_parity(core: &CoreProgram) -> Vec<(CanonicalOutcome, RichCaseCoverage)> {
    let tests: Vec<_> = core.tests.iter().collect();
    let hooks = BTreeMap::new();
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(core));
    let expected = evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, core, &tests, &hooks);
    assert_eq!(evaluate(core, &tests, &defaults(tests.len())).expect("ordinary runner"), expected);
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
    let calls: Vec<_> = core.tests.iter().map(|test| (0, test, NormativeLimits::DEFAULT)).collect();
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
        runner.batch(&core, &[(id, &core.tests[0], NormativeLimits::DEFAULT)]).expect("run"),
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
        fn strict(x: U8) -> U8 { let _: U8 = undef("unused"); x }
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

const LANES: &str = "struct Word<const N: Nat> { bits: List<Bool> }
struct Pair<const N: Nat, T> { l: Word<N>, r: Word<N + 1>, v: T }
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
    let out = crate::lang::backend::Backend::emit(&crate::lang::backend::native::NativeBackend, &template)
        .expect("an unused template is dropped");
    let lib = out
        .files
        .iter()
        .find(|f| f.path.ends_with("lib.rs"))
        .expect("lib.rs");
    assert!(!lib.contents.contains("Lanes"), "{}", lib.contents);
    crate::lang::backend::native::emit_component_crate(&template, None)
        .expect("a component drops the same template");
    assert_eq!(native_parity(&template)[0].0, finished("int(3)"));
}

#[test]
fn const_generic_functions_run_like_core_eval() {
    let core = elaborate_spec(
        "fn width<const N: Nat>() -> Int { N }
        #[decreases(k)]
        fn swap<const A: Nat, const B: Nat>(k: U8) -> Int { if (k == 0) { A } else { swap::<B, A>(k - 1) } }
        fn unused<const N: Nat>() -> Int { N + 1 }
        machine Idle<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } }
        test eight { width::<8>() }
        fn sum(x: Int) -> Int { width::<8>() + width::<3>() + x }
        test two_instances { sum(0) }
        test even { swap::<2, 5>(4) }
        test odd { swap::<2, 5>(3) }",
    )
    .expect("const functions");
    let values: Vec<_> = native_parity(&core).into_iter().map(|row| row.0).collect();
    assert_eq!(values, ["int(8)", "int(11)", "int(2)", "int(5)"].map(finished));
}

#[test]
fn shrinking_const_recursion_runs_like_core_eval() {
    let core = elaborate_spec(
        "partial fn countdown<const A: Nat, const B: Nat, const C: Nat, const D: Nat>() -> Int {
            if (A == 0) { 0 } else { A + countdown::<B, C, D, 0>() }
        }
        test four { countdown::<4, 3, 2, 1>() }
        test zero { countdown::<0, 0, 0, 0>() }",
    )
    .expect("recursion");
    assert_eq!(core.executable().expect("closes").fns.len(), 5);
    let values: Vec<_> = native_parity(&core).into_iter().map(|row| row.0).collect();
    assert_eq!(values, ["int(10)", "int(0)"].map(finished));
}

#[test]
fn const_parameters_are_readable_in_machine_rules_on_both_legs() {
    let src = "machine M<const N: Nat> { tapes { n: Int } rule tick { n: x => x + N } where { requires x < N; } }
        test moves { M::<3>::run({ n: 1 }).last.tapes.n }
        test further { M::<5>::run({ n: 1 }).last.tapes.n }
        test stuck { M::<3>::run({ n: 3 }).last.tapes.n }";
    assert_eq!(agreed(src), ["int(4)", "int(6)", "int(3)"].map(finished));

    let core = elaborate_spec(src).expect("machine");
    let expected = crate::lang::core_eval::eval_program_all_tests_with_rich_coverage(
        &core,
        &BTreeMap::new(),
    );
    assert_eq!(expected.rule_fired["M::tick"], 2);
    let (lib, slots) = emit_coverage_lib(&core, core.executable().expect("closes"));
    let root = scratch();
    compile(root.path(), &lib, r#"
        fn main() {
            let n = |n: i128| std::sync::Arc::new(spec::KayoInt::from(n));
            let hooks = spec::__KayoHooks::default;
            spec::M__3Trace::run_auto(spec::M__3Tapes { n: n(1) }, hooks()).unwrap();
            spec::M__5Trace::run_auto(spec::M__5Tapes { n: n(1) }, hooks()).unwrap();
            spec::M__3Trace::run_auto(spec::M__3Tapes { n: n(3) }, hooks()).unwrap();
            for (i,n) in spec::__cov::take() { println!("H:[{i},{n}]"); }
            for (g,v) in spec::__cov::take_mcdc() { println!("M:[{g},{v}]"); }
        }
    "#).expect("compile generated instances");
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
fn native_erases_const_indices_without_a_generic_machine() {
    const WORD: &str = "struct Word<const N: Nat> { bits: List<Bool> }\n";
    for (rest, value) in [
        ("fn run(x: U64) -> U64 { x + 1 }\ntest t { run(1) }\n", "int(2)"),
        (
            "fn width(x: Word<7>) -> U64 { List::len(x.bits) }
fn flip(x: Word<7>) -> Word<7> { new Word { bits: [false, true] } }
fn run(x: U64) -> U64 { width(flip(new Word { bits: [true] })) + x }
test t { run(1) }
",
            "int(3)",
        ),
    ] {
        let core = elaborate_spec(&format!("{WORD}{rest}")).expect("const-indexed struct");
        assert!(core.machines.is_empty());
        let finished = CanonicalOutcome::Finished {
            value: value.into(),
        };
        assert_eq!(native_parity(&core)[0].0, finished, "{rest}");
        let tests: Vec<_> = core.tests.iter().collect();
        assert_eq!(
            evaluate_core_leg_batch_with_hooks(CompareLeg::Native, &core, &tests, &BTreeMap::new()),
            [finished],
            "{rest}"
        );
    }
}

#[test]
fn native_runs_generic_functions_over_const_indices_like_core_eval() {
    let core = elaborate_spec(
        "struct Word<const N: Nat> { bits: List<Bool> }
struct Tag<T> { n: U64 }
fn len<const N: Nat>(w: Word<N>) -> U64 { List::len(w.bits) }
fn concat<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }
fn succ<const N: Nat>(w: Word<N>) -> Word<N + 1> { new Word { bits: List::concat(w.bits, [true]) } }
fn mk<T>() -> Tag<T> { new Tag { n: 5 } }
fn pick<const N: Nat, T>(w: Word<N>, v: T, d: T) -> T { if (List::len(w.bits) == 0) { d } else { v } }
fn blank<T>(t: Tag<T>) -> U64 { let x: Option<T> = Option::None; if (x is Option::None) { t.n } else { 0 } }
fn two() -> Word<2> { new Word { bits: [true, false] } }
fn tag() -> Tag<U8> { mk() }
fn unused<const N: Nat>(w: Word<N>) -> Word<N> { w }
fn run_len(x: U64) -> U64 { len(two()) + x }
fn run_concat(x: U64) -> U64 { len(concat(two(), succ(two()))) + x }
fn run_bits(x: U64) -> List<Bool> { concat(two(), succ(two())).bits }
fn run_phantom(x: U64) -> U64 { blank(tag()) + x }
fn run_mixed(x: U64) -> (U64, List<Bool>) { (pick(two(), x, 8), pick(two(), [true], [])) }
test len { run_len(0) }
test concat { run_concat(0) }
test bits { run_bits(0) }
test phantom { run_phantom(0) }
test mixed { run_mixed(7) }
",
    )
    .expect("generic functions over const indices");
    let rows = native_parity(&core);
    let value = |i: usize| match &rows[i].0 {
        CanonicalOutcome::Finished { value } => value.as_str(),
        other => panic!("{}: {other:?}", core.tests[i].name),
    };
    assert_eq!((value(0), value(1), value(3)), ("int(2)", "int(5)", "int(5)"));
    for i in [2, 4] {
        value(i);
    }
}

#[test]
fn native_runs_let_annotations_of_generic_machine_instances() {
    let core = elaborate_spec(
        "machine M<T> { tapes { v: Option<T>, n: U8 } rule set(x: Option<T>) { v: _ => { let y: Option<T> = x; y }, n: k => k } }
relation uses(a: M<U8>, b: M<Bool>);
fn run(x: U64) -> U64 { x + 1 }
test t { run(1) }
",
    )
    .expect("generic machine");
    assert_eq!(
        native_parity(&core)[0].0,
        CanonicalOutcome::Finished {
            value: "int(2)".into()
        }
    );
}

#[test]
fn native_binds_a_submachine_with_an_at_pattern_like_core_eval() {
    let core = elaborate_spec(
        "machine Conn { tapes { n: U8 } states { Closed, Open }
    rule open(): Closed -> Open { n: x => U8::wrapping_add(x, 1) }
    rule close(): Open -> Closed { n: x => x } }
machine Host { tapes { c: Conn } states { Idle, Live }
    rule go(): Idle -> Live { c: _ => match c { q @ Conn::Closed => q.open(), q @ Conn::Open => q } } }
test t { Host::init({ c: Conn::init({ n: 4 }) }).go() }
",
    )
    .expect("at pattern on a sub-machine");
    let tests: Vec<_> = core.tests.iter().collect();
    let run = |leg| evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &BTreeMap::new());
    let native = run(CompareLeg::Native);
    assert_eq!(native, run(CompareLeg::CoreEval));
    let CanonicalOutcome::Finished { value } = &native[0] else {
        panic!("{native:?}");
    };
    assert!(value.contains("Open") && value.contains('5'), "{value}");
}

#[test]
fn native_artifacts_identify_the_source_of_a_generic_machine_program() {
    use crate::lang::backend::native::{NativeBackend, emit_component_crate};
    use crate::lang::backend::{Backend as _, BackendOutput};

    let observed = format!("{LANES}query seen(a: Lanes<8>) -> U8 {{ 0 }}\n");
    let plain = elaborate_spec(LANES).expect("generic machine");
    let observed = elaborate_spec(&observed).expect("query over a further instance");
    assert_eq!(plain.semantic_digest, observed.semantic_digest);
    assert_ne!(
        plain.executable().expect("instances").semantic_digest,
        observed.executable().expect("instances").semantic_digest,
        "a World-2 query selects a further instance"
    );

    let declared = format!(
        "pub const SEMANTIC_DIGEST: &str = \"{}\";",
        plain.semantic_digest
    );
    let library = |core| NativeBackend.emit(core).expect("native emit");
    let component = |core| emit_component_crate(core, None).expect("component emit");
    let emitted = |output: BackendOutput, path: &str| {
        let file = output.files.into_iter().find(|f| f.path == path);
        file.expect(path).contents
    };
    for lib in [
        emitted(library(&observed), "src/lib.rs"),
        emitted(component(&observed), "src/spec.rs"),
    ] {
        assert!(lib.contains(&declared));
    }
    for lib in [
        emitted(library(&plain), "src/lib.rs"),
        emitted(component(&plain), "src/spec.rs"),
    ] {
        assert!(lib.contains(&declared));
        let dir = scratch();
        let source = dir.path().join("spec.rs");
        std::fs::write(&source, &lib).expect("write");
        let built = crate::lang::compare::native_rustc(dir.path())
            .expect("runtime")
            .args(["--edition=2024", "--crate-type=lib", "--crate-name=spec", "-o"])
            .arg(dir.path().join("libspec.rlib"))
            .arg(&source)
            .run()
            .expect("rustc");
        assert!(built.success(), "{}", built.stderr_lossy());
        assert!(lib.contains("Lanes__2") && lib.contains("Lanes__4"));
    }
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
    assert_eq!(evaluate(&core, &tests, &defaults(tests.len())).expect("runner"), expected);
}

const LIMITS_SPEC: &str = "
    partial fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }
    partial fn deep(n: Int) -> Int { if n == 0 { 0 } else { 1 + deep(n - 1) } }
    machine Tick {
        tapes { x: U64 }
        rule tick { x: v => v + 1 } where { requires v < 8; }
    }
    machine Held {
        states { Wait, terminal Done }
        tapes { x: U64 }
        rule add(d: U64): Wait -> Wait { x: v => v + d }
    }
    test fuel { count(150000) }
    test depth { deep(20) }
    test fuel_inline { count(150000) + 1 }
    test depth_inline { deep(20) + 1 }
    test run { Tick::run({ x: 0 }).last.tapes.x }
    test resume { Tick::init({ x: 0 }).resume().last.tapes.x }
    test handled { (Held::run({ x: 0 }) handle { Wait => add(1), }).last.tapes.x }
";

fn incomplete(reason: &str) -> CanonicalOutcome {
    CanonicalOutcome::Incomplete {
        reason: reason.into(),
    }
}

/// Runs `names` on both legs in one batch each and requires equal outcomes.
fn both_legs(names: &[(&str, NormativeLimits)]) -> Vec<CanonicalOutcome> {
    let core = elaborate_spec(LIMITS_SPEC).expect("limits spec");
    let tests: Vec<&TestDecl> = names
        .iter()
        .map(|(name, _)| core.tests.iter().find(|t| t.name == *name).expect("test"))
        .collect();
    let limits: Vec<_> = names.iter().map(|&(_, l)| l).collect();
    let run = |leg| {
        crate::lang::compare::evaluate_batch_with_limits(
            leg,
            &core,
            &tests,
            &BTreeMap::new(),
            std::time::Duration::from_secs(60),
            &limits,
        )
    };
    let native = run(CompareLeg::Native);
    assert_eq!(native, run(CompareLeg::CoreEval));
    native
}

#[test]
fn dynamic_limits_agree_with_core_eval_for_calls_and_inline_bodies() {
    let default = NormativeLimits::DEFAULT;
    let fuel = NormativeLimits {
        call_fuel: 500_000,
        ..default
    };
    let depth = NormativeLimits {
        call_depth: 16,
        ..default
    };
    let steps = NormativeLimits {
        machine_steps: 5,
        ..default
    };
    let exact = NormativeLimits {
        machine_steps: 8,
        ..default
    };
    for suffix in ["", "_inline"] {
        let name = |base: &str| format!("{base}{suffix}");
        let names = [name("fuel"), name("depth")];
        let [f, d] = names.each_ref().map(String::as_str);
        let got = both_legs(&[(f, default), (f, fuel), (d, default), (d, depth)]);
        assert_eq!(got[0], incomplete("call-fuel-exhausted"));
        assert_eq!(got[3], incomplete("call-depth-limit:16"));
        for i in [1, 2] {
            assert!(matches!(got[i], CanonicalOutcome::Finished { .. }), "{i}: {:?}", got[i]);
        }
    }
    for name in ["run", "resume"] {
        let got = both_legs(&[(name, steps), (name, exact)]);
        assert_eq!(got[0], incomplete("fuel-exhausted:5"));
        assert_eq!(
            got[1],
            CanonicalOutcome::Finished {
                value: "int(8)".into()
            }
        );
    }
    assert_eq!(both_legs(&[("handled", steps)]), [incomplete("fuel-exhausted:5")]);
}

#[test]
fn one_runner_applies_the_limits_of_each_call() {
    let src = "partial fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }
         test a { count(1000) } test b { count(1000) } test c { count(1000) }";
    let core = elaborate_spec(src).expect("spec");
    let tests: Vec<_> = core.tests.iter().collect();
    let with_fuel = |call_fuel| NormativeLimits {
        call_fuel,
        ..NormativeLimits::DEFAULT
    };
    let limits = [with_fuel(50), with_fuel(5000), with_fuel(50)];
    let finished = CanonicalOutcome::Finished {
        value: "int(0)".into(),
    };
    let exhausted = incomplete("call-fuel-exhausted");
    let expected = [exhausted.clone(), finished.clone(), exhausted];
    let calls = limited_requests(&core, &tests, &limits).expect("calls");

    let root = scratch();
    let mut builds = 0;
    let mut build = |dir: &Path, lib: &str, driver: &str| {
        builds += 1;
        compile(dir, lib, driver)
    };
    let shared = evaluate_calls(&core, &core, &calls, Ok(root.path()), &mut build).expect("shared");
    assert_eq!(shared, expected);
    assert_eq!(builds, 1);

    let plain = tempfile::tempdir_in(root.path()).expect("plain dir");
    compile(plain.path(), &emit_runner_lib(&core), &driver(&core)).expect("plain");
    let runner = plain.path().join("runner");
    assert_eq!(run::<CanonicalOutcome>(&runner, &calls).expect("batch"), expected);
    let text = |s: &str| Value::String(s.into());
    let malformed = [
        vec![text("__limits"), text("1"), text("2")],
        vec![text("__limits"), text("x"), text("2"), text("3"), text("count"), text("1")],
        vec![text("__limits"), text("1"), text("2"), text("3")],
    ]
    .map(Value::Array);
    for row in run::<CanonicalOutcome>(&runner, &malformed).expect("malformed") {
        assert!(matches!(row, CanonicalOutcome::Error { .. }), "{row:?}");
    }
    let bare = request(&core, tests[0]).expect("bare");
    assert_eq!(
        run::<CanonicalOutcome>(&runner, &[bare]).expect("bare call"),
        [finished],
        "a bare call uses the default limits"
    );

    let rows = evaluate_native_coverage_with_limits(&core, &tests, &BTreeMap::new(), &limits)
        .expect("coverage runner")
        .expect("coverage");
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
    for (i, (outcome, coverage)) in rows.into_iter().enumerate() {
        assert_eq!(outcome, expected[i]);
        let core_eval = crate::lang::core_eval::eval_test_with_schema_and_limits(
            &core,
            tests[i],
            &schema,
            &BTreeMap::new(),
            limits[i],
        );
        assert_eq!(coverage, core_eval.1, "case {i}");
    }
    assert!(
        evaluate_native_coverage_with_limits(&core, &tests, &BTreeMap::new(), &limits[..1])
            .is_err()
    );

    let mutant = elaborate_spec(&src.replace("{ 0 }", "{ 7 }")).expect("mutant");
    let schemata = MutantSchemata::build(&core, &[&mutant])
        .expect("build")
        .expect("compatible");
    let id = schemata.id(0).expect("id");
    assert_eq!(
        schemata
            .batch(&core, &[(id, tests[0], limits[0]), (id, tests[0], limits[1])])
            .expect("schemata"),
        [
            incomplete("call-fuel-exhausted"),
            CanonicalOutcome::Finished {
                value: "int(7)".into()
            }
        ]
    );
}

#[test]
fn legs_without_dynamic_limits_fail_closed() {
    use crate::lang::compare::{UNSUPPORTED_LIMITS_REASON, leg_supports_limits};
    let default = NormativeLimits::DEFAULT;
    let changed = [
        NormativeLimits {
            call_depth: 16,
            ..default
        },
        NormativeLimits {
            machine_steps: 5,
            ..default
        },
        NormativeLimits {
            call_fuel: 50,
            ..default
        },
    ];
    let raised = NormativeLimits {
        call_fuel: 500_000,
        ..default
    };
    for leg in [CompareLeg::Lean, CompareLeg::Symbolic, CompareLeg::KoreLean] {
        assert!(leg_supports_limits(leg, default) && leg_supports_limits(leg, raised));
        assert!(changed.iter().all(|&l| !leg_supports_limits(leg, l)));
    }
    let core = elaborate_spec("fn one() -> Int { 1 } test a { one() } test b { one() }")
        .expect("spec");
    let tests: Vec<_> = core.tests.iter().collect();
    let batch = |limits: &[NormativeLimits]| {
        crate::lang::compare::evaluate_batch_with_limits(
            CompareLeg::Symbolic,
            &core,
            &tests,
            &BTreeMap::new(),
            std::time::Duration::from_secs(60),
            limits,
        )
    };
    assert_eq!(
        batch(&[changed[0], raised]),
        [
            incomplete(UNSUPPORTED_LIMITS_REASON),
            CanonicalOutcome::Finished {
                value: "int(1)".into()
            }
        ]
    );
    assert!(
        batch(&[default])
            .iter()
            .all(|row| matches!(row, CanonicalOutcome::Error { .. })),
        "a length mismatch is an error on every row"
    );
}

const ISOLATION_SPEC: &str = "
    fn echo(n: Int) -> Int { n }
    fn boom(n: Int) -> Int { n }
    partial fn deep(n: Int) -> Int { if n == 0 { 0 } else { 1 + deep(n - 1) } }
    partial fn spin(n: Int) -> Int { spin(n + 1) }
    test t1 { echo(1) } test t2 { echo(2) } test t3 { boom(3) } test t4 { echo(4) }
    test t5 { echo(5) } test t6 { spin(6) } test t7 { echo(7) } test t8 { echo(8) }
    test t9 { echo(9) } test t10 { echo(10) } test overflow { deep(100000000) }
";

/// A runner whose `boom` calls panic outside generated code.
fn isolation_runner(core: &CoreProgram, dir: &Path) -> PathBuf {
    let driver = driver_source(
        core,
        r#"
fn response(call: &Arg) -> String {
    if let Arg::Array(items) = call
        && matches!(items.get(4), Some(Arg::Text(name)) if name == "boom")
    {
        panic!("boom was called");
    }
    evaluate(call)
}
"#,
    );
    compile(dir, &emit_runner_lib(core), &driver).expect("compile");
    dir.join("runner")
}

const UNBOUNDED: NormativeLimits = NormativeLimits {
    call_fuel: u64::MAX,
    call_depth: 1 << 40,
    ..NormativeLimits::DEFAULT
};

fn error_message(outcome: &CanonicalOutcome) -> &str {
    match outcome {
        CanonicalOutcome::Error { message } => message,
        other => panic!("expected an error: {other:?}"),
    }
}

#[test]
fn a_panic_and_an_endless_loop_fail_only_their_own_cases() {
    let core = elaborate_spec(ISOLATION_SPEC).expect("spec");
    let root = scratch();
    let runner = isolation_runner(&core, root.path());
    let tests: Vec<_> = core.tests.iter().collect();
    let calls = limited_requests(&core, &tests, &vec![UNBOUNDED; tests.len()]).expect("calls");
    let pool = Pool::with_timeout(std::time::Duration::from_secs(3));

    let rows: Vec<CanonicalOutcome> = pool.run(&runner, &calls[..10], None).expect("batch");
    assert_eq!(rows.len(), 10);
    for (i, row) in rows.iter().enumerate() {
        match i + 1 {
            3 => {
                let message = error_message(row);
                assert!(message.contains("crashed"), "{message}");
                assert!(message.contains("boom was called"), "{message}");
            }
            6 => assert!(error_message(row).contains("timed out"), "{row:?}"),
            n => assert_eq!(*row, finished(&format!("int({n})"))),
        }
    }

    let overflow: Vec<CanonicalOutcome> = pool
        .run(&runner, &[calls[10].clone(), calls[0].clone()], None)
        .expect("overflow batch");
    assert!(error_message(&overflow[0]).contains("crashed"), "{overflow:?}");
    assert_eq!(overflow[1], finished("int(1)"));
}

#[test]
fn one_worker_process_serves_consecutive_batches_and_is_replaced_after_a_crash() {
    let core = elaborate_spec(ISOLATION_SPEC).expect("spec");
    let root = scratch();
    let runner = isolation_runner(&core, root.path());
    let tests: Vec<_> = core.tests.iter().collect();
    let calls = limited_requests(&core, &tests, &defaults(tests.len())).expect("calls");
    let pool = Pool::default();
    let one = |i: usize| -> CanonicalOutcome {
        pool.run(&runner, std::slice::from_ref(&calls[i]), None)
            .expect("one case")
            .remove(0)
    };
    assert_eq!(one(0), finished("int(1)"));
    let first = pool.idle_ids();
    assert_eq!(first.len(), 1);
    assert_eq!(one(1), finished("int(2)"));
    assert_eq!(pool.idle_ids(), first);
    assert!(error_message(&one(2)).contains("crashed"));
    assert!(pool.idle_ids().is_empty());
    assert_eq!(one(3), finished("int(4)"));
    assert_ne!(pool.idle_ids(), first);

    let missing: Result<Vec<CanonicalOutcome>, _> =
        Pool::default().run(&root.path().join("absent"), &calls[..1], None);
    assert!(missing.is_err());
}

const VALUES_SPEC: &str = r#"
    struct Point { y: I64, x: U8 }
    struct Wrap<T> { type: T, items: Map<T, Bool> }
    enum Tree { Leaf, Node(Tree, Int, Tree), Tagged { name: Str, at: Point } }
    machine Door {
        states { Shut, Open(U8), Held { by: Str, n: U16 }, terminal Gone }
        tapes { count: U64, log: List<Str> }
        rule leave: Shut -> Gone { count: n => n + 1 }
    }
    fn tree(t: Tree) -> Tree { t }
    fn wrap(w: Wrap<Str>) -> Wrap<Str> { w }
    fn map(m: Map<Point, List<Int>>) -> Map<Point, List<Int>> { m }
    fn set(s: Set<(U8, Bool)>) -> Set<(U8, Bool)> { s }
    fn bytes(b: Bytes) -> Bytes { b }
    fn f32s(x: F32) -> F32 { x }
    fn f64s(x: F64) -> F64 { x }
    fn wide(x: U256) -> U256 { x }
    fn result(r: Result<Option<Unit>, Str>) -> Result<Option<Unit>, Str> { r }
    test leaf { tree(Tree::Leaf) }
    test node { tree(Tree::Node(Tree::Leaf, 123456789012345678901234567890123456789012, Tree::Leaf)) }
    test tagged { tree(Tree::Tagged { name: "λ\n", at: new Point { x: 3, y: -4 } }) }
    test generic { wrap(new Wrap { type: "k", items: Map::insert(Map::empty(), "v", true) }) }
    test map { map(Map::insert(Map::insert(Map::empty(), new Point { x: 2, y: 1 }, [1, 2]), new Point { x: 1, y: 2 }, [])) }
    test set { set(Set::insert(Set::insert(Set::empty(), (2, true)), (1, false))) }
    test bytes { bytes(Bytes::from_list([0, 255, 16])) }
    test nan32 { f32s(F32::from_bits(4290772993)) }
    test nan64 { f64s(F64::from_bits(9221120237041090561)) }
    test negative_zero { f64s(F64::from_bits(9223372036854775808)) }
    test float { f32s(1.5f32) }
    test wide { wide(115792089237316195423570985008687907853269984665640564039457584007913129639935) }
    test ok { result(Result::Ok(Option::Some(()))) }
    test err { result(Result::Err("no")) }
"#;

#[test]
fn every_data_shape_round_trips_through_the_worker() {
    let core = elaborate_spec(VALUES_SPEC).expect("spec");
    for test in &core.tests {
        assert!(supports_native_request(&core, test), "{}", test.name);
    }
    let rows = native_parity(&core);
    let nan = |name: &str| {
        let i = core.tests.iter().position(|t| t.name == name).expect(name);
        rows[i].0.clone()
    };
    assert_eq!(nan("nan32"), finished("f32(0x7fc00000)"));
    assert_eq!(nan("nan64"), finished("f64(0x7ff8000000000000)"));
    assert_eq!(nan("negative_zero"), finished("f64(0x8000000000000000)"));

    let computed = elaborate_spec(
        "fn id(x: Int) -> Int { x } fn len(b: Bytes) -> U64 { Bytes::len(b) }
         test a { id(id(1)) } test b { len(Bytes::zeros(3)) }",
    )
    .expect("computed arguments");
    for test in &computed.tests {
        assert!(!supports_native_request(&computed, test), "{}", test.name);
    }
}

#[test]
fn machine_states_tapes_and_steps_decode_exactly() {
    use crate::lang::core_ir::{IntWidth, TypeExpr};
    use crate::lang::val::Val;

    let core = elaborate_spec(VALUES_SPEC).expect("spec");
    let named = |name: &str| TypeExpr::Named(name.into(), Vec::new());
    let mut decoders = codec::DataTypes::default();
    assert!(decoders.add(&core, &named("Door__Step")));
    assert!(!decoders.add(&core, &TypeExpr::Trace(Box::new(named("Door")))));
    assert!(!decoders.add(&core, &named("Absent")));
    let response = "
fn response(call: &Arg) -> String {
    use spec::KayoCanon;
    let Arg::Array(items) = call else { return INVALID.into() };
    let [Arg::Text(kind), value] = items.as_slice() else { return INVALID.into() };
    let canon = match kind.as_str() {
        \"state\" => spec::DoorState::decode(value).map(|v| v.kayo_canon()),
        \"tapes\" => spec::DoorTapes::decode(value).map(|v| v.kayo_canon()),
        \"step\" => spec::DoorStep::decode(value).map(|v| v.kayo_canon()),
        _ => None,
    };
    canon.map_or(INVALID.into(), |v| format!(\"{{\\\"kind\\\":\\\"finished\\\",\\\"value\\\":{}}}\", quote(&v)))
}
";
    let mut driver = driver_source(&core, response);
    decoders.emit(&core, &mut driver);
    let root = scratch();
    compile(root.path(), &emit_runner_lib(&core), &driver).expect("compile");

    let int = |w, n| Val::Int(w, n);
    let str = |s: &str| Val::Str(s.into());
    let state = |name: &str, args| Val::Ctor("Door".into(), name.into(), args);
    let held = Val::CtorStruct(
        "Door".into(),
        "Held".into(),
        BTreeMap::from([("by".into(), str("me")), ("n".into(), int(IntWidth::U16, 9))]),
    );
    let tapes = BTreeMap::from([
        ("count".to_owned(), int(IntWidth::U64, i128::from(u64::MAX))),
        ("log".to_owned(), Val::List(vec![str("a"), str("")].into())),
    ]);
    let cases = [
        ("state", state("Shut", vec![])),
        ("state", state("Open", vec![int(IntWidth::U8, 7)])),
        ("state", held.clone()),
        ("tapes", Val::Struct("Tapes".into(), tapes.clone())),
        (
            "step",
            Val::Step {
                machine: "Door".into(),
                tapes,
                state: Box::new(held),
                event: Box::new(Val::None),
            },
        ),
    ];
    let mut calls: Vec<_> = cases
        .iter()
        .map(|(kind, v)| serde_json::json!([kind, codec::encode(v).expect("encodable")]))
        .collect();
    for wrong in [
        state("Open", vec![int(IntWidth::U16, 7)]),
        state("Open", vec![]),
        state("Absent", vec![]),
        Val::Ctor("Window".into(), "Shut".into(), vec![]),
    ] {
        calls.push(serde_json::json!(["state", codec::encode(&wrong).expect("encodable")]));
    }
    let rows = run::<CanonicalOutcome>(&root.path().join("runner"), &calls).expect("run");
    for ((_, value), row) in cases.iter().zip(&rows) {
        let canon = crate::lang::compare::canonicalize_val_for(value, Some(&core));
        assert_eq!(*row, finished(&canon));
    }
    for row in &rows[cases.len()..] {
        assert!(matches!(row, CanonicalOutcome::Error { .. }), "{row:?}");
    }
}

#[test]
fn values_nested_beyond_the_worker_limit_are_not_sent() {
    use crate::lang::val::Val;
    let nested = |depth: usize| (0..depth).fold(Val::None, |v, _| Val::Some(Box::new(v)));
    assert!(codec::encode(&nested(1023)).is_some());
    assert!(codec::encode(&nested(1024)).is_none());
}

#[test]
fn unrelated_data_dependent_grammars_keep_native_coverage() {
    let core = elaborate_spec(
        r"
        enum Pkt { Raw(Bytes) }
        grammar Wire: Bytes <-> Pkt {
            Pkt { bs:Bytes::take(2) <-> Pkt::Raw(bs); }
        }
        fn double(n: Int) -> Int { twice(n) }
        fn twice(n: Int) -> Int { n + n }
        fn decode(b: Bytes) -> Option<Pkt> { Wire_parse_bytes(b) }
        test a { double(21) }
        test b { decode(Bytes::from_list([1, 2])) }
    ",
    )
    .expect("spec");
    assert!(core.grammars.iter().any(beyond_tier_a));
    let [a, b] = [&core.tests[0], &core.tests[1]];
    assert!(supports_native_request(&core, a));
    assert!(!supports_native_request(&core, b));
    let hooks = BTreeMap::new();
    let rows = evaluate_native_coverage(&core, &[a], &hooks)
        .expect("runner")
        .expect("coverage without the grammar");
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
    assert_eq!(
        rows,
        [(
            finished("int(42)"),
            crate::lang::core_eval::eval_test_with_shared_schema(&core, a, &schema, &hooks).1
        )]
    );
    assert!(evaluate_native_coverage(&core, &[a, b], &hooks).expect("fallback").is_none());
}

const SENSOR_SPEC: &str = "effect Sensor { fn read(n: Int) -> Int; fn broken(n: Int) -> Int; }
    fn sample(n: Int) -> Int { if n > 0 { Sensor::read(n) * 2 } else { Sensor::broken(n) } }
    test good { sample(1) }
    test bad { sample(-1) }";

#[test]
fn a_hook_without_a_runtime_refuses_only_its_case() {
    let core = elaborate_spec(SENSOR_SPEC).expect("spec");
    let tests: Vec<_> = core.tests.iter().collect();
    let rows = evaluate_native_coverage(&core, &tests, &BTreeMap::new())
        .expect("runner")
        .expect("coverage without runtimes");
    assert_eq!(rows.len(), 2);
    for (outcome, _) in rows {
        assert!(matches!(outcome, CanonicalOutcome::Refused { code, .. } if code == "hook-unbound"));
    }
}

#[cfg(feature = "wasm-hooks")]
/// Core-module guest: entry 0 answers `Int(42)` and every other entry an invalid response.
fn sensor_guest() -> Vec<u8> {
    let sections: [(u8, &[u8]); 7] = [
        (1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e]),
        (3, &[2, 0, 1]),
        (5, &[1, 0, 1]),
        (6, &[1, 0x7f, 1, 0x41, 0x80, 0x08, 0x0b]),
        (7, b"\x03\x06memory\x02\x00\x0akayo_alloc\x00\x00\x0ekayo_hook_call\x00\x01"),
        // kayo_alloc bumps global 0; kayo_hook_call returns `64 << 32 | (1 + 8 * (entry == 0))`.
        (
            10,
            &[
                2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b,
                17, 0, 0x42, 0x81, 0x80, 0x80, 0x80, 0x80, 0x08, 0x20, 0, 0x45, 0xad, 0x42, 8,
                0x7e, 0x7c, 0x0b,
            ],
        ),
        (11, &[1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2']),
    ];
    let mut wasm = b"\0asm\x01\0\0\0".to_vec();
    for (id, body) in sections {
        wasm.push(id);
        wasm.push(u8::try_from(body.len()).expect("short section"));
        wasm.extend(body);
    }
    wasm
}

#[cfg(feature = "wasm-hooks")]
#[test]
fn wasm_hooks_keep_native_coverage_and_core_eval_refusals() {
    let core = elaborate_spec(SENSOR_SPEC).expect("spec");
    let runtime = kayo_hooks::WasmHookRuntime::from_wasm_bytes(
        &sensor_guest(),
        kayo_hooks::GuestPoolConfig::default(),
    )
    .expect("wasm guest");
    let hooks = BTreeMap::from([("Sensor".to_owned(), std::sync::Arc::new(runtime))]);
    let tests: Vec<_> = core.tests.iter().collect();
    let rows = evaluate_native_coverage(&core, &tests, &hooks)
        .expect("runner")
        .expect("coverage with hooks");
    assert_eq!(
        rows.iter().map(|(o, _)| o.clone()).collect::<Vec<_>>(),
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks)
    );
    assert_eq!(rows[0].0, finished("int(84)"));
    assert_eq!(
        rows[1].0,
        CanonicalOutcome::Refused {
            code: "wasm-hook-bad-abi".into(),
            phase: RefusalPhase::Runtime
        }
    );
    let schema = std::sync::Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
    for (test, (_, coverage)) in tests.iter().zip(&rows) {
        let expected =
            crate::lang::core_eval::eval_test_with_shared_schema(&core, test, &schema, &hooks).1;
        assert_eq!(*coverage, expected, "{}", test.name);
    }
}

#[test]
fn eviction_removes_least_recently_used_entries_outside_the_grace_period() {
    let root = tempfile::tempdir().expect("root");
    let now = SystemTime::now();
    let publish = |key: &str, age: u64| {
        cached_locked(root.path(), key, |dir| {
            fs::write(dir.join("runner"), [0; 100]).map_err(|e| e.to_string())
        })
        .expect("publish");
        fs::File::options()
            .append(true)
            .open(lock_path(root.path(), key))
            .and_then(|f| f.set_modified(now - Duration::from_secs(age)))
            .expect("age");
    };
    publish("old", 9000);
    publish("reused", 8000);
    publish("stale", 7000);
    publish("recent", 10);
    fs::write(root.path().join("note.txt"), "kept").expect("note");
    cached_locked(root.path(), "reused", |_| panic!("hit must not build")).expect("hit");
    let grace = Duration::from_secs(3600);
    let present = || {
        ["old", "reused", "stale", "recent"].map(|key| root.path().join(key).join("runner").is_file())
    };
    evict(root.path(), 400, grace).expect("within bound");
    assert_eq!(present(), [true; 4]);
    evict(root.path(), 300, grace).expect("one over");
    assert_eq!(present(), [false, true, true, true]);
    assert!(!lock_path(root.path(), "old").exists());
    evict(root.path(), 0, grace).expect("all over");
    assert_eq!(present(), [false, true, false, true], "recent use is protected");
    assert!(root.path().join("note.txt").is_file());
}

/// Results of every test in `src`, after checking that Native and Core agree.
#[track_caller]
fn agreed(src: &str) -> Vec<CanonicalOutcome> {
    let core = elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let tests: Vec<_> = core.tests.iter().collect();
    let [expected, native] = [CompareLeg::CoreEval, CompareLeg::Native]
        .map(|leg| evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &BTreeMap::new()));
    assert_eq!(native, expected);
    native
}

const CELL: &str = "machine Cell<const N: Nat> {
    tapes { n: U8 }
    rule step() { n: x => x + 1 } where { requires x < 3; }
}
";

#[test]
fn stored_generic_machine_instances_run_natively() {
    let src = format!(
        "{CELL}
test by_let {{ let c = Cell::<4>::init({{ n: 1 }}); c.last.tapes.n }}
test in_tuple {{ let p = (Cell::<4>::init({{ n: 1 }}), 2); p.0.last.tapes.n }}
test in_list {{ match [Cell::<4>::init({{ n: 1 }})] {{ [c] => c.last.tapes.n, _ => 0 }} }}
test in_option {{
    match Option::Some(Cell::<4>::init({{ n: 1 }})) {{ Option::Some(c) => c.last.tapes.n, Option::None => 0 }}
}}
test by_if {{
    let c = if 1 == 1 {{ Cell::<4>::init({{ n: 1 }}) }} else {{ Cell::<4>::init({{ n: 2 }}) }};
    c.last.tapes.n
}}
test two_instances {{
    let p = (Cell::<4>::init({{ n: 1 }}), Cell::<5>::init({{ n: 1 }}));
    p.0.last.tapes.n + p.1.last.tapes.n - 1
}}
"
    );
    assert_eq!(agreed(&src), vec![finished("int(1)"); 6]);
}

#[test]
fn generic_machine_tapes_states_and_laws_run_natively() {
    let src = "
machine G<T> { tapes { v: T, n: U8 } rule step() { n: x => x + 1 } where { requires x < 3; } }
machine S<T> {
    tapes { n: U8, v: T }
    states { Idle, terminal Busy(T) }
    rule go: Idle -> Busy(x) { n: k => k + 1, v: x => x }
}
law same: forall [s, t] in G::steps. s.tapes.v == t.tapes.v;
test tape { G::<U8>::init({ v: 3, n: 0 }).last.tapes.v + 100 }
test payload { match S::<U8>::run({ n: 0, v: 5 }).last.state { S::Busy(x) => x, _ => 0 } }
test law_u8 { same(G::<U8>::run({ v: 3, n: 0 })) }
test law_bool { same(G::<Bool>::run({ v: true, n: 0 })) }
";
    let expected = ["int(103)", "int(5)", "bool(true)", "bool(true)"].map(finished);
    assert_eq!(agreed(src), expected);
}

#[test]
fn generic_sub_machines_run_natively() {
    let src = format!(
        "{CELL}
machine C<T> {{
    tapes {{ n: U8, v: T, c: Cell<4> }}
    rule bump() -> U8 {{ n: x => {{ let y: Option<T> = Option::None; x + 1 }} }} where {{ x }}
}}
machine P {{
    tapes {{ m: C<Bool>, k: U8 }}
    rule go {{ m: m0 => m1, k: x => x + r }} where {{ requires x < 2; let (m1, r) = m0.bump(); }}
}}
test t {{
    let m = P::run({{
        m: C::<Bool>::init({{ n: 1, v: true, c: Cell::<4>::init({{ n: 7 }}) }}),
        k: 0,
    }}).last.tapes;
    (m.k, m.m.c.n)
}}
"
    );
    assert_eq!(agreed(&src), [finished("tuple(int(3), int(7))")]);
}

#[test]
fn explicit_fold_element_type_runs_natively() {
    let src = "test t { List::<U8>::fold([1, 2], 0, |a, x| a + x) }";
    assert_eq!(agreed(src), [finished("int(3)")]);
}

#[test]
fn returned_generic_machine_values_print_their_source_name() {
    let light = "machine L<const N: Nat> {
    tapes { n: U8 }
    states { Off, On(U8), terminal Done { v: U8 } }
    rule on: Off -> On(x) { n: x => x }
    rule done: On(y) -> Done { v: y } { n: x => x }
}
";
    let tests = "
test trace { Cell::<4>::init({ n: 1 }) }
test run { Cell::<4>::run({ n: 1 }) }
test step { Cell::<4>::init({ n: 1 }).last }
test in_list { [Cell::<4>::init({ n: 1 })] }
test in_option { Option::Some(Cell::<4>::init({ n: 1 })) }
test in_tuple { (Cell::<4>::init({ n: 1 }), Cell::<5>::init({ n: 2 })) }
test by_if { if 1 == 1 { Cell::<4>::init({ n: 1 }) } else { Cell::<4>::init({ n: 2 }) } }
test unit_state { L::<4>::init({ n: 1 }).last.state }
test state { L::<4>::run({ n: 1 }).last.state }
test all_steps { L::<4>::run({ n: 1 }) }
";
    let generic = format!("{CELL}{light}{tests}");
    let plain = ["<const N: Nat>", "::<4>", "::<5>"]
        .iter()
        .fold(generic.clone(), |src, args| src.replace(args, ""));
    let rows = agreed(&generic);
    assert_eq!(rows, agreed(&plain));
    assert_eq!(rows[7], finished("ctor(L::Off)"));
    assert!(rows.iter().all(|r| matches!(r, CanonicalOutcome::Finished { .. })), "{rows:?}");
}

#[test]
fn states_of_a_generic_sub_machine_match_natively() {
    let src = "machine L<const N: Nat> {
    tapes { n: U8 }
    states { Off, On }
    rule on(): Off -> On { n: x => x + 1 }
}
machine P {
    tapes { m: L<4>, ms: Map<U8, L<4>>, k: U8 }
    rule go {
        m: c => match (c) { L::Off => c.on(), L::On => c },
        ms: xs => ys,
        k: x => x + 1
    } where { requires x < 2; requires c is L::Off || x == 1;
        let (ys, _) = Map::map_step(xs, |i, e| match (e) { L::Off => (e.on(), 1), L::On => (e, 2) });
    }
}
test t {
    let s = P::run({
        m: L::<4>::init({ n: 7 }),
        ms: Map::insert(Map::empty(), 1, L::<4>::init({ n: 3 })),
        k: 0,
    }).last.tapes;
    (s.m.n, s.k, match Map::get(s.ms, 1) { Option::Some(e) => e.n, Option::None => 0 })
}
";
    assert_eq!(agreed(src), [finished("tuple(int(8), tuple(int(2), int(4)))")]);
}

/// Outcomes of every test of `src`, equal on `CoreEval`, Native and Symbolic.
fn three_legs(src: &str) -> Vec<CanonicalOutcome> {
    let core = elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let tests: Vec<_> = core.tests.iter().collect();
    let run = |leg| evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &BTreeMap::new());
    let rows = run(CompareLeg::CoreEval);
    assert_eq!(run(CompareLeg::Native), rows, "{src}");
    assert_eq!(run(CompareLeg::Symbolic), rows, "{src}");
    rows
}

fn int(n: i64) -> CanonicalOutcome {
    CanonicalOutcome::Finished {
        value: format!("int({n})"),
    }
}

fn runtime_refusal(code: &str) -> CanonicalOutcome {
    CanonicalOutcome::Refused {
        code: code.to_owned(),
        phase: RefusalPhase::Runtime,
    }
}

#[test]
fn a_specialized_callee_does_not_split_the_measure_of_its_caller() {
    let source = |callee: &str, call: &str| {
        format!(
            "{callee}
             #[decreases(m)] fn f<A, B>(a: A, b: B, k: Int, m: Int) -> Int {{
               if k <= 0 {{ {call} }} else {{ f::<B, A>(b, a, k - 1, m) }} }}
             #[decreases(m)] fn nested<A, B>(a: A, b: B, k: Int, m: Int) -> Int {{
               if k <= 0 {{ {call} }} else {{ 0 + nested::<B, A>(b, a, k - 1, m) }} }}
             #[decreases(m)] fn down<A, B>(a: A, b: B, m: Int) -> Int {{
               if m <= 0 {{ {call} }} else {{ 0 + down::<B, A>(b, a, m - 1) }} }}
             test tail {{ f::<Int, Bool>(1, true, 1, 5) }}
             test nested {{ nested::<Int, Bool>(1, true, 1, 5) }}
             test down {{ down::<Int, Bool>(1, true, 3) }}"
        )
    };
    let stuck = runtime_refusal("decreases-not-decreasing");
    let want = [stuck.clone(), stuck, int(3)];
    assert_eq!(
        three_legs(&source(
            "fn g<T, const N: Nat>(x: T) -> Int { N }",
            "g::<A, 3>(a)"
        )),
        want
    );
    assert_eq!(
        three_legs(&source("fn g<T>(x: T) -> Int { 3 }", "g::<A>(a)")),
        want
    );
}

#[test]
fn an_out_of_range_const_argument_refuses_only_where_it_runs() {
    let refused = runtime_refusal("const-nat-out-of-range");
    let prelude = "fn g<const N: Nat>() -> Int { N }
        fn h<const N: Nat>(x: Int) -> Int { x }
        fn fail(b: Bool) -> Int { if b { 1 / 0 } else { 1 } }
        struct W<const N: Nat> { b: Int }
        fn w<const N: Nat>() -> W<N> { new W { b: N } }
        test unrelated { 1 }\n";
    for body in [
        "if b { g::<N * 4611686018427387904>() } else { 7 }",
        "match b { true => g::<N * 4611686018427387904>(), false => 7 }",
        "if b && g::<N * 4611686018427387904>() == 0 { 1 } else { 7 }",
        "if b { h::<N * 4611686018427387904>(fail(false)) } else { 7 }",
        "if b { 1 + g::<N * 4611686018427387904>() } else { 7 }",
        "if b { match g::<N * 4611686018427387904>() { 0 => 1, _ => 2 } } else { 7 }",
        "if b { let x = g::<N * 4611686018427387904>(); x } else { 7 }",
        "if b { w::<N * 4611686018427387904>().b } else { 7 }",
        "if b { (g::<N * 4611686018427387904>(), 1).0 } else { 7 }",
    ] {
        let rows = three_legs(&format!(
            "{prelude}fn f<const N: Nat>(b: Bool) -> Int {{ {body} }}
             test skipped {{ f::<4>(false) }}
             test run {{ f::<4>(true) }}"
        ));
        assert_eq!(rows, [int(1), int(7), refused.clone()], "{body}");
    }
    for body in [
        "match N { 0 => g::<N * 4611686018427387904>(), _ => 7 }",
        "if N < 2 && g::<N * 4611686018427387904>() == 0 { 1 } else { 7 }",
    ] {
        let rows = three_legs(&format!(
            "{prelude}fn f<const N: Nat>() -> Int {{ {body} }} test t {{ f::<4>() }}"
        ));
        assert_eq!(rows, [int(1), int(7)], "{body}");
    }
    let rows = three_legs(&format!(
        "{prelude}fn f<const N: Nat>(b: Bool) -> Int {{ h::<N * 4611686018427387904>(fail(b)) }}
         test argument {{ f::<4>(true) }}"
    ));
    assert_eq!(
        rows[1],
        runtime_refusal("div-by-zero"),
        "arguments run first"
    );
}

#[test]
fn coverage_of_a_dropped_branch_has_the_sites_of_the_template() {
    let src = "fn g<const N: Nat>() -> Int { N }
         fn f<const N: Nat>(b: Bool) -> Int {
           if N < 2 { g::<N * 4611686018427387904>() } else { if b { 7 } else { 8 } } }
         test yes { f::<4>(true) }
         test no { f::<4>(false) }
         test low { f::<1>(false) }";
    let rows = three_legs(src);
    let covered = native_parity(&elaborate_spec(src).expect("elaborates"));
    assert_eq!(
        covered.into_iter().map(|(o, _)| o).collect::<Vec<_>>(),
        rows
    );
    assert_eq!(rows, [int(7), int(8), int(4_611_686_018_427_387_904)]);
}

#[test]
fn legal_names_do_not_meet_instance_names() {
    for (src, want) in [
        ("fn f<const A: Nat>() -> Int { A } fn f__8() -> Int { 77 } test t { f::<8>() * 100 + f__8() }", 877),
        ("fn f<const A: Nat>() -> Int { A } struct f__8 { x: Int } test t { f::<8>() + (new f__8 { x: 1 }).x }", 9),
        ("fn f<const A: Nat>() -> Int { A } query f__8() -> Int { 70 } test t { f::<8>() + f__8() }", 78),
        ("fn f<const A: Nat>() -> Int { A } const f__8: Int = 1; test t { f::<8>() + f__8 }", 9),
        ("machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } } fn M__4() -> Int { 70 }
          test t { M::<4>::init({ n: 1 }).step().last.tapes.n + M__4() }", 75),
        ("machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } } struct M__4 { x: Int }
          test t { M::<4>::init({ n: 1 }).step().last.tapes.n + (new M__4 { x: 70 }).x }", 75),
        ("machine M<const N: Nat> { tapes { n: Int } rule step() { n: x => x + N } } fn M<const N: Nat>() -> Int { N }
          test t { M::<4>::init({ n: 1 }).step().last.tapes.n * 10 + M::<4>() }", 54),
    ] {
        assert_eq!(three_legs(src), [int(want)], "{src}");
        let core = elaborate_spec(src).expect("elaborates");
        let closed = crate::lang::backend::lean::lean_exec_program(&core).expect("closes");
        let lean = crate::lang::backend::Backend::emit(&crate::lang::backend::lean::LeanBackend, &closed);
        assert!(lean.is_ok(), "{src}: {:?}", lean.err());
    }
}

#[test]
fn a_program_without_a_closed_form_is_refused_with_its_code() {
    let core = elaborate_spec(
        "machine M<const N: Nat> { tapes { n: Int } } machine M__4 { tapes { n: Int } }
         test t { M::<4>::init({ n: 1 }).last.tapes.n } test u { 1 }",
    )
    .expect("elaborates");
    let want = CanonicalOutcome::Refused {
        code: "instantiate-name-collision".to_owned(),
        phase: RefusalPhase::Static,
    };
    let tests: Vec<_> = core.tests.iter().collect();
    for leg in [
        CompareLeg::CoreEval,
        CompareLeg::Native,
        CompareLeg::Symbolic,
    ] {
        let batch = evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &BTreeMap::new());
        assert_eq!(batch, [want.clone(), want.clone()], "{leg:?}");
        let single = crate::lang::compare::evaluate_core_leg(leg, &core);
        assert_eq!(single, want, "{leg:?}");
    }
}

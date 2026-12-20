use super::*;
use crate::lang::compare::evaluate_native_coverage;
use crate::lang::core_eval::eval_test_with_shared_schema;
use crate::lang::coverage::CoverageSchema;

fn parity(root: &Path, count: usize, supported: bool) {
    let (manifest, loaded) =
        prepare_kayo_flow(&root.join("hillclimb.toml"), None).expect("load corpus");
    let core = check_and_elaborate(&loaded.base_program).expect("elaborate spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let vectors: Vec<_> = loaded.vectors.iter().flat_map(|(_, vs)| vs).collect();
    assert_eq!(vectors.len(), count);
    let tests: Vec<_> = vectors
        .iter()
        .map(|v| resolve_vector_test(&loaded, &core, v).expect("resolve vector"))
        .collect();
    let refs: Vec<_> = tests.iter().collect();
    let rows = evaluate_native_coverage(&core, &refs, &loaded.wasm_hooks)
        .expect("coverage build and protocol");
    assert_eq!(rows.is_some(), supported);
    let fallback = (!supported).then(|| collect_flow_spec_coverage(&core, &loaded));
    let mut projections = BTreeMap::new();
    for (i, (v, t)) in vectors.iter().zip(&tests).enumerate() {
        let (outcome, expected) =
            eval_test_with_shared_schema(&core, t, &schema, &loaded.wasm_hooks);
        let actual = if let Some(rows) = &rows {
            let canonical = match outcome {
                crate::lang::core_eval::EvalOutcome::Finished(val) => CanonicalOutcome::Finished {
                    value: crate::lang::compare::canonicalize_val_for(&val, Some(&core)),
                },
                crate::lang::core_eval::EvalOutcome::Refused(reason) => CanonicalOutcome::Refused {
                    code: reason,
                    phase: RefusalPhase::Runtime,
                },
                crate::lang::core_eval::EvalOutcome::Incomplete { reason } => {
                    CanonicalOutcome::Incomplete { reason }
                }
            };
            assert_eq!(rows[i].0, canonical, "{}", v.id);
            &rows[i].1
        } else {
            &fallback.as_ref().expect("CoreEval fallback").per_case_rich[&v.id]
        };
        assert_eq!(*actual, expected, "{}", v.id);
        if let Some(p) = manifest.projection_for(v) {
            *projections.entry(p.name.as_str()).or_insert(0usize) += 1;
        }
    }
    if projections.len() > 1 {
        assert_eq!(
            projections,
            BTreeMap::from([
                ("result", 244),
                ("static-check", 244),
                ("modules-check", 50)
            ])
        );
    }
}

#[test]
fn native_coverage_full_corpora() {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(|| {
            let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics");
            parity(&root.join("kayo-lang-ir"), 96, true);
            parity(&root.join("kayo-lang"), 538, true);
        })
        .expect("spawn parity worker")
        .join()
        .expect("parity worker");
}

#[test]
fn native_coverage_scanner_and_data_dependent_fallback() {
    let Some(root) = std::env::var_os("KAYO_EXTERNAL_SEMANTICS_DIR") else {
        return;
    };
    parity(&Path::new(&root).join("mini-python"), 8, false);
    parity(&Path::new(&root).join("wire-and-ddg"), 9, false);
}

#[test]
fn mixed_batch_preserves_order_and_reuses_cached_witnesses() {
    let core = crate::lang::elaborate_spec(
        "fn inc(x: Int) -> Int { x + 1 }
         test a { inc(1) }
         test b { inc(2) + inc(3) }
         test c { inc(4) }",
    )
    .expect("mixed batch");
    let hooks = BTreeMap::new();
    let tests: Vec<_> = core.tests.iter().collect();
    let mut native = NativeCoverage::new();
    let outcomes = joint_native_batch(
        &core,
        &tests,
        &hooks,
        |idx| tests[idx].name.clone(),
        &mut native,
    )
    .expect("joint execution");
    assert_eq!(
        outcomes,
        evaluate_core_leg_batch_with_hooks(CompareLeg::CoreEval, &core, &tests, &hooks)
    );
    assert_eq!(native.len(), 2);
    assert!(!native.contains_key("b"));
    let cache = crate::lang::cache::MemoryCache::new();
    let tc = ToolchainId::dev();
    let cases: Vec<_> = tests
        .iter()
        .map(|&t| (t.name.as_str(), t.name.as_str(), t))
        .collect();
    let collect =
        |hits| collect_case_witnesses(&core, &cases, &hooks, Some(&cache), Some(&tc), hits);
    let cold = collect(native.clone());
    for (slot, count) in cold.iter().zip([1, 2, 1]) {
        assert_eq!(slot.as_ref().expect("witness").0.fn_hits["inc"], count);
    }
    // On a warm cache the persisted witnesses take priority over any new rows.
    native.get_mut("a").expect("a").1.fn_hits.clear();
    assert_eq!(cold, collect(native));
}

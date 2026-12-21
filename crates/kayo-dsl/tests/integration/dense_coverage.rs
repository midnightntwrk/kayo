//! Dense coverage site IDs (C8) and the dense postcard `RichCaseCoverage` payload (A10).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use kayo_dsl::lang::core_eval::eval_test_with_shared_schema;
use kayo_dsl::lang::coverage::{CoverageSchema, DenseCaseCoverage, RichCaseCoverage};
use kayo_dsl::lang::elaborate_spec;

const SPEC: &str = r"
fn sign(x: Int) -> Int {
    if x > 0 { 1 } else { if x < 0 { 0 - 1 } else { 0 } }
}
fn pick(o: Option<Int>) -> Int {
    match o {
        Option::Some(v) => sign(v),
        Option::None => 7,
    }
}
test t { pick(Option::Some(5)) + pick(Option::None) + sign(0 - 3) }
";

const MUTANT_ARM: &str = "Option::None => if sign(1) > 0 { 7 } else { 8 },";

fn eval_with(
    program: &kayo_dsl::lang::core_ir::CoreProgram,
    schema: &Arc<CoverageSchema>,
) -> RichCaseCoverage {
    eval_test_with_shared_schema(program, &program.tests[0], schema, &BTreeMap::new()).1
}

#[test]
fn site_numbering_keeps_obligation_ids() {
    let core = elaborate_spec(SPEC).expect("spec");
    let schema = CoverageSchema::from_program(&core);
    let ids: BTreeSet<&str> = schema
        .branches
        .iter()
        .map(|b| b.obligation_id.as_str())
        .collect();
    for want in [
        "fn_if::sign#0::then",
        "fn_if::sign#0::else",
        "fn_if::sign#1::then",
        "fn_if::sign#1::else",
    ] {
        assert!(ids.contains(want), "{want} missing from {ids:?}");
    }
    assert!(ids.iter().any(|id| id.starts_with("fn_arm::pick#0::0_")), "{ids:?}");
    assert_eq!(schema.sites.len(), 3);
    assert!(schema.matches_program(&core));
}

#[test]
fn cloned_program_with_base_schema_matches_fresh_schema() {
    let core = elaborate_spec(SPEC).expect("spec");
    let base = Arc::new(CoverageSchema::from_program(&core));
    let clone = core.try_reseal(|_| {}).expect("reseal");
    assert!(base.matches_program(&clone));
    let with_base = eval_with(&clone, &base);
    let fresh = eval_with(&clone, &Arc::new(CoverageSchema::from_program(&clone)));
    assert_eq!(with_base, fresh);
    assert_eq!(with_base, eval_with(&core, &base));
    for id in ["fn_if::sign#0::then", "fn_if::sign#0::else", "fn_if::sign#1::then"] {
        assert!(with_base.branch_hits.contains_key(id), "{id}: {:?}", with_base.branch_hits);
    }
}

#[test]
fn mutant_with_an_extra_if_takes_the_rebuild_path() {
    let core = elaborate_spec(SPEC).expect("spec");
    let base = Arc::new(CoverageSchema::from_program(&core));
    let mutant_src = SPEC.replace("Option::None => 7,", MUTANT_ARM);
    let mutant = elaborate_spec(&mutant_src).expect("mutant");
    assert!(!base.matches_program(&mutant));
    let with_base = eval_with(&mutant, &base);
    let fresh = eval_with(&mutant, &Arc::new(CoverageSchema::from_program(&mutant)));
    assert_eq!(with_base, fresh);
    assert!(with_base.branch_hits.contains_key("fn_if::pick#1::then"));
    let base_ids: BTreeSet<&str> = base
        .branches
        .iter()
        .map(|b| b.obligation_id.as_str())
        .collect();
    assert!(!base_ids.contains("fn_if::pick#1::then"));
}

#[test]
fn dense_coverage_roundtrip() {
    let core = elaborate_spec(SPEC).expect("spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let cov = eval_with(&core, &schema);
    assert!(!cov.branch_hits.is_empty());
    let dense = cov.to_dense(&schema);
    assert_eq!(dense.schema_digest, schema.dense_digest());
    let bytes = dense.to_postcard().expect("encode");
    let back = DenseCaseCoverage::from_postcard(&bytes).expect("decode");
    assert_eq!(back, dense);
    assert_eq!(RichCaseCoverage::from_dense(&back, &schema), Some(cov.clone()));

    let mut odd = cov;
    odd.fn_hits.insert("not_a_fn".to_owned(), 3);
    odd.fn_hits.insert("sign".to_owned(), 0);
    odd.grammar_label_hits.insert("grammar::G::lbl".to_owned(), 2);
    odd.call_edges_hit.insert("call_edge::x->y".to_owned());
    odd.pool_hits.insert("pool::M::size_0".to_owned());
    let dense = odd.to_dense(&schema);
    assert!(!dense.extra.is_empty());
    let back = DenseCaseCoverage::from_postcard(&dense.to_postcard().expect("encode"))
        .expect("decode");
    assert_eq!(RichCaseCoverage::from_dense(&back, &schema), Some(odd));
}

#[test]
fn dense_coverage_is_smaller_than_json() {
    let core = elaborate_spec(SPEC).expect("spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let cov = eval_with(&core, &schema);
    let dense = cov.to_dense(&schema).to_postcard().expect("encode");
    let json = serde_json::to_vec(&cov).expect("json");
    assert!(dense.len() < json.len(), "{} >= {}", dense.len(), json.len());
}

#[test]
fn dense_coverage_schema_mismatch_misses() {
    let core = elaborate_spec(SPEC).expect("spec");
    let schema = Arc::new(CoverageSchema::from_program(&core));
    let dense = eval_with(&core, &schema).to_dense(&schema);
    let other = elaborate_spec(&SPEC.replace("Option::None => 7,", MUTANT_ARM)).expect("other");
    let other_schema = CoverageSchema::from_program(&other);
    assert_ne!(other_schema.dense_digest(), schema.dense_digest());
    assert_eq!(RichCaseCoverage::from_dense(&dense, &other_schema), None);

    let mut truncated = dense.clone();
    truncated.counters.pop();
    assert_eq!(RichCaseCoverage::from_dense(&truncated, &schema), None);

    let mut unknown = dense;
    unknown.extra.push((99, "x".to_owned(), 1));
    assert_eq!(RichCaseCoverage::from_dense(&unknown, &schema), None);
}

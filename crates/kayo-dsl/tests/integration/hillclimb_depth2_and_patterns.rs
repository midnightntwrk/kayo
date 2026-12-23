//! Comprehensive meta-test suite pinning Invariants I-1..I-8, 2D formatter/grammar coverage,
//! depth-2 semantic coverage, unified waivers, and pattern matching.

use std::collections::{BTreeMap, BTreeSet};

use kayo_dsl::lang::audit::patterns::{
    FmtPatternSpec, FmtTokenMatcher, HubEdges, WaiverScope, WaiverSpec, WaiverStanding,
    build_obligation_leg_matrix, evaluate_query_obligation, find_obligation_leg_blind_spots,
    match_fmt_pattern_in_kayo_source, reconcile_waivers, reconcile_waivers_with_cases,
    uncovered_obligations_for_fuzzing, validate_fmt_pattern_for_program,
    validate_obligation_query_for_driver,
};
use kayo_dsl::lang::fmt::{FmtDirectiveKind, FmtTriviaShape};
use kayo_dsl::lang::audit::review::{CaseReviewInfo, CaseReviewStatus};
use kayo_dsl::lang::audit::{
    AuditOptions, AxisScore, CaseAuditEntry, LegCell, LegCellStatus,
    ObligationRow, ProofLawRow, ProofLeanRow, run_audit,
};
use kayo_dsl::lang::cache::{MemoryCache, ToolchainId};
use kayo_dsl::lang::compare::CompareLeg;
use kayo_dsl::lang::core_eval::{EvalOutcome, eval_program_with_rich_coverage};
use kayo_dsl::lang::core_hash::hub_interface_digest;
use kayo_dsl::lang::coverage::{CoverageConfig, CoverageSchema, FnBranchMode, RichCaseCoverage};
use kayo_dsl::lang::depset::{
    Fmt2dCacheEntry, eval_program_rich_coverage_cached, eval_test_rich_coverage_cached,
};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::prove::{
    RuleWindowProofStatus, check_rule_window_reachability, check_rule_window_reachability_cached,
    is_law_proved_for_waiver, is_law_proved_for_waiver_target, prove_core_laws_with_z3,
    z3_available,
};

fn agreeing_core_eval() -> BTreeMap<String, LegCell> {
    BTreeMap::from([(
        "core-eval".to_owned(),
        LegCell {
            status: LegCellStatus::Agree,
            output: Some("ok".to_owned()),
            detail: None,
        },
    )])
}

#[test]
fn invariant_1_zero_lies_four_bucket_accounting_auto_lapse_and_hub_waivers() {
    let spec = r"
fn helper_a(x: Int) -> Int { x + 1 }
fn helper_b(x: Int) -> Int { x + 2 }
fn hub(x: Int) -> Int {
    if x > 0 { helper_a(x) } else { helper_b(x) }
}
test t { hub(5) }
";
    let core = elaborate_spec(spec).expect("elaborate");
    let cfg = CoverageConfig {
        depth: 2,
        ..CoverageConfig::default()
    };
    let schema = CoverageSchema::from_program(&core);
    let universe = schema.obligations_for_config(&cfg);
    let (_, cov) = eval_program_with_rich_coverage(&core, &BTreeMap::new());
    let hits = cov.hit_obligation_ids();

    assert!(hits.contains("call_edge::hub->helper_a"));
    assert!(!hits.contains("call_edge::hub->helper_b"));

    // 1. Single-item waiver for uncovered edge -> goes into `waived` bucket without shrinking `total`.
    let w_ok = WaiverSpec {
        check: "obligation".to_owned(),
        scope: WaiverScope::Item,
        item: Some("call_edge::hub->helper_b".to_owned()),
        reason: "negative branch deferred".to_owned(),
        ..WaiverSpec::default()
    };
    let (waived, rows, fails) = reconcile_waivers(&core, &[w_ok], &universe, &hits, &[], &[]);
    assert!(fails.is_empty(), "unexpected waiver failure: {fails:?}");
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].standing, WaiverStanding::Text);
    assert!(!rows[0].auto_lapsed);
    assert!(waived.contains("call_edge::hub->helper_b"));

    let total = universe.len();
    let passed = universe.iter().filter(|id| hits.contains(*id)).count();
    let w_cnt = universe
        .iter()
        .filter(|id| !hits.contains(*id) && waived.contains(*id))
        .count();
    let uncov = total - passed - w_cnt;
    let ax = AxisScore::build("coverage", "d2", "Depth 2", false, passed, 0, w_cnt, uncov, "cov");
    assert_eq!(ax.passed + ax.failed + ax.waived + ax.uncovered, ax.total);
    assert_eq!(ax.total, universe.len());
    assert_eq!(ax.waived, 1);

    // 2. Auto-lapse: waiving an already-covered obligation MUST fail gate!
    let w_stale = WaiverSpec {
        check: "obligation".to_owned(),
        scope: WaiverScope::Item,
        item: Some("call_edge::hub->helper_a".to_owned()),
        reason: "stale waiver".to_owned(),
        ..WaiverSpec::default()
    };
    let (_, lapse_rows, lapse_fails) =
        reconcile_waivers(&core, &[w_stale], &universe, &hits, &[], &[]);
    assert!(lapse_rows[0].auto_lapsed);
    assert!(!lapse_fails.is_empty(), "auto-lapsed waiver must fail gate");

    // 3. Hub waiver with exact 1-hop digest succeeds and places uncovered hub edge into `waived`.
    let live_digest = hub_interface_digest(&core, "call_edges", "hub");
    let w_hub = WaiverSpec {
        check: "obligation".to_owned(),
        scope: WaiverScope::Hub,
        family: Some("call_edges".to_owned()),
        target: Some("hub".to_owned()),
        edges: HubEdges::Out,
        digest: Some(live_digest.clone()),
        reason: "hub edges checked via targeted queries".to_owned(),
        ..WaiverSpec::default()
    };
    let (hub_waived, hub_rows, hub_fails) =
        reconcile_waivers(&core, std::slice::from_ref(&w_hub), &universe, &hits, &[], &[]);
    assert!(hub_fails.is_empty(), "fresh hub waiver should pass: {hub_fails:?}");
    assert!(!hub_rows[0].stale_digest);
    assert!(hub_waived.contains("call_edge::hub->helper_b"));

    // 4. Editing a 1-hop neighbor (adding a new callee to `hub`) invalidates the pinned 1-hop digest!
    let spec_v2 = r"
fn helper_a(x: Int) -> Int { x + 1 }
fn helper_b(x: Int) -> Int { x + 2 }
fn helper_c(x: Int) -> Int { x + 3 }
fn hub(x: Int) -> Int {
    if x > 0 { helper_a(x) } else if x == 0 { helper_c(x) } else { helper_b(x) }
}
test t { hub(5) }
";
    let core_v2 = elaborate_spec(spec_v2).expect("elaborate v2");
    let digest_v2 = hub_interface_digest(&core_v2, "call_edges", "hub");
    assert_ne!(live_digest, digest_v2, "1-hop neighbor change must perturb hub digest");
    let schema_v2 = CoverageSchema::from_program(&core_v2);
    let universe_v2 = schema_v2.obligations_for_config(&cfg);
    let (_, stale_hub_rows, stale_hub_fails) =
        reconcile_waivers(&core_v2, &[w_hub], &universe_v2, &hits, &[], &[]);
    assert!(stale_hub_rows[0].stale_digest);
    assert!(!stale_hub_fails.is_empty(), "stale hub digest must fail gate");
}

#[test]
fn invariant_2_spec_only_universe_excludes_world2_declarations() {
    let base = r"
enum E { A(Int), B }
fn eval_e(e: E) -> Int {
    match e {
        E::A(n) => n + 1,
        E::B => 0,
    }
}
";
    let with_world2 = r"
enum E { A(Int), B }
fn eval_e(e: E) -> Int {
    match e {
        E::A(n) => n + 1,
        E::B => 0,
    }
}
law id_law: forall x: Int . x + 0 == x;
query q_probe(x: Int) -> Bool { eval_e(E::A(x)) > 0 }
test t1 { eval_e(E::A(1)) }
test t2 { eval_e(E::B) }
";
    let c1 = elaborate_spec(base).expect("base");
    let c2 = elaborate_spec(with_world2).expect("with_world2");
    let cfg = CoverageConfig {
        depth: 2,
        ..CoverageConfig::default()
    };
    let u1 = CoverageSchema::from_program(&c1).obligations_for_config(&cfg);
    let u2 = CoverageSchema::from_program(&c2).obligations_for_config(&cfg);
    assert_eq!(u1, u2, "World-2 laws/queries/tests must NOT alter the World-1 coverage universe");
}

#[test]
fn invariant_3_depth_monotonicity_frontier_only_and_forwarding_arm_filter() {
    let spec = r"
machine Lifecycle {
    states { Init, Mid, terminal Done }
    tapes { x: Int }
    rule step1: Init -> Mid { x: n => n + 1 }
    rule step2: Mid -> Done { x: n => n + 1 }
}
fn forward_demo(o: Option<Int>) -> Option<Int> {
    let v = o?;
    match v {
        0 => Option::Some(10),
        other => Option::Some(other),
    }
}
fn pure_id_arm(x: Int) -> Int {
    match x {
        0 => 1,
        other => other,
    }
}
";
    let core = elaborate_spec(spec).expect("elaborate");
    let schema = CoverageSchema::from_program(&core);

    let cfg1 = CoverageConfig {
        depth: 1,
        fn_branches: FnBranchMode::Advisory,
        ..CoverageConfig::default()
    };
    let cfg2 = CoverageConfig {
        depth: 2,
        fn_branches: FnBranchMode::Advisory,
        ..CoverageConfig::default()
    };
    let u1 = schema.obligations_for_config(&cfg1);
    let u2 = schema.obligations_for_config(&cfg2);
    assert!(u1.is_subset(&u2), "Invariant I-3: obligations(depth=1) must be subset of obligations(depth=2)");

    // Frontier-only typestate check: step1 -> step2 IS compatible (Mid == Mid),
    // but step2 -> step1 (Done != Init) and step1 -> step1 (Mid != Init) are excluded!
    assert!(u2.contains("rule_win::Lifecycle::step1->step2"));
    assert!(!u2.contains("rule_win::Lifecycle::step2->step1"));
    assert!(!u2.contains("rule_win::Lifecycle::step1->step1"));

    // Pure identity forwarding arm `other => other` in `pure_id_arm` must be excluded!
    let pure_id_arms: Vec<_> = schema
        .branches
        .iter()
        .filter(|b| b.fn_name == "pure_id_arm")
        .collect();
    assert_eq!(
        pure_id_arms.len(),
        1,
        "only non-forwarding arm `0 => 1` should be tracked, got {pure_id_arms:?}"
    );
}

#[test]
fn invariant_4_holds_only_credit_preserves_expected_refusals() {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-inv4-holds-credit-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");

    let spec = r#"
fn eval_src(s: Str) -> Int {
    if s == "ok" {
        ok_branch()
    } else if s == "refuse" {
        refuse_branch()
    } else {
        bad_branch()
    }
}
fn ok_branch() -> Int { 42 }
fn refuse_branch() -> Int { assert(false); 0 }
fn bad_branch() -> Int { 99 }
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/ok.txt"), "ok").expect("write ok");
    std::fs::write(tmp.join("cases/refuse.txt"), "refuse").expect("write refuse");
    std::fs::write(tmp.join("cases/bad.txt"), "bad").expect("write bad");

    let manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[[program]]
id = "case-ok"
file = "cases/ok.txt"
expect = "ok:int(42)"

[[program]]
id = "case-expected-refusal"
file = "cases/refuse.txt"
expect = "refused:assertion-failed"

[[program]]
id = "case-wrong-expect"
file = "cases/bad.txt"
expect = "ok:int(12345)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    let rich = report.coverage.rich.as_ref().expect("rich coverage present");

    assert!(
        rich.fn_hits.get("ok_branch").copied().unwrap_or(0) > 0,
        "Holds runtime case must receive coverage credit"
    );
    assert!(
        rich.fn_hits.get("refuse_branch").copied().unwrap_or(0) > 0,
        "Intentional expect=\"refused:*\" Holds case MUST retain coverage credit"
    );
    assert_eq!(
        rich.fn_hits.get("bad_branch").copied().unwrap_or(0),
        0,
        "DoesNotHold case MUST NOT receive coverage credit"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn invariant_5_deterministic_order_independent_coverage_merge() {
    let mut a = RichCaseCoverage::default();
    a.rule_fired.insert("M::r1".to_owned(), 2);
    a.rule_windows_hit.insert("rule_win::M::r1->r2".to_owned());
    let mut b = RichCaseCoverage::default();
    b.rule_fired.insert("M::r1".to_owned(), 3);
    b.rule_fired.insert("M::r2".to_owned(), 1);
    b.call_edges_hit.insert("call_edge::f->g".to_owned());
    let mut c = RichCaseCoverage::default();
    c.pool_hits.insert("pool::W::mixed_fate".to_owned());

    let mut m1 = RichCaseCoverage::default();
    m1.merge(&a);
    m1.merge(&b);
    m1.merge(&c);

    let mut m2 = RichCaseCoverage::default();
    m2.merge(&c);
    m2.merge(&a);
    m2.merge(&b);

    assert_eq!(m1, m2);
    assert_eq!(
        serde_json::to_string(&m1).expect("serialize m1"),
        serde_json::to_string(&m2).expect("serialize m2")
    );
}

#[test]
fn invariant_6_rollback_purity_and_per_invocation_rule_windows() {
    // 1. Rollback purity: `try_fail` matches state + tape, invokes effect `Io::ping`,
    //    then fails `where requires false;` -> MUST NOT record `fired`, `effect_edges`, or `rule_windows`!
    let rollback_spec = r"
effect Io {
    fn ping(n: Int) -> Int;
}
machine M[Io] {
    states { S0, terminal S1 }
    tapes { x: Int }
    rule try_fail: S0 -> S1 {
        x: n => n
    } where {
        let p = Io::ping(n);
        requires p == 999;
    }
    rule commit_ok: S0 -> S1 {
        x: n => n + 1
    } where {
        let p = Io::ping(n);
        requires p == 7;
    }
}
test t with { Io::ping(1) => 7 } {
    let tr = M::run({ x: 1 });
    tr.last.tapes.x
}
";
    let core = elaborate_spec(rollback_spec).expect("elaborate rollback");
    let (out, cov) = eval_program_with_rich_coverage(&core, &BTreeMap::new());
    assert!(matches!(out, EvalOutcome::Finished(_)));
    assert_eq!(cov.rule_matched.get("M::try_fail").copied().unwrap_or(0), 1);
    assert_eq!(
        cov.rule_fired.get("M::try_fail").copied().unwrap_or(0),
        0,
        "rolled-back rule must have 0 fired count"
    );
    assert!(
        !cov.effect_edges_hit.contains("effect_edge::M::try_fail->Io::ping"),
        "rolled-back rule must NOT flush tentative effect edges!"
    );
    assert_eq!(cov.rule_fired.get("M::commit_ok").copied().unwrap_or(0), 1);
    assert!(
        cov.effect_edges_hit
            .contains("effect_edge::M::commit_ok->Io::ping"),
        "committed rule MUST record its effect edge"
    );

    // 2. Per-invocation `rule_windows`: two independent `M::run`s must NOT stitch a fake cross-run window!
    let two_runs_spec = r"
machine Counter {
    states { Run, terminal Done }
    tapes { x: Int }
    rule r_a: Run -> Done { x: 1 => 10 }
    rule r_b: Run -> Done { x: 2 => 20 }
}
test t {
    let t1 = Counter::run({ x: 1 });
    let t2 = Counter::run({ x: 2 });
    t1.last.tapes.x + t2.last.tapes.x
}
";
    let core2 = elaborate_spec(two_runs_spec).expect("elaborate two_runs");
    let (_, cov2) = eval_program_with_rich_coverage(&core2, &BTreeMap::new());
    assert!(cov2.rule_fired.contains_key("Counter::r_a"));
    assert!(cov2.rule_fired.contains_key("Counter::r_b"));
    assert!(
        cov2.rule_windows_hit.is_empty(),
        "two separate M::run calls must NEVER synthesize a fake cross-run window: {:?}",
        cov2.rule_windows_hit
    );

    // 3. Single `M::run` executing r_a -> r_b DOES record `rule_win::Chain::r_a->r_b`.
    let chain_spec = r"
machine Chain {
    states { S0, S1, terminal Done }
    tapes { x: Int }
    rule r_a: S0 -> S1 { x: n => n + 1 }
    rule r_b: S1 -> Done { x: n => n * 2 }
}
test t { (Chain::run({ x: 3 })).last.tapes.x }
";
    let core3 = elaborate_spec(chain_spec).expect("elaborate chain");
    let (_, cov3) = eval_program_with_rich_coverage(&core3, &BTreeMap::new());
    assert!(cov3.rule_windows_hit.contains("rule_win::Chain::r_a->r_b"));
}

#[test]
fn invariant_7_world2_digest_isolation_and_stratified_cas() {
    let spec_v1 = r"
fn used(x: Int) -> Int { x + 1 }
fn unused(x: Int) -> Int { x + 100 }
test t { used(4) }
";
    let spec_v2 = r"
fn used(x: Int) -> Int { x + 1 }
fn unused(x: Int) -> Int { x + 999 }
test t { used(4) }
";
    let c1 = elaborate_spec(spec_v1).expect("c1");
    let c2 = elaborate_spec(spec_v2).expect("c2");
    let cache = MemoryCache::new();
    let tc = ToolchainId::ephemeral();

    let (w1, hit1) = eval_program_rich_coverage_cached(&c1, &cache, &tc, "case-1").expect("cas 1");
    assert!(!hit1);
    let (w2, hit2) = eval_program_rich_coverage_cached(&c2, &cache, &tc, "case-1").expect("cas 2");
    assert!(
        hit2,
        "Invariant I-7: editing untouched sibling fn must preserve CaseDepSet early cutoff HIT!"
    );
    assert_eq!(w1.coverage, w2.coverage);

    // Separate `fmt_policy_blake3` CAS: editing `format { ... }` invalidates Fmt2dCacheEntry
    // WITHOUT perturbing World-1 `semantic_digest`!
    let g_fmt_a = r#"
enum E { Pair(Str, Str) }
tokens L { #[skip] Ws = "[ \t\r\n]+", Id: Str = "[a-z]+" }
grammar G: L <-> E {
    Id(a) ":" Id(b) <-> E::Pair(a, b);
    format { tight_before ":"; }
}
"#;
    let g_fmt_b = r#"
enum E { Pair(Str, Str) }
tokens L { #[skip] Ws = "[ \t\r\n]+", Id: Str = "[a-z]+" }
grammar G: L <-> E {
    Id(a) ":" Id(b) <-> E::Pair(a, b);
    format { tight_around ":"; }
}
"#;
    let ga = elaborate_spec(g_fmt_a).expect("ga");
    let gb = elaborate_spec(g_fmt_b).expect("gb");
    assert_eq!(
        ga.semantic_digest, gb.semantic_digest,
        "format {{ ... }} edits must NOT perturb World-1 semantic_digest"
    );
    let pol_a = ga.grammars[0].fmt_policy_blake3();
    let pol_b = gb.grammars[0].fmt_policy_blake3();
    assert_ne!(pol_a, pol_b, "format {{ ... }} edits MUST change fmt_policy_blake3");

    let entry = Fmt2dCacheEntry {
        fmt_policy_blake3: pol_a.clone(),
        formatted_blake3: "abc".to_owned(),
        unchanged: true,
        prods_hit: BTreeSet::new(),
        directives_hit: BTreeSet::new(),
        trivia_shapes_hit: BTreeSet::new(),
        directive_trivia_hits: BTreeSet::new(),
        lr_conflicts_hit: BTreeSet::new(),
        merge_hazards_hit: BTreeSet::new(),
        token_term_pairs_hit: Vec::new(),
        has_lints: false,
        has_long_line_no_lint: false,
    };
    entry.store(&cache, &tc, "c1", "src_hash").expect("store fmt2d");
    assert!(
        Fmt2dCacheEntry::lookup(&cache, &tc, "c1", "src_hash", &pol_a)
            .expect("lookup a")
            .is_some()
    );
    assert!(
        Fmt2dCacheEntry::lookup(&cache, &tc, "c1", "src_hash", &pol_b)
            .expect("lookup b")
            .is_none(),
        "changing fmt_policy_blake3 must miss Fmt2dCacheEntry"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "covers standing lattice, scalar-tape projection, priority shadowing, and Emit bounds safety")]
fn invariant_8_proof_soundness_standing_and_z3_rule_window_pruning() {
    // 1. Standing = "proved" rejects unproved / PBT-only laws and ungrounded Steps laws,
    //    and accepts non-vacuous Z3 universal laws + zero-sorry Lean theorems.
    let law_spec = r"
machine M {
    states { Run }
    tapes { x: Int }
    rule inc: Run -> Run { x: n => n + 1 }
}
law univ_ok: forall x: Int . x + 0 == x;
law ind_step: forall [s1, s2] in M::steps . (s1.tapes.x >= 0) ==> (s2.tapes.x >= 0);
";
    let core = elaborate_spec(law_spec).expect("elaborate law_spec");
    let z3_rows = vec![
        ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: "univ_ok".to_owned(),
            discharge: None,
            status: "proved".to_owned(),
            detail: String::new(),
        },
        ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: "ind_step".to_owned(),
            discharge: None,
            status: "proved".to_owned(),
            detail: String::new(),
        },
    ];
    assert!(is_law_proved_for_waiver(&core, "univ_ok", &z3_rows, &[]));
    assert!(
        !is_law_proved_for_waiver(&core, "ind_step", &z3_rows, &[]),
        "Invariant I-8: ungrounded M::steps inductive law without proved base-case must NOT get standing=proved"
    );
    let lean_verified = vec![ProofLeanRow {
        case_id: "spec".to_owned(),
        theorem_name: "ind_step".to_owned(),
        domain: Vec::new(),
        kind: "law".to_owned(),
        status: "proved".to_owned(),
        zero_sorry: true,
    }];
    assert!(is_law_proved_for_waiver(
        &core,
        "ind_step",
        &z3_rows,
        &lean_verified
    ));

    // 2. Z3 depth-2 rule window pruning with scalar-tape frame projection + WhereClause::Emit ignore!
    let win_spec = r"
machine MixedMachine emits Int {
    states { Run }
    tapes { x: Int, log: List<Int> }
    rule set_pos: Run -> Run {
        x: n => 10
    } where {
        requires n < 0;
        emit 1;
    }
    rule need_neg: Run -> Run {
        x: n => n - 1
    } where {
        requires n < 0;
    }
}
";
    let core_win = elaborate_spec(win_spec).expect("elaborate mixed machine");
    if z3_available() {
        let (status, detail) =
            check_rule_window_reachability(&core_win, "MixedMachine", "set_pos", "need_neg");
        assert_eq!(
            status,
            RuleWindowProofStatus::Unreachable,
            "Z3 scalar-tape projection + Emit ignore should prove set_pos -> need_neg unreachable, got {status:?} ({detail})"
        );
    }

    // 3. Priority shadowing: earlier unconditional rule shadows `dead_after_shadow`.
    let shadow_spec = r"
machine Shadowed {
    states { Run }
    tapes { x: Int }
    rule catch_all: Run -> Run {
        x: n => n + 1
    } where { requires n >= 0; }
    rule dead_rule: Run -> Run {
        x: n => n + 2
    } where { requires n >= 5; }
}
";
    let core_shadow = elaborate_spec(shadow_spec).expect("elaborate shadow");
    if z3_available() {
        let (status, detail) =
            check_rule_window_reachability(&core_shadow, "Shadowed", "dead_rule", "catch_all");
        assert_eq!(
            status,
            RuleWindowProofStatus::Unreachable,
            "priority shadowing by catch_all should prove dead_rule -> catch_all unreachable, got {status:?} ({detail})"
        );
    }
    // 4. Red-team soundness check: overflowing fixed-width arithmetic inside `emit` MUST NEVER
    //    be falsely marked bounds-safe (skipping Emit is restricted to reachability/overlap queries).
    let emit_overflow_spec = r"
machine EmitOverflow emits U8 {
    states { Run }
    tapes { count: U8 }
    rule bump: Run -> Run {
        count: c => c
    } where {
        emit c + 1;
    }
}
";
    let core_emit_ov = elaborate_spec(emit_overflow_spec).expect("elaborate emit overflow");
    if z3_available() {
        let rep = prove_core_laws_with_z3(&core_emit_ov).expect("z3 bounds");
        assert_eq!(
            rep.bounds_safe, 0,
            "rule with overflowing `emit c + 1` on U8 must NEVER be falsely marked bounds_safe: {rep:?}"
        );
    }
}

#[test]
#[expect(clippy::too_many_lines, reason = "end-to-end check of fmt_pattern, query obligations, leg matrix, and fuzz feedback")]
fn fmt_patterns_query_obligations_leg_matrix_and_fuzz_feedback_hook() {
    // 1. Host-side `[[fmt_pattern]]` over `SyntaxArena` (zero new `.kayo` syntax!).
    let sample_kayo = r"
struct Pair {
    /* newline block comment */
    x: Int,
    y: Int,
}
fn f(n: Int) -> Int {
    let a = n + 1; // kayo-fmt: off
    let   b = a  +  2;
    // kayo-fmt: on
    b
}
";
    let pat_newline_block = FmtPatternSpec {
        id: "pat-newline-block".to_owned(),
        directive: Some(FmtDirectiveKind::Block),
        token: Some(FmtTokenMatcher {
            leading: vec![FmtTriviaShape::NewlineBlockComment],
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(sample_kayo, &pat_newline_block));

    let pat_trailing_off = FmtPatternSpec {
        id: "pat-trailing-off".to_owned(),
        token: Some(FmtTokenMatcher {
            text: Some(";".to_owned()),
            trailing: vec![FmtTriviaShape::FmtOffTrailing],
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(sample_kayo, &pat_trailing_off));

    // 2. Harness-bound World-2 `[[obligation]] query`: static driver validation + evaluation.
    let q_spec = r#"
machine M {
    states { Done }
    tapes { x: Int }
}
query always_ok() -> Bool { true }
query has_let(src: Str) -> Bool { Str::starts_with(src, "let ") }
query src_and_out(src: Str, out: Str) -> Bool { Str::starts_with(src, "let ") && out == "ok" }
query trace_only(tr: Trace<M>) -> Bool { tr.last.tapes.x == 0 }
"#;
    let q_core = elaborate_spec(q_spec).expect("elaborate query spec");

    assert!(validate_obligation_query_for_driver(&q_core, "always_ok", "source").is_ok());
    assert!(validate_obligation_query_for_driver(&q_core, "has_let", "source").is_ok());
    assert!(validate_obligation_query_for_driver(&q_core, "src_and_out", "source").is_ok());
    assert!(
        validate_obligation_query_for_driver(&q_core, "trace_only", "source").is_err(),
        "Trace<M> query must be statically rejected on outcome-only driver `source`"
    );
    assert!(
        validate_obligation_query_for_driver(&q_core, "trace_only", "kayo-tests").is_err(),
        "Trace<M> query must also be statically rejected until runtime Trace<M> binding is implemented"
    );

    let mk_case = |id: &str, src: &str, ok: bool, native_ok: bool| {
        let mut legs = BTreeMap::new();
        legs.insert(
            "core-eval".to_owned(),
            LegCell {
                status: if ok {
                    LegCellStatus::Agree
                } else {
                    LegCellStatus::Disagree
                },
                output: None,
                detail: None,
            },
        );
        legs.insert(
            "native".to_owned(),
            LegCell {
                status: if native_ok {
                    LegCellStatus::Agree
                } else {
                    LegCellStatus::NotRun
                },
                output: None,
                detail: None,
            },
        );
        CaseAuditEntry {
            id: id.to_owned(),
            path: format!("{id}.kayo"),
            group_key: "g".to_owned(),
            group_label: "g".to_owned(),
            description: String::new(),
            outcome_kind: "finished".to_owned(),
            outcome_summary: "ok".to_owned(),
            parity_ok: ok,
            legs,
            mutants_killed: Vec::new(),
            mutants_survived: Vec::new(),
            rule_hits: BTreeMap::new(),
            review: CaseReviewInfo {
                blake3: String::new(),
                short_hash: String::new(),
                status: CaseReviewStatus::New,
                approved_commit: None,
                reviewer: None,
                reason: None,
                added_lines: 0,
                removed_lines: 0,
                diff: None,
                outcome_drifted: false,
            },
            source: src.to_owned(),
        }
    };
    let cases = vec![
        mk_case("c1", "let x = 1;", true, true),
        mk_case("c2", "fn f() {}", true, false),
    ];

    // Existential corpus mode (`cases` empty): c1 matches!
    let (ok_ex, matched_ex, _) = evaluate_query_obligation(
        &q_core,
        "has_let",
        &[],
        1,
        &cases,
        &BTreeMap::new(),
    );
    assert!(ok_ex);
    assert_eq!(matched_ex, vec!["query:has_let@c1".to_owned()]);

    // Per-case claim mode: fails when c2 does not satisfy `has_let`!
    let (ok_claim, _, missing_claim) = evaluate_query_obligation(
        &q_core,
        "has_let",
        &["c1".to_owned(), "c2".to_owned()],
        1,
        &cases,
        &BTreeMap::new(),
    );
    assert!(!ok_claim);
    assert!(missing_claim.iter().any(|m| m.contains("c2")));

    // 3. `Obligation × Leg` matrix: pure relational join, zero extra leg execution!
    let obls = vec![
        ObligationRow {
            id: "ob-c1".to_owned(),
            category: "cat".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["query:has_let@c1".to_owned()],
            missing: Vec::new(),
            witness_cases: vec!["c1".to_owned()],
            pin_all_witnesses: false,
        },
        ObligationRow {
            id: "ob-c2".to_owned(),
            category: "cat".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["case:c2".to_owned()],
            missing: Vec::new(),
            witness_cases: vec!["c2".to_owned()],
            pin_all_witnesses: false,
        },
    ];
    let matrix = build_obligation_leg_matrix(
        &obls,
        &BTreeMap::new(),
        &cases,
        &["core-eval".to_owned(), "native".to_owned()],
    );
    let r1 = matrix
        .iter()
        .find(|r| r.obligation_id == "ob-c1")
        .expect("ob-c1 row");
    assert_eq!(r1.leg_covered.get("core-eval"), Some(&true));
    assert_eq!(r1.leg_covered.get("native"), Some(&true));
    let r2 = matrix
        .iter()
        .find(|r| r.obligation_id == "ob-c2")
        .expect("ob-c2 row");
    assert_eq!(r2.leg_covered.get("core-eval"), Some(&true));
    assert_eq!(r2.leg_covered.get("native"), Some(&false));

    // 4. Fuzzing coverage-feedback hook: uncovered set shrinks monotonically as cases merge.
    let f_spec = r"
fn f(x: Int) -> Int { if x > 0 { 1 } else { 2 } }
test t { f(5) }
";
    let f_core = elaborate_spec(f_spec).expect("f_core");
    let cfg = CoverageConfig::default();
    let empty_uncov =
        uncovered_obligations_for_fuzzing(&f_core, &cfg, &RichCaseCoverage::default());
    let (_, cov_pos) = eval_program_with_rich_coverage(&f_core, &BTreeMap::new());
    let after_uncov = uncovered_obligations_for_fuzzing(&f_core, &cfg, &cov_pos);
    assert!(after_uncov.len() < empty_uncov.len());
    assert!(after_uncov.iter().any(|id| id.ends_with("::else")));
    assert!(!after_uncov.iter().any(|id| id.ends_with("::then")));
}

#[test]
fn self_checking_coverage_oracle_unreached_pruning_and_coverage_lies() {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-cov-oracle-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");

    // `dead_fn` is never reached by the corpus (mutants must be pruned as `unreached`!).
    // `ignored_helper` IS reached dynamically, but its result is discarded (`_ = ignored_helper(1)`)
    // -> mutants in `ignored_helper` MUST survive and be flagged as `coverage_lies`!
    let spec = r#"
fn dead_fn(x: Int) -> Int { x + 1 }
fn ignored_helper(x: Int) -> Int { x + 5 }
fn eval_src(s: Str) -> Int {
    let _ = ignored_helper(1);
    if s == "a" { 10 } else { 20 }
}
"#;
    std::fs::write(tmp.join("spec/oracle.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/a.txt"), "a").expect("write a");
    let manifest = r#"
[spec]
entry = "spec/oracle.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[[program]]
id = "case-a"
file = "cases/a.txt"
expect = "ok:int(10)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: true,
        mutation_cap: 16,
        run_prove: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    assert!(
        !report.mutations.unreached.is_empty(),
        "expected unreached dead_fn mutants to be pruned via CaseDepSet: {:?}",
        report.mutations
    );
    assert!(
        !report.mutations.coverage_lies.is_empty(),
        "expected ignored_helper mutants to be surfaced as coverage_lies: {:?}",
        report.mutations
    );
    assert!(
        report.gaps.iter().any(|g| g.axis == "coverage-lies"),
        "expected --next gaps to surface coverage-lies axis"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(clippy::too_many_lines, reason = "tests state payload threading, callable self-windows, CAS caching, and unconditional shadowing")]
fn z3_rule_window_soundness_state_payloads_callable_self_windows_and_cache() {
    if !z3_available() {
        return;
    }
    // 1. State payload transition: S0(x) -> S1(x + 1) where x == 0 followed by S1(y) -> S2(y):
    //    - when rule_b requires y == 1: REACHABLE (must NEVER report false Unsat!)
    //    - when rule_b requires y == 0: UNREACHABLE (proved Unsat via state payload threading!)
    let stateful_spec = r"
machine StatePayload {
    states { S0(Int), S1(Int), S2(Int) }
    tapes { dummy: Int }
    rule step_a: S0(x) -> S1(x + 1) {
        dummy: d => d
    } where {
        requires x == 0;
    }
    rule step_b_ok: S1(y) -> S2(y) {
        dummy: d => d
    } where {
        requires y == 1;
    }
    rule step_b_impossible: S1(y) -> S2(y) {
        dummy: d => d
    } where {
        requires y == 0;
    }
}
";
    let st_core = elaborate_spec(stateful_spec).expect("elaborate stateful_spec");
    let (st_ok, d_ok) =
        check_rule_window_reachability(&st_core, "StatePayload", "step_a", "step_b_ok");
    assert_ne!(
        st_ok,
        RuleWindowProofStatus::Unreachable,
        "step_a -> step_b_ok is reachable (0 + 1 == 1), must NOT be false Unsat: {d_ok}"
    );
    let (st_bad, d_bad) =
        check_rule_window_reachability(&st_core, "StatePayload", "step_a", "step_b_impossible");
    assert_eq!(
        st_bad,
        RuleWindowProofStatus::Unreachable,
        "step_a -> step_b_impossible is unreachable (0 + 1 != 0), expected Unreachable: {d_bad}"
    );

    // 2. Callable self-window (r -> r) taking DIFFERENT inputs across two consecutive calls,
    //    AND an earlier autonomous rule that must NOT falsely shadow a callable rule!
    let callable_spec = r"
machine CallableSelf {
    states { Run }
    tapes { flag: Int }
    rule auto_noop: Run -> Run {
        flag: f => f
    } where {
        requires f == 0;
    }
    rule step(x: Int): Run -> Run {
        flag: f => if f == 0 { 1 } else { 0 }
    } where {
        requires (f == 0 && x == 0) || (f == 1 && x == 1);
    }
}
";
    let call_core = elaborate_spec(callable_spec).expect("elaborate callable_spec");
    let (st_self, d_self) =
        check_rule_window_reachability(&call_core, "CallableSelf", "step", "step");
    assert_ne!(
        st_self,
        RuleWindowProofStatus::Unreachable,
        "callable self-window step(0) -> step(1) is reachable (must NOT reuse step-1 arg or be shadowed by auto_noop!): {d_self}"
    );

    // 3. Cached Z3 rule-window lookup returns identical Unreachable verdict on warm hit.
    let cache = MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let tbl = st_core.digest_table();
    let (c1, _) = check_rule_window_reachability_cached(
        &st_core,
        &tbl,
        "StatePayload",
        "step_a",
        "step_b_impossible",
        Some(&cache),
        &tc,
    );
    let (c2, _) = check_rule_window_reachability_cached(
        &st_core,
        &tbl,
        "StatePayload",
        "step_a",
        "step_b_impossible",
        Some(&cache),
        &tc,
    );
    assert_eq!(c1, RuleWindowProofStatus::Unreachable);
    assert_eq!(c2, RuleWindowProofStatus::Unreachable);

    // 4. Unconditionally enabled earlier autonomous rule completely shadows later same-state rule.
    let shadow_spec = r"
machine UncondShadow {
    states { Run }
    tapes { x: Int }
    rule always_fires: Run -> Run { x: n => n + 1 }
    rule dead_later: Run -> Run { x: n => n - 1 }
}
";
    let shadow_core = elaborate_spec(shadow_spec).expect("elaborate shadow_spec");
    let (sh_st, sh_detail) =
        check_rule_window_reachability(&shadow_core, "UncondShadow", "dead_later", "always_fires");
    assert_eq!(
        sh_st,
        RuleWindowProofStatus::Unreachable,
        "unconditionally shadowed rule must be proved Unreachable: {sh_detail}"
    );
}

#[test]
fn bits_pairs_runtime_recording_and_shared_schema_cas_early_cutoff() {
    let spec = r"
fn decode_byte(b: U8) -> U8 {
    match b {
        bits![hi: 4, lo: 4] => hi + lo,
        _ => 0,
    }
}
fn cold_fn(x: Int) -> Int { x + 1 }
test t { decode_byte(18) }
";
    let core = elaborate_spec(spec).expect("elaborate bits spec");
    let schema = std::sync::Arc::new(CoverageSchema::from_program(&core));
    assert!(
        !schema.static_bits_pairs.is_empty(),
        "expected static_bits_pairs for multi-field Pat::Bits"
    );

    let cfg = CoverageConfig {
        depth: 2,
        ..CoverageConfig::default()
    };
    let universe = schema.obligations_for_config(&cfg);
    assert!(universe.iter().any(|id| id.starts_with("bits::decode_byte#")));

    // Shared-schema cached evaluation hits `bits::decode_byte#...` and hits CAS after editing `cold_fn`!
    let cache = MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let table = core.digest_table();
    let (w1, _ds1, hit1) = eval_test_rich_coverage_cached(
        &core,
        &table,
        &core.tests[0],
        &schema,
        &BTreeMap::new(),
        &cache,
        &tc,
        "bits-case",
    )
    .expect("cold cached eval");
    assert!(!hit1);
    let hit_ids = w1.coverage.hit_obligation_ids();
    assert!(
        hit_ids.iter().any(|id| id.starts_with("bits::decode_byte#")),
        "Pat::Bits match arm must record runtime `bits::...` hit, got {hit_ids:?}"
    );

    // Edit unrelated `cold_fn`: early-cutoff CAS MUST hit without re-evaluating!
    let core2 = elaborate_spec(&spec.replace("x + 1", "x * 99")).expect("elaborate v2");
    let table2 = core2.digest_table();
    let schema2 = std::sync::Arc::new(CoverageSchema::from_program(&core2));
    let (w2, _ds2, hit2) = eval_test_rich_coverage_cached(
        &core2,
        &table2,
        &core2.tests[0],
        &schema2,
        &BTreeMap::new(),
        &cache,
        &tc,
        "bits-case",
    )
    .expect("warm early-cutoff eval");
    assert!(hit2, "editing unrelated cold_fn must hit CaseRichCoverageWitness CAS");
    assert_eq!(w1.coverage, w2.coverage);
}

#[test]
#[expect(clippy::too_many_lines, reason = "covers unrelated-law rejection, cross-machine isolation, typos, CheckedOnRuns, and hub validation")]
fn waiver_hardening_target_relevance_typos_hub_evidence_and_checked_on_runs() {
    let spec = r#"
machine M1 {
    states { A }
    tapes { x: Int }
    rule inc: A -> A { x: n => n + 1 }
}
machine M2 {
    states { A }
    tapes { x: Int }
    rule inc: A -> A { x: n => n + 1 }
}
law trivial: forall x: Int . x == x;
law m2_step: forall [s1, s2] in M2::steps . s2.tapes.x >= s1.tapes.x;
law m2_step_init: M2::init({ x: 0 }).last.tapes.x >= 0;
law m1_runs: forall [first, .., last] in M1::runs . last.tapes.x >= first.tapes.x;
query bad_q(src: Str) -> Bool { src == "never-matches" }
"#;
    let core = elaborate_spec(spec).expect("elaborate waiver hardening spec");
    let z3_rows = vec![
        ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: "trivial".to_owned(),
            discharge: None,
            status: "proved".to_owned(),
            detail: String::new(),
        },
        ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: "m2_step".to_owned(),
            discharge: None,
            status: "proved".to_owned(),
            detail: String::new(),
        },
        ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: "m2_step_init".to_owned(),
            discharge: None,
            status: "proved".to_owned(),
            detail: String::new(),
        },
    ];

    // 1. Unrelated `law trivial` MUST NOT grant `standing = "proved"` for machine M1!
    assert!(
        !is_law_proved_for_waiver_target(&core, "trivial", Some("M1"), None, &z3_rows, &[]),
        "unrelated law trivial must not prove an M1 waiver"
    );
    // 2. Cross-machine `M2::steps` law MUST NOT grant `standing = "proved"` for machine M1!
    assert!(
        !is_law_proved_for_waiver_target(&core, "m2_step", Some("M1"), None, &z3_rows, &[]),
        "M2::steps law must not prove an M1 waiver"
    );
    // 3. Matching `M2::steps` + `m2_step_init` DOES grant `standing = "proved"` for M2!
    assert!(is_law_proved_for_waiver_target(
        &core,
        "m2_step",
        Some("M2"),
        None,
        &z3_rows,
        &[]
    ));

    let universe: BTreeSet<String> = ["rule::M1::inc".to_owned(), "rule_win::M1::inc->inc".to_owned()]
        .into_iter()
        .collect();
    let hits = BTreeSet::new();

    // 4. Typo item waiver MUST fail gate (never silently succeed with matched=0!).
    let w_typo = WaiverSpec {
        scope: WaiverScope::Item,
        item: Some("rule::Typo::nope".to_owned()),
        reason: "typo".to_owned(),
        ..WaiverSpec::default()
    };
    let (_, _, fails_typo) = reconcile_waivers(&core, &[w_typo], &universe, &hits, &z3_rows, &[]);
    assert!(
        fails_typo.iter().any(|f| f.contains("does not match")),
        "typo item waiver must fail gate: {fails_typo:?}"
    );

    // 5. LawBody::Runs yields `WaiverStanding::CheckedOnRuns` (never `Proved`).
    let w_runs = WaiverSpec {
        scope: WaiverScope::Item,
        item: Some("rule::M1::inc".to_owned()),
        law: Some("m1_runs".to_owned()),
        reason: "runs check".to_owned(),
        ..WaiverSpec::default()
    };
    let (_, rows_runs, fails_runs) =
        reconcile_waivers(&core, &[w_runs], &universe, &hits, &z3_rows, &[]);
    assert!(fails_runs.is_empty(), "{fails_runs:?}");
    assert_eq!(rows_runs[0].standing, WaiverStanding::CheckedOnRuns);

    // 6. Unknown hub target fails gate even if digest matches empty hash.
    let bad_digest = hub_interface_digest(&core, "rule_windows", "NoSuchMachine");
    let w_bad_hub = WaiverSpec {
        scope: WaiverScope::Hub,
        family: Some("rule_windows".to_owned()),
        target: Some("NoSuchMachine".to_owned()),
        edges: HubEdges::Both,
        digest: Some(bad_digest),
        reason: "typo hub".to_owned(),
        ..WaiverSpec::default()
    };
    let (waived_bad, _, fails_bad_hub) = reconcile_waivers_with_cases(
        &core,
        &[w_bad_hub],
        &universe,
        &hits,
        &z3_rows,
        &[],
        &[],
        &BTreeMap::new(),
    );
    assert!(waived_bad.is_empty());
    assert!(
        fails_bad_hub.iter().any(|f| f.contains("unknown rule_windows target")),
        "unknown hub target must fail gate: {fails_bad_hub:?}"
    );

    // 7. Unknown `law = "no_such_law"` fails gate (never silently degrades to Text!).
    let w_bad_law = WaiverSpec {
        scope: WaiverScope::Item,
        item: Some("rule::M1::inc".to_owned()),
        law: Some("no_such_law".to_owned()),
        reason: "typo law".to_owned(),
        ..WaiverSpec::default()
    };
    let (_, _, fails_bad_law) =
        reconcile_waivers(&core, &[w_bad_law], &universe, &hits, &z3_rows, &[]);
    assert!(
        fails_bad_law.iter().any(|f| f.contains("unknown law/theorem")),
        "typo law name on waiver must fail gate: {fails_bad_law:?}"
    );
}

#[test]
fn lalr1_bfs_conflict_skeletons_blind_spots_and_fmt_off_close_delim() {
    // 1. LALR(1) BFS conflict skeleton synthesizer produces concrete `<prefix> · <lookahead>` recipes.
    let all_conflicts = kayo_dsl::lang::fmt::kayo_lang_positive_resolved_conflicts();
    assert!(!all_conflicts.is_empty());
    let sample: BTreeSet<String> = all_conflicts.iter().take(12).cloned().collect();
    let skels = kayo_dsl::lang::fmt::kayo_lang_lr_conflict_skeletons(&sample);
    assert!(
        !skels.is_empty(),
        "expected BFS to synthesize token skeletons for kayo-lang LR(1) conflicts"
    );
    for (k, v) in &skels {
        assert!(
            v.contains('·'),
            "skeleton for `{k}` should contain lookahead separator `·`, got `{v}`"
        );
    }

    // 2. `Obligation × Leg` differential blind-spot detector flags legs with 0 Agree hits.
    let rows = vec![kayo_dsl::lang::audit::patterns::ObligationLegRow {
        obligation_id: "rule::Cpu::add".to_owned(),
        covered_by: vec!["c1".to_owned()],
        leg_covered: BTreeMap::from([
            ("core-eval".to_owned(), true),
            ("native".to_owned(), true),
            ("lean".to_owned(), false),
        ]),
    }];
    let spots = find_obligation_leg_blind_spots(
        &rows,
        &["core-eval".to_owned(), "native".to_owned(), "lean".to_owned()],
    );
    assert_eq!(spots.len(), 1);
    assert_eq!(spots[0].obligation_id, "rule::Cpu::add");
    assert_eq!(spots[0].uncovered_legs, vec!["lean".to_owned()]);

    // 3. `// kayo-fmt: off` spanning across a closing `}` preserves raw indentation verbatim
    //    and remains idempotent!
    let src = "fn f() -> Int {\n    // kayo-fmt: off\n    let   x = 1;\n        }\n";
    let once = kayo_dsl::lang::fmt::format_source(src).expect("format once");
    assert!(
        once.contains("        }"),
        "closing `}}` inside kayo-fmt: off must preserve verbatim indentation:\n{once}"
    );
    let twice = kayo_dsl::lang::fmt::format_source(&once).expect("format twice");
    assert_eq!(once, twice, "formatting must remain idempotent");
}

#[test]
fn end_to_end_strict_fn_branches_z3_pruning_and_html_tables() {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-e2e-d2-prune-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");

    let spec = r#"
machine PruneM {
    states { Run }
    tapes { x: Int }
    rule set_pos: Run -> Run {
        x: n => 10
    } where {
        requires n < 0;
    }
    rule need_neg: Run -> Run {
        x: n => n - 1
    } where {
        requires n < 0;
    }
}
fn eval_src(s: Str) -> Int {
    if s == "a" { 1 } else { 2 }
}
"#;
    std::fs::write(tmp.join("spec/prune.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/a.txt"), "a").expect("write a");
    let manifest = r#"
[spec]
entry = "spec/prune.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[coverage]
depth = 2
fn_branches = "strict"

[[program]]
id = "case-a"
file = "cases/a.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");

    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: true,
        gate: true,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");

    // 1. `fn_branches = "strict"` MUST fail `--gate` because `else` branch of `eval_src` is uncovered!
    assert!(
        !report.gate_ok,
        "fn_branches = strict must block --gate when else branch is uncovered"
    );
    assert!(
        report
            .gate_failures
            .iter()
            .any(|f| f.contains("Strict fn_branches")),
        "expected Strict fn_branches gate failure, got {:?}",
        report.gate_failures
    );

    // 2. Z3 `Unsat` pruning MUST prove `rule_win::PruneM::set_pos->need_neg` unreachable and
    //    record it with `standing == Proved` (never shrinking `total`!).
    if z3_available() {
        let z3_row = report
            .coverage
            .waivers
            .iter()
            .find(|w| w.id == "rule_win::PruneM::set_pos->need_neg")
            .expect("expected Z3-pruned waiver row for set_pos->need_neg");
        assert_eq!(z3_row.standing, WaiverStanding::Proved);

        let sem_axis = report
            .axes
            .iter()
            .find(|a| a.key == "semantic-depth-coverage")
            .expect("expected semantic-depth-coverage axis");
        assert!(
            sem_axis.waived >= 1,
            "Z3-pruned rule window must appear in `waived` bucket (Invariant I-1), got {sem_axis:?}"
        );
    }

    // 3. HTML & summary text render the new waiver standing table cleanly.
    let html = kayo_dsl::lang::audit::html::render_audit_html(&report, false);
    if z3_available() {
        assert!(html.contains("Obligation Waivers &amp; Z3-Pruned Windows"));
        assert!(html.contains("rule_win::PruneM::set_pos-&gt;need_neg"));
    }
    let summary = kayo_dsl::lang::audit::render_summary_text(&report);
    if z3_available() {
        assert!(summary.contains("Obligation waivers:"));
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn runtime_vs_z3_rule_window_soundness_oracle() {
    if !z3_available() {
        return;
    }
    // Diverse machine shapes: guarded autonomous rules, state payloads, callable rules with
    // arguments, emit clauses, and branching transitions. Every dynamically observed rule window
    // MUST NEVER be declared `Unreachable` by Z3!
    let spec = r"
enum Ev { Tick(Int) }
machine OracleM emits Ev {
    states { Init, Mid(Int), terminal Done }
    tapes { x: Int, count: Int }
    rule start: Init -> Mid(1) { x: n => n + 1 }
    rule bump_mid: Mid(k) -> Mid(k + 1) {
        x: n => n + k,
        count: c => c + 1
    } where {
        requires k < 3;
        emit Ev::Tick(k);
    }
    rule finish: Mid(k) -> Done {
        x: n => n
    } where {
        requires k >= 3;
    }
}
machine CallM {
    states { S }
    tapes { acc: Int }
    rule add(v: Int): S -> S { acc: a => a + v }
    rule auto_cap: S -> S { acc: _ => 100 } where { requires acc > 100; }
}
test run_oracle {
    let tr = OracleM::run({ x: 0, count: 0 });
    let c2 = CallM::init({ acc: 0 }).add(10).add(20);
    tr.last.tapes.x + c2.last.tapes.acc
}
";
    let core = elaborate_spec(spec).expect("elaborate soundness oracle spec");
    let (_, cov) = eval_program_with_rich_coverage(&core, &BTreeMap::new());
    assert!(
        !cov.rule_windows_hit.is_empty(),
        "expected dynamically observed rule windows from OracleM/CallM"
    );
    for win in &cov.rule_windows_hit {
        let rest = win
            .strip_prefix("rule_win::")
            .expect("rule_win prefix");
        let (machine, pair) = rest.split_once("::").expect("machine::pair");
        let (r1, r2) = pair.split_once("->").expect("r1->r2");
        let (status, detail) = check_rule_window_reachability(&core, machine, r1, r2);
        assert_ne!(
            status,
            RuleWindowProofStatus::Unreachable,
            "Z3 SOUNDNESS VIOLATION: dynamically observed rule window `{win}` was falsely proved Unreachable ({detail})!"
        );
    }
}

#[test]
fn fmt_2d_negative_precision_no_ancestor_bleed_and_bof_inline_comment() {
    use kayo_dsl::lang::fmt::format_source_detailed;

    // 1. `fn f() -> Int { g() }` has an empty steerable call `g()`, NOT an empty block!
    //    Must hit `(Steerable, Empty)` and MUST NOT falsely credit `(Block, Empty)` or `(Line, Empty)`.
    let det1 = format_source_detailed("fn f() -> Int {\n    g()\n}\n").expect("fmt1");
    let hits1 = &det1.coverage.directive_trivia_hits;
    assert!(
        hits1.contains(&(FmtDirectiveKind::Steerable, FmtTriviaShape::Empty)),
        "g() should hit (Steerable, Empty): {hits1:?}"
    );
    assert!(
        !hits1.contains(&(FmtDirectiveKind::Block, FmtTriviaShape::Empty)),
        "non-empty block containing g() must NOT falsely hit (Block, Empty): {hits1:?}"
    );
    assert!(
        !hits1.contains(&(FmtDirectiveKind::Line, FmtTriviaShape::Empty)),
        "Line directive must NOT inherit (Steerable, Empty): {hits1:?}"
    );

    // 2. Truly empty block `struct Empty {}` DOES hit `(Block, Empty)`.
    let det_empty = format_source_detailed("struct Empty {}\n").expect("fmt_empty");
    let dt_e = &det_empty.coverage.directive_trivia_hits;
    assert!(
        dt_e.contains(&(FmtDirectiveKind::Block, FmtTriviaShape::Empty)),
        "empty block `{{}}` must hit (Block, Empty): {dt_e:?}"
    );

    // 3. BOF inline block comment `/* inline */ fn f() -> Int { 1 }` has NO preceding newline:
    //    MUST hit `InlineBlockComment` and MUST NOT falsely hit `NewlineBlockComment`.
    let det2 = format_source_detailed("/* inline */ fn f() -> Int { 1 }\n").expect("fmt2");
    let t2 = &det2.coverage.trivia_shapes_hit;
    assert!(
        t2.contains(&FmtTriviaShape::InlineBlockComment),
        "BOF `/* inline */ fn` must hit InlineBlockComment: {t2:?}"
    );
    assert!(
        !t2.contains(&FmtTriviaShape::NewlineBlockComment),
        "BOF `/* inline */ fn` with no newline must NOT hit NewlineBlockComment: {t2:?}"
    );

    // 4. Scoped nesting: an own-line comment inside a `{ ... }` block nested inside a method
    //    call chain MUST hit `(Block, OwnLineComment)` and MUST NOT bleed `(Chain, OwnLineComment)`
    //    or `(Tight, OwnLineComment)`!
    let det3 = format_source_detailed(
        "fn f(x: Int) -> Int {\n    x.a({\n        // nested comment\n        1\n    }).b\n}\n",
    )
    .expect("fmt3");
    let hits3 = &det3.coverage.directive_trivia_hits;
    assert!(
        hits3.contains(&(FmtDirectiveKind::Block, FmtTriviaShape::OwnLineComment)),
        "comment inside block must hit (Block, OwnLineComment): {hits3:?}"
    );
    assert!(
        !hits3.contains(&(FmtDirectiveKind::Chain, FmtTriviaShape::OwnLineComment)),
        "comment inside inner Block must NOT bleed into outer Chain: {hits3:?}"
    );
    assert!(
        !hits3.contains(&(FmtDirectiveKind::Tight, FmtTriviaShape::OwnLineComment)),
        "comment inside inner Block must NOT bleed into outer Tight: {hits3:?}"
    );

    // 5. Inline brace container cardinality: `{ x: 1 }` hits `(Inline, SingleElem)` and NOT
    //    `(Inline, Empty)`; `{ x: 1, y: 2 }` hits NEITHER!
    let det_inline_one =
        format_source_detailed("fn f() -> S { new S { x: 1 } }\n").expect("fmt inline 1");
    let hits_i1 = &det_inline_one.coverage.directive_trivia_hits;
    assert!(
        hits_i1.contains(&(FmtDirectiveKind::Inline, FmtTriviaShape::SingleElem)),
        "single-field inline struct must hit (Inline, SingleElem): {hits_i1:?}"
    );
    assert!(
        !hits_i1.contains(&(FmtDirectiveKind::Inline, FmtTriviaShape::Empty)),
        "single-field inline struct must NOT hit (Inline, Empty): {hits_i1:?}"
    );

    let det_inline_two =
        format_source_detailed("fn f() -> S { new S { x: 1, y: 2 } }\n").expect("fmt inline 2");
    let hits_i2 = &det_inline_two.coverage.directive_trivia_hits;
    assert!(
        !hits_i2.contains(&(FmtDirectiveKind::Inline, FmtTriviaShape::SingleElem)),
        "two-field inline struct must NOT hit (Inline, SingleElem): {hits_i2:?}"
    );
    assert!(
        !hits_i2.contains(&(FmtDirectiveKind::Inline, FmtTriviaShape::Empty)),
        "two-field inline struct must NOT hit (Inline, Empty): {hits_i2:?}"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "covers blank_line, prev_token, direct, serde typo rejection, and grammar validation")]
fn typed_fmt_pattern_blank_line_direct_prev_token_and_manifest_validation() {
    // 1. `directive = "blank_line"` via SSoT `child_binding_directive` (previously broken!).
    let pat_blank = FmtPatternSpec {
        id: "top-blank".to_owned(),
        directive: Some(FmtDirectiveKind::BlankLine),
        token: Some(FmtTokenMatcher {
            leading: vec![FmtTriviaShape::BlankLine],
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(
        match_fmt_pattern_in_kayo_source(
            "fn a() -> Int { 1 }\n\nfn b() -> Int { 2 }\n",
            &pat_blank
        ),
        "blank_line directive must match top-level items separated by a blank line"
    );
    assert!(
        !match_fmt_pattern_in_kayo_source(
            "fn a() -> Int { 1 }\nfn b() -> Int { 2 }\n",
            &pat_blank
        ),
        "blank_line directive must NOT match when no blank line exists"
    );

    // 2. `prev_token` + `token` matches adjacent token pairs cleanly (both same-line trailing
    //    inline block comment under Roslyn ownership AND newline block comment on `;`).
    let pat_adj_inline = FmtPatternSpec {
        id: "inline-comment-before-semi".to_owned(),
        prev_token: Some(FmtTokenMatcher {
            text: Some("1".to_owned()),
            trailing: vec![FmtTriviaShape::InlineBlockComment],
            ..FmtTokenMatcher::default()
        }),
        token: Some(FmtTokenMatcher {
            text: Some(";".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(
        "fn f() -> Int { let x = 1 /* c */; x }\n",
        &pat_adj_inline
    ));
    assert!(!match_fmt_pattern_in_kayo_source(
        "fn f() -> Int { let x = 2 /* c */; x }\n",
        &pat_adj_inline
    ));

    let pat_adj_nl = FmtPatternSpec {
        id: "nl-comment-before-semi".to_owned(),
        prev_token: Some(FmtTokenMatcher {
            text: Some("1".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        token: Some(FmtTokenMatcher {
            text: Some(";".to_owned()),
            leading: vec![FmtTriviaShape::NewlineBlockComment],
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(
        "fn f() -> Int { let x = 1\n/* c */; x }\n",
        &pat_adj_nl
    ));

    // 3. `direct = true` restricts matching to direct child tokens of `node`, not deep descendants.
    let pat_direct_fn_brace = FmtPatternSpec {
        id: "direct-fn-kw".to_owned(),
        node: Some("KFnDecl::Fn".to_owned()),
        direct: true,
        token: Some(FmtTokenMatcher {
            text: Some("fn".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(
        "fn f() -> Int { 1 }\n",
        &pat_direct_fn_brace
    ));
    let pat_direct_deep_tok = FmtPatternSpec {
        id: "direct-deep-tok".to_owned(),
        node: Some("KFnDecl::Fn".to_owned()),
        direct: true,
        token: Some(FmtTokenMatcher {
            text: Some("1".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(
        !match_fmt_pattern_in_kayo_source("fn f() -> Int { 1 }\n", &pat_direct_deep_tok),
        "`direct = true` on KFnDecl::Fn must NOT match token `1` nested inside body block"
    );

    // 4. Serde rejects typo'd `directive` and `leading` trivia shape names at TOML parse time!
    let bad_dir_toml = r#"
id = "typo-dir"
directive = "blok"
"#;
    assert!(
        toml::from_str::<FmtPatternSpec>(bad_dir_toml).is_err(),
        "unknown directive typo must fail TOML deserialization"
    );
    let bad_trivia_toml = r#"
id = "typo-trivia"
[token]
leading = ["own-line-comment"]
"#;
    assert!(
        toml::from_str::<FmtPatternSpec>(bad_trivia_toml).is_err(),
        "unknown trivia shape typo must fail TOML deserialization"
    );

    // 5. Static validation rejects unknown `grammar = "TypoGrammar"`, `direct` without `node`,
    //    and completely empty patterns!
    let core = elaborate_spec("fn id(x: Int) -> Int { x }").expect("elaborate");
    let bad_grammar = FmtPatternSpec {
        id: "bad-g".to_owned(),
        grammar: Some("TypoGrammar".to_owned()),
        token: Some(FmtTokenMatcher {
            text: Some("x".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(
        validate_fmt_pattern_for_program(&core, &bad_grammar).is_err(),
        "unknown grammar name must fail static fmt_pattern validation"
    );
    let bad_direct = FmtPatternSpec {
        id: "bad-direct".to_owned(),
        direct: true,
        token: Some(FmtTokenMatcher {
            text: Some("x".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(
        validate_fmt_pattern_for_program(&core, &bad_direct).is_err(),
        "`direct = true` without `node` must fail static validation"
    );
    let empty_pat = FmtPatternSpec {
        id: "empty-pat".to_owned(),
        ..FmtPatternSpec::default()
    };
    assert!(
        validate_fmt_pattern_for_program(&core, &empty_pat).is_err(),
        "empty [[fmt_pattern]] must fail static validation"
    );

    // 6. `node` + `contains` + descendant `token` latches `contains` on the matched `node` so
    //    tokens in nested subnodes (whose own text does not contain the needle) still match!
    let pat_node_contains_tok = FmtPatternSpec {
        id: "node-contains-tok".to_owned(),
        node: Some("KFnDecl::Fn".to_owned()),
        contains: Some("let x".to_owned()),
        token: Some(FmtTokenMatcher {
            text: Some("42".to_owned()),
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(
        match_fmt_pattern_in_kayo_source(
            "fn f() -> Int { let x = 1; 42 }\n",
            &pat_node_contains_tok
        ),
        "`node + contains + token` must match token `42` in sibling subtree of matching KFnDecl::Fn"
    );
    assert!(
        !match_fmt_pattern_in_kayo_source(
            "fn f() -> Int { 42 }\n",
            &pat_node_contains_tok
        ),
        "`node + contains + token` must NOT match when matched KFnDecl::Fn lacks `let x`"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "covers structured ObligationRow witnesses plus end-to-end formatter waiver and auto-lapse")]
fn unified_fmt_waiver_four_bucket_auto_lapse_and_structured_obligation_witnesses() {
    // Part A: `Obligation × Leg` matrix picks up `rules` & `refusals` via structured `witness_cases`
    // AND legacy `refusal:CODE (cid)` fallback (never silently dropping classic obligations!).
    let mut legs_only_core = BTreeMap::new();
    legs_only_core.insert(
        "core-eval".to_owned(),
        LegCell {
            status: LegCellStatus::Agree,
            output: None,
            detail: None,
        },
    );
    legs_only_core.insert(
        "native".to_owned(),
        LegCell {
            status: LegCellStatus::NotRun,
            output: None,
            detail: None,
        },
    );
    let case = CaseAuditEntry {
        id: "refusal-case".to_owned(),
        path: "refusal-case.kayo".to_owned(),
        group_key: "g".to_owned(),
        group_label: "g".to_owned(),
        description: String::new(),
        outcome_kind: "refused:KY0001".to_owned(),
        outcome_summary: "refused".to_owned(),
        parity_ok: true,
        legs: legs_only_core,
        mutants_killed: Vec::new(),
        mutants_survived: Vec::new(),
        rule_hits: BTreeMap::new(),
        review: CaseReviewInfo {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        },
        source: String::new(),
    };
    let obls = vec![
        ObligationRow {
            id: "ob-rule".to_owned(),
            category: "rules".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["rule:M::step".to_owned()],
            missing: Vec::new(),
            witness_cases: vec!["refusal-case".to_owned()],
            pin_all_witnesses: false,
        },
        ObligationRow {
            id: "ob-refusal-legacy".to_owned(),
            category: "refusals".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["refusal:KY0001 (refusal-case)".to_owned()],
            missing: Vec::new(),
            witness_cases: Vec::new(),
            pin_all_witnesses: false,
        },
        // Non-corpus `spec:*` witness (e.g. `[[fmt_pattern]] include_spec = true`) MUST NOT
        // produce a false-positive differential blind spot when no corpus leg is `true`!
        ObligationRow {
            id: "ob-spec-only-fmt-pat".to_owned(),
            category: "Formatter Patterns".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["fmt_pattern:p@spec:syntax.kayo".to_owned()],
            missing: Vec::new(),
            witness_cases: vec!["spec:syntax.kayo".to_owned()],
            pin_all_witnesses: false,
        },
    ];
    let matrix = build_obligation_leg_matrix(
        &obls,
        &BTreeMap::new(),
        &[case],
        &["core-eval".to_owned(), "native".to_owned()],
    );
    let blind = find_obligation_leg_blind_spots(
        &matrix,
        &["core-eval".to_owned(), "native".to_owned()],
    );
    assert_eq!(
        blind.len(),
        2,
        "both `rules` (via witness_cases) and `refusals` (via legacy fallback) must be tracked in blind spots, while `spec:*`-only patterns must NOT be falsely flagged: {blind:?}"
    );

    // Part B: End-to-end `run_audit` with a formatter `[[waiver]]` on an uncovered `fmt-trivia:*`
    // item moves it into `fmt-2d` `waived` bucket, and auto-lapses when a corpus case covers it!
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("kayo_fmt_waiver_test_{stamp}"));
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let spec = r#"
enum Expr { Num(Str) }
tokens TinyLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Num: Str = "[0-9]+",
}
grammar Tiny: TinyLex <-> Expr {
    Num(n) <-> Expr::Num(n);
}
fn eval_src(src: Str) -> Int { 1 }
"#;
    std::fs::write(tmp.join("spec/tiny.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/plain.txt"), "42").expect("write plain");

    let manifest_with_waiver = r#"
[spec]
entry = "spec/tiny.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[[projection]]
name = "result"
kind = "end"
eval = "eval_src"
oracle = "none"
applies_to = "single"
legs = ["core-eval"]
compare = ["result"]

[[projection]]
name = "fmt"
kind = "fmt"
grammar = "Tiny"
oracle = "kayo-dsl-fmt"
applies_to = "single"
compare = ["result"]

[[waiver]]
check = "fmt-2d"
scope = "item"
item = "fmt-trivia:eof_comment"
reason = "Tiny corpus does not include EOF comments yet"

[[program]]
id = "plain"
file = "cases/plain.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest_with_waiver).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let r1 = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit with waiver");
    let fmt2d = r1
        .axes
        .iter()
        .find(|a| a.key == "fmt-2d")
        .expect("expected fmt-2d axis");
    assert_eq!(
        fmt2d.waived, 1,
        "waived fmt-trivia:eof_comment must appear in fmt-2d `waived` bucket: {fmt2d:?}"
    );
    assert!(
        r1.gate_ok,
        "valid formatter waiver must not fail gate: {:?}",
        r1.gate_failures
    );

    // Now add an EOF comment (on its own line before EOF) to the corpus case -> the formatter waiver MUST auto-lapse!
    std::fs::write(tmp.join("cases/plain.txt"), "42\n// trailing eof\n").expect("write eof comment");
    let r2 = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit auto-lapse");
    assert!(
        !r2.gate_ok
            && r2
                .gate_failures
                .iter()
                .any(|f| f.contains("auto-lapsed") && f.contains("fmt-trivia:eof_comment")),
        "covering fmt-trivia:eof_comment must auto-lapse its [[waiver]]: {:?}",
        r2.gate_failures
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn flow_audit_metadata_keys_synced_with_manifest_parser() {
    use kayo_dsl::lang::audit::FlowAuditMetadata;
    use kayo_dsl::lang::flow::KayoFlowManifest;

    // Serialize a populated `FlowAuditMetadata` (every field/section) alongside minimal flow
    // sections and assert `KayoFlowManifest::parse_str` accepts every key without rejecting it
    // as unknown — preventing schema drift between `FlowAuditMetadata` and `KNOWN_FLOW_TOP_LEVEL_KEYS`.
    let meta = FlowAuditMetadata {
        fmt_pattern: vec![FmtPatternSpec {
            id: "p1".to_owned(),
            directive: Some(FmtDirectiveKind::Block),
            ..FmtPatternSpec::default()
        }],
        waiver: vec![WaiverSpec {
            check: "coverage".to_owned(),
            scope: WaiverScope::Item,
            item: Some("rule::M::r".to_owned()),
            law: None,
            family: None,
            target: None,
            edges: HubEdges::Both,
            digest: None,
            queries: Vec::new(),
            cases: Vec::new(),
            reason: "sync test".to_owned(),
        }],
        ..FlowAuditMetadata::default()
    };
    let meta_toml = toml::to_string(&meta).expect("serialize FlowAuditMetadata");
    let full_manifest = format!(
        "{meta_toml}\n[spec]\nentry = \"spec.kayo\"\n\n[oracle]\nkind = \"none\"\n\n[[program]]\nid = \"p\"\nfile = \"p.txt\"\n"
    );
    let parsed = KayoFlowManifest::parse_str(&full_manifest, "sync-test.toml");
    assert!(
        parsed.is_ok(),
        "FlowAuditMetadata serialized a top-level key rejected by KayoFlowManifest::parse_str: {:?}\n--- TOML ---\n{full_manifest}",
        parsed.err()
    );
}

#[test]
fn fmt_2d_every_kayo_lang_cell_is_reachable() {
    use kayo_dsl::lang::fmt::{format_source_detailed, kayo_lang_directive_trivia_pairs};

    // Minimal synthetic witness corpus exercising EVERY `(FmtDirectiveKind, FmtTriviaShape)` cell
    // in `kayo_lang_directive_trivia_pairs()`. If `walk_arena_2d_coverage` is ever tightened in a
    // way that makes any denominator cell unreachable (like `(Inline, SingleElem)`), this test
    // catches it immediately!
    let witnesses: &[&str] = &[
        // Group (imports: own-line, trailing, blank-line), BlankLine/Line (top-level decls with
        // own-line, trailing, blank-line, fmt-off-own-line), Block (empty, multiline, comments,
        // blank-line, fmt-off-own-line), Steerable (empty, single, multiline, comments, fmt-off),
        // Inline (empty, single, trailing, inline-block), Chain (own-line, trailing, multiline),
        // Tight (trailing, inline-block on `#[flag]` / `-x` / `bits![...]`).
        r"// top own-line comment
import Foo; // group trailing comment

// group own-line comment
import Bar;

// kayo-fmt: off
struct Empty {}
// kayo-fmt: on
// doc stays attached after fmt: on
struct S {
    /* multi-line
       block comment */
    x: Int,
    // kayo-fmt: off
    y: Int,
    // kayo-fmt: on
}

// soft-line own-line comment
#[flag /* tight inline block */] // tight trailing comment
fn demo(
    // steerable own-line
    /* steerable newline block */
    a: Int, // steerable trailing
    // kayo-fmt: off
    b: Int,
    // kayo-fmt: on
    c: Int /* steerable inline block */,
) -> Int {
    // block own-line
    /* block newline block */
    let e0 = g(); // block trailing

    // kayo-fmt: off
    let e1 = g(a);
    // kayo-fmt: on
    // line comment after fmt: on
    let i0 = new S {};
    let i1 = new S { x: 1 /* inline block */ }; // inline trailing
    let ch = true // chain trailing
        // chain own-line
        && false
        && true;
    let bl = 1 /* block inline block */;
    if ch { e0 + e1 + bl + b + c } else { 0 }
}
",
    ];

    let mut covered = BTreeSet::new();
    for src in witnesses {
        let det = format_source_detailed(src).expect("witness must format cleanly");
        covered.extend(det.coverage.directive_trivia_hits);
    }

    let expected = kayo_lang_directive_trivia_pairs();
    let missing: Vec<_> = expected
        .iter()
        .filter(|pair| !covered.contains(pair))
        .collect();
    assert!(
        missing.is_empty(),
        "unreachable or uncovered 2D formatter denominator cells in kayo-lang: {missing:?}\ncovered={covered:?}"
    );

    // Line-comment-only grammar MUST exclude block-comment shapes from both 1D and 2D denominators
    // while retaining line-comment & EOF comment shapes!
    let line_only_spec = r#"
enum E { Block(Str) }
tokens LineLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Id: Str = "[a-z]+",
}
grammar LineOnly: LineLex <-> E {
    "{" Id(x) "}" <-> E::Block(x);
    format { block E::Block; }
}
"#;
    let line_core = elaborate_spec(line_only_spec).expect("elaborate line-only grammar");
    let g = &line_core.grammars[0];
    let shapes_1d = kayo_dsl::lang::cst::grammar_applicable_trivia_shapes(g);
    assert!(shapes_1d.contains(&FmtTriviaShape::OwnLineComment));
    assert!(shapes_1d.contains(&FmtTriviaShape::EofComment));
    assert!(
        !shapes_1d.contains(&FmtTriviaShape::InlineBlockComment)
            && !shapes_1d.contains(&FmtTriviaShape::NewlineBlockComment),
        "line-comment-only grammar must exclude block-comment 1D shapes: {shapes_1d:?}"
    );
    let pairs_2d = kayo_dsl::lang::cst::grammar_directive_trivia_pairs(g);
    assert!(pairs_2d.contains(&(FmtDirectiveKind::Block, FmtTriviaShape::OwnLineComment)));
    assert!(
        !pairs_2d.iter().any(|(_, sh)| matches!(
            sh,
            FmtTriviaShape::InlineBlockComment | FmtTriviaShape::NewlineBlockComment
        )),
        "line-comment-only grammar must exclude block-comment 2D cells: {pairs_2d:?}"
    );

    // Block-comment-only grammar (`/* ... */`, no line comments) MUST include block comments AND
    // `kayo-fmt: off` (since `arena_token_leading_fmt_toggle` supports `/* kayo-fmt: off */`),
    // while excluding `OwnLineComment` and `TrailingLineComment`!
    let block_only_spec = r#"
enum E { Block(Str) }
tokens BlockLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] BlockComment = "/\\*([^*]|\\*+[^*/])*\\*+/",
    Id: Str = "[a-z]+",
}
grammar BlockOnly: BlockLex <-> E {
    "{" Id(x) "}" <-> E::Block(x);
    format { block E::Block; }
}
"#;
    let block_core = elaborate_spec(block_only_spec).expect("elaborate block-only grammar");
    let bg = &block_core.grammars[0];
    let b_shapes = kayo_dsl::lang::cst::grammar_applicable_trivia_shapes(bg);
    assert!(b_shapes.contains(&FmtTriviaShape::InlineBlockComment));
    assert!(b_shapes.contains(&FmtTriviaShape::NewlineBlockComment));
    assert!(b_shapes.contains(&FmtTriviaShape::FmtOffOwnLine));
    assert!(b_shapes.contains(&FmtTriviaShape::FmtOffTrailing));
    assert!(b_shapes.contains(&FmtTriviaShape::EofComment));
    assert!(
        !b_shapes.contains(&FmtTriviaShape::OwnLineComment)
            && !b_shapes.contains(&FmtTriviaShape::TrailingLineComment),
        "block-comment-only grammar must exclude line-comment 1D shapes: {b_shapes:?}"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "tests greedy set-cover, unique witnesses, property/refusal protection, and end-to-end rendering")]
fn corpus_minimization_set_cover_unique_witnesses_and_property_protection() {
    use kayo_dsl::lang::audit::patterns::compute_corpus_minimization;
    use kayo_dsl::lang::audit::{FlowPropertySpec, PropertyRelation};

    let mk_case = |id: &str| CaseAuditEntry {
        id: id.to_owned(),
        path: format!("{id}.kayo"),
        group_key: "g".to_owned(),
        group_label: "g".to_owned(),
        description: String::new(),
        outcome_kind: "finished".to_owned(),
        outcome_summary: "ok".to_owned(),
        parity_ok: true,
        legs: agreeing_core_eval(),
        mutants_killed: Vec::new(),
        mutants_survived: Vec::new(),
        rule_hits: BTreeMap::new(),
        review: CaseReviewInfo {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        },
        source: String::new(),
    };

    let cases = vec![
        mk_case("a_only"),
        mk_case("b_only"),
        mk_case("ab_both"),
        mk_case("c_unique"),
        mk_case("prop_only"),
        mk_case("refusal_only"),
    ];

    let mut rich_a = RichCaseCoverage::default();
    rich_a.fn_hits.insert("f_a".to_owned(), 1);
    let mut rich_b = RichCaseCoverage::default();
    rich_b.fn_hits.insert("f_b".to_owned(), 1);
    let mut rich_both = RichCaseCoverage::default();
    rich_both.fn_hits.insert("f_a".to_owned(), 1);
    rich_both.fn_hits.insert("f_b".to_owned(), 1);
    let mut rich_c = RichCaseCoverage::default();
    rich_c.fn_hits.insert("f_c".to_owned(), 1);

    let mut per_case_rich = BTreeMap::new();
    per_case_rich.insert("a_only".to_owned(), rich_a);
    per_case_rich.insert("b_only".to_owned(), rich_b);
    per_case_rich.insert("ab_both".to_owned(), rich_both);
    per_case_rich.insert("c_unique".to_owned(), rich_c);

    let props = vec![FlowPropertySpec {
        name: "fixed-pt".to_owned(),
        description: String::new(),
        projection: "fmt".to_owned(),
        relation: PropertyRelation::FixedPoint,
        cases: vec!["prop_only".to_owned()],
        waive: None,
    }];
    let mut static_refusals = BTreeMap::new();
    static_refusals.insert("KY0001".to_owned(), vec!["refusal_only".to_owned()]);

    let cm = compute_corpus_minimization(
        &cases,
        &per_case_rich,
        &[],
        &props,
        &static_refusals,
        &BTreeMap::new(),
    );

    assert_eq!(cm.total_holding_cases, 6);
    assert_eq!(cm.total_covered_obligations, 5); // f_a, f_b, f_c, property::fixed-pt, refusal::KY0001

    // `c_unique`, `prop_only`, and `refusal_only` are ALL load-bearing sole witnesses!
    let unique_ids: BTreeSet<&str> = cm
        .unique_witness_cases
        .iter()
        .map(|u| u.case_id.as_str())
        .collect();
    assert!(unique_ids.contains("c_unique"));
    assert!(unique_ids.contains("prop_only"));
    assert!(unique_ids.contains("refusal_only"));

    // Greedy set-cover MUST pick `ab_both` over `a_only` + `b_only`, marking both redundant!
    assert_eq!(cm.minimal_spanning_cases.len(), 4);
    assert!(cm.minimal_spanning_cases.contains(&"ab_both".to_owned()));
    assert_eq!(
        cm.zero_marginal_cases,
        vec!["a_only".to_owned(), "b_only".to_owned()]
    );

    // End-to-end audit report populates `corpus_minimization` and renders in CLI + HTML.
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("kayo_corpus_min_test_{stamp}"));
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let spec = r#"
fn branch_a(x: Int) -> Int { x + 1 }
fn branch_b(x: Int) -> Int { x + 2 }
fn eval_src(src: Str) -> Int {
    if src == "a" { branch_a(1) }
    else if src == "b" { branch_b(1) }
    else { branch_a(1) + branch_b(1) }
}
"#;
    std::fs::write(tmp.join("spec/min.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/a.txt"), "a").expect("write a");
    std::fs::write(tmp.join("cases/ab.txt"), "ab").expect("write ab");
    let manifest = r#"
[spec]
entry = "spec/min.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[[program]]
id = "c-a"
file = "cases/a.txt"
expect = "ok:int(2)"

[[program]]
id = "c-ab"
file = "cases/ab.txt"
expect = "ok:int(5)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    let live_cm = report
        .coverage
        .corpus_minimization
        .as_ref()
        .expect("expected live corpus_minimization");
    assert_eq!(live_cm.total_holding_cases, 2);
    assert!(live_cm.total_covered_obligations > 0);
    let summary = kayo_dsl::lang::audit::render_summary_text(&report);
    assert!(
        summary.contains("Corpus minimization:"),
        "summary text must include Corpus minimization line:\n{summary}"
    );
    let html = kayo_dsl::lang::audit::html::render_audit_html(&report, false);
    assert!(
        html.contains("Corpus Minimization &amp; Unique-Witness Attribution"),
        "HTML report must render Corpus Minimization section"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn fmt30a_fmt_2d_gate_fails_when_require_fmt_completeness_has_uncovered_cells() {
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("kayo_fmt2d_gate_neg_{stamp}"));
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("corpus")).expect("mkdir corpus");
    let spec = r#"
enum E { Lit(Int), Add(E, E) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] #[highlight(comment)] LineComment: Str = "//[^\n]*",
    #[skip] #[highlight(block_comment)] BlockComment: Str = "/\*(?:[^*]|\*+[^*/])*\*+/",
    Num: Int = "[0-9]+",
}
grammar Mini: L <-> E {
    E {
        Num(n) <-> E::Lit(n);
        a "+" b <-> E::Add(a, b);
    }
    format {
        tight_before "+";
    }
}
fn eval_src(src: Str) -> Int {
    if src == "" { 0 } else { 1 }
}
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec).expect("write spec");
    // Only a bare single-token program: zero comments -> misses comment trivia shapes & `//`/`/*` hazards!
    std::fs::write(tmp.join("corpus/one.txt"), "1\n").expect("write corpus");
    let manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[hillclimb]
require_fmt_completeness = true

[[projection]]
name = "result"
kind = "end"
eval = "eval_src"
compare = ["result"]

[[projection]]
name = "fmt"
kind = "fmt"
grammar = "Mini"

[oracle]
kind = "none"

[[program]]
id = "c-one"
file = "corpus/one.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    assert!(
        !report.gate_ok,
        "require_fmt_completeness = true with uncovered fmt-2d cells MUST set report.gate_ok = false"
    );
    assert!(
        report
            .gate_failures
            .iter()
            .any(|f| f.contains("formatter 2D completeness failed")),
        "expected fmt-2d failure in gate_failures, got: {:?}",
        report.gate_failures
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end CoreEval/Native guard MC/DC parity and strict --gate verification"
)]
fn guard_mcdc_core_eval_native_parity_and_strict_gate() {
    use kayo_dsl::lang::compare::evaluate_native_coverage;

    let tmp = std::env::temp_dir().join(format!(
        "kayo-guard-mcdc-strict-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");

    let spec = r#"
fn guarded(x: Int, y: Int, z: Int) -> Int
    requires (x > 0 && y > 0) || z == 1
{
    x + y + z
}

fn eval_src(s: Str) -> Int {
    if s == "tt0" {
        guarded(1, 2, 0)
    } else if s == "tf0" {
        guarded(1, 0, 0)
    } else if s == "ff0" {
        guarded(0, 0, 0)
    } else if s == "ff1" {
        guarded(0, 0, 1)
    } else {
        0
    }
}

test t_tt0 { eval_src("tt0") }
test t_tf0 { eval_src("tf0") }
test t_ff0 { eval_src("ff0") }
test t_ff1 { eval_src("ff1") }
"#;
    let core = elaborate_spec(spec).expect("elaborate");
    let shared_schema = std::sync::Arc::new(CoverageSchema::from_program(&core));
    let tests: Vec<_> = core.tests.iter().collect();
    let native_rows = evaluate_native_coverage(&core, &tests, &BTreeMap::new())
        .expect("native cov")
        .expect("supported");
    for (t, (_, native_cov)) in tests.iter().zip(&native_rows) {
        let (_, core_cov) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
            &core,
            t,
            &shared_schema,
            &BTreeMap::new(),
        );
        assert_eq!(
            *native_cov, core_cov,
            "Native vs CoreEval MC/DC parity mismatch on {}",
            t.name
        );
    }

    // Write spec WITHOUT inline `test t_tf0` so the corpus alone drives coverage;
    // missing `c-tf0` means atom_1 (`y > 0`) lacks an independent flip pair!
    let spec_no_tests = r#"
fn guarded(x: Int, y: Int, z: Int) -> Int
    requires (x > 0 && y > 0) || z == 1
{
    x + y + z
}

fn eval_src(s: Str) -> Int {
    if s == "tt0" {
        guarded(1, 2, 0)
    } else if s == "tf0" {
        guarded(1, 0, 0)
    } else if s == "ff0" {
        guarded(0, 0, 0)
    } else if s == "ff1" {
        guarded(0, 0, 1)
    } else {
        0
    }
}
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec_no_tests).expect("write spec");
    std::fs::write(tmp.join("cases/tt0.txt"), "tt0").expect("write tt0");
    std::fs::write(tmp.join("cases/tf0.txt"), "tf0").expect("write tf0");
    std::fs::write(tmp.join("cases/ff0.txt"), "ff0").expect("write ff0");
    std::fs::write(tmp.join("cases/ff1.txt"), "ff1").expect("write ff1");

    let manifest_missing = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
guard_mcdc = "strict"
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-tt0"
file = "cases/tt0.txt"
expect = "ok:int(3)"

[[program]]
id = "c-ff0"
file = "cases/ff0.txt"
expect = "refused:fn-requires-failed"

[[program]]
id = "c-ff1"
file = "cases/ff1.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest_missing).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let rep_fail = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    assert!(
        !rep_fail.gate_ok,
        "guard_mcdc = strict MUST fail --gate when atom_1 lacks independent flip pair"
    );
    assert!(
        rep_fail
            .gaps
            .iter()
            .any(|g| g.axis == "guard-mcdc" && g.id == "mcdc::fn::guarded::atom_1"),
        "expected uncovered mcdc::fn::guarded::atom_1 gap, got: {:?}",
        rep_fail.gaps
    );

    // Add `c-tf0` -> now all 3 atoms (`x > 0`, `y > 0`, `z == 1`) have independent flip pairs!
    let manifest_complete = format!(
        "{manifest_missing}\n[[program]]\nid = \"c-tf0\"\nfile = \"cases/tf0.txt\"\nexpect = \"refused:fn-requires-failed\"\n"
    );
    std::fs::write(tmp.join("hillclimb.toml"), manifest_complete).expect("write full manifest");
    let rep_pass = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit full");
    assert!(
        rep_pass.gate_ok,
        "guard_mcdc = strict + non_vacuous = strict should PASS once all 3 atoms flip independently; gate_failures={:?}",
        rep_pass.gate_failures
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end Z3 vacuity check plus World-1 non_vacuous strict --gate and --no-prove verification"
)]
fn law_and_guard_non_vacuity_z3_chained_let_and_strict_gate() {
    use kayo_dsl::lang::prove::{prove_core_laws_with_z3, LawProofStatus};

    let spec = r"
law vacuous_chained_implies: forall x: Int . {
    (x > 10) ==> ((x < 5) ==> (x == 999))
};

law vacuous_let_wrapped_implies: forall x: Int . {
    let y = x + 1;
    (y > 10) ==> ((y < 5) ==> (y == 999))
};

law valid_chained_implies: forall x: Int . {
    (x > 0) ==> ((x < 10) ==> (x + 1 > 1))
};
";
    let core = elaborate_spec(spec).expect("elaborate");
    let report = prove_core_laws_with_z3(&core).expect("z3 prove");
    let status_of = |name: &str| {
        report
            .laws
            .iter()
            .find(|l| l.name == name)
            .expect("law entry")
    };
    let c = status_of("vacuous_chained_implies");
    assert_eq!(c.status, LawProofStatus::Refuted, "chained vacuous law must be Refuted: {c:?}");
    assert!(
        c.detail.as_deref().unwrap_or("").contains("vacuous"),
        "expected vacuous detail, got {c:?}"
    );
    let l = status_of("vacuous_let_wrapped_implies");
    assert_eq!(l.status, LawProofStatus::Refuted, "let-wrapped vacuous law must be Refuted: {l:?}");
    assert!(
        l.detail.as_deref().unwrap_or("").contains("vacuous"),
        "expected vacuous detail, got {l:?}"
    );
    let v = status_of("valid_chained_implies");
    assert_eq!(v.status, LawProofStatus::Proved, "non-vacuous chained law must be Proved: {v:?}");

    // Also verify `non_vacuous = "strict"` fails --gate when a World-1 guard never evaluates true!
    let tmp = std::env::temp_dir().join(format!(
        "kayo-non-vacuous-strict-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let nv_spec = r#"
fn is_pos(x: Int) -> Bool {
    x > 0
}
fn inc(x: Int) -> Int {
    x + 1
}
fn positive_only(x: Int) -> Int
    requires x > 0
{
    x + 1
}
fn eval_src(s: Str) -> Int {
    if s == "neg" { positive_only(-1) } else if is_pos(5) { positive_only(5) } else { 0 }
}
law pos_law: forall x: Int . {
    is_pos(x) ==> (inc(x) > 1)
};
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), nv_spec).expect("write spec");
    std::fs::write(tmp.join("cases/neg.txt"), "neg").expect("write neg");
    std::fs::write(tmp.join("cases/pos.txt"), "pos").expect("write pos");
    let manifest_vac = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-neg"
file = "cases/neg.txt"
expect = "refused:fn-requires-failed"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest_vac).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: false,
        run_prove: false,
        gate: true,
        ..AuditOptions::default()
    };
    let rep_fail = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    assert!(
        !rep_fail.gate_ok,
        "non_vacuous = strict MUST fail when positive_only's requires was never witnessed true"
    );
    assert!(
        rep_fail
            .gaps
            .iter()
            .any(|g| g.axis == "non-vacuity" && g.id == "non_vacuous::fn::positive_only"),
        "expected non_vacuous::fn::positive_only gap, got {:?}",
        rep_fail.gaps
    );

    let rep_no_prove = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: false,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit no_prove");
    assert!(
        !rep_no_prove
            .gaps
            .iter()
            .any(|g| g.id.starts_with("law_antecedent::") && g.summary.contains("was never witnessed as true")),
        "--no-prove must not emit false dynamic coverage law_antecedent gaps: {:?}",
        rep_no_prove.gaps
    );
    assert!(
        rep_no_prove
            .gaps
            .iter()
            .any(|g| g.id == "law_antecedent::pos_law" && g.summary.contains("could not be verified by Z3")),
        "strict non_vacuous under --no-prove must surface an actionable proof gap for --next: {:?}",
        rep_no_prove.gaps
    );

    // Round-8 P1 regression: a valid `[[waiver]]` for `law_antecedent::<L>` must NOT fail as
    // a typo/stale waiver when Z3 is disabled (`--no-prove`), while a genuine typo STILL fails.
    let manifest_waived_no_prove = format!(
        "{manifest_vac}\n[[waiver]]\nscope = \"item\"\nitem = \"law_antecedent::pos_law\"\nreason = \"proved non-vacuous in Z3\"\nlaw = \"pos_law\"\n"
    );
    std::fs::write(tmp.join("hillclimb.toml"), manifest_waived_no_prove)
        .expect("write manifest waived no_prove");
    let rep_waived_no_prove = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit waived no_prove");
    assert!(
        !rep_waived_no_prove
            .gate_failures
            .iter()
            .any(|f| f.contains("law_antecedent::pos_law")),
        "valid law_antecedent waiver must not be rejected as stale under --no-prove: {:?}",
        rep_waived_no_prove.gate_failures
    );

    let manifest_typo_waiver = format!(
        "{manifest_vac}\n[[waiver]]\nscope = \"item\"\nitem = \"law_antecedent::typo_law\"\nreason = \"typo\"\nlaw = \"pos_law\"\n"
    );
    std::fs::write(tmp.join("hillclimb.toml"), manifest_typo_waiver)
        .expect("write manifest typo waiver");
    let rep_typo_waiver = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit typo waiver");
    assert!(
        rep_typo_waiver
            .gate_failures
            .iter()
            .any(|f| f.contains("law_antecedent::typo_law")),
        "typo law_antecedent waiver must still be rejected under --no-prove: {:?}",
        rep_typo_waiver.gate_failures
    );

    let manifest_ok = format!(
        "{manifest_vac}\n[[program]]\nid = \"c-pos\"\nfile = \"cases/pos.txt\"\nexpect = \"ok:int(6)\"\n"
    );
    std::fs::write(tmp.join("hillclimb.toml"), manifest_ok).expect("write manifest ok");
    let rep_ok = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit ok");
    assert!(
        rep_ok.gate_ok,
        "non_vacuous = strict should pass once guard is witnessed true and law is proved: {:?}",
        rep_ok.gate_failures
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end CoreEval/Native parity across grammar_slots, grammar_negatives, lexer_boundaries, and hub digests"
)]
fn grammar_slots_negatives_and_lexer_boundaries_core_native_parity_and_bnf_next() {
    use kayo_dsl::lang::compare::evaluate_native_coverage;

    let spec = r#"
tokens CalcLex {
    #[skip]
    Ws = "[ \t\r\n]+",
    #[skip]
    LineComment = "[ \t]*//[^\n]*",
    Hex: U32 = "0x[0-9a-f]+",
    OptA: Str = "a*",
}

enum CalcAst {
    Num(U32),
    As(Str),
    Add(CalcAst, CalcAst),
    Eq(CalcAst, CalcAst),
}

grammar CalcG: CalcLex <-> CalcAst {
    Hex(n) <-> CalcAst::Num(n);
    "a" OptA(s) <-> CalcAst::As(s);
    a "+" b <-> CalcAst::Add(a, b);
    a "==" b <-> CalcAst::Eq(a, b);
    "(" e ")" <-> e;

    precedence {
        left CalcAst::Add;
        non_assoc CalcAst::Eq;
    }
}

fn eval_case(mode: Str) -> Option<CalcAst> {
    if mode == "left_nested" {
        CalcG_parse_str("(0x1 + 0x2) + 0x3")
    } else if mode == "non_assoc" {
        CalcG_parse_str("0x1 == 0x2 == 0x3")
    } else if mode == "lex_prefix" {
        CalcG_parse_str("// ok\n 0x")
    } else if mode == "lr_err" {
        CalcG_parse_str("+ 0x1")
    } else if mode == "scan_err" {
        CalcG_parse_str("0x1 @ 0x2")
    } else if mode == "ws_comment" {
        CalcG_parse_str("  // comment\n 0x1")
    } else if mode == "nullable" {
        CalcG_parse(["a", ""])
    } else {
        Option::None
    }
}

test t_left { eval_case("left_nested") }
test t_na { eval_case("non_assoc") }
test t_lp { eval_case("lex_prefix") }
test t_err { eval_case("lr_err") }
test t_scan_err { eval_case("scan_err") }
test t_ws_cmt { eval_case("ws_comment") }
test t_null { eval_case("nullable") }
"#;
    let core = elaborate_spec(spec).expect("elaborate");
    let schema = CoverageSchema::from_program(&core);
    let cfg = CoverageConfig {
        depth: 2,
        ..CoverageConfig::default()
    };
    let u2 = schema.obligations_for_config(&cfg);
    assert!(u2.contains("syntax_slot::CalcG::CalcAst::Add#0->CalcG::CalcAst::Add"));
    assert!(u2.contains("syntax_slot::CalcG::CalcAst::Add#1->CalcG::CalcAst::Add"));
    assert!(u2.contains("lex_prefix::CalcG::Hex"));
    assert!(u2.contains("lr_error::CalcG::CalcG"));
    assert!(u2.contains("tok_boundary::CalcG::OptA::nullable_empty"));
    assert!(u2.contains("tok_boundary::CalcG::comment_0::ws_comment_overlap"));
    assert!(
        u2.iter().any(|o| o.starts_with("lr_non_assoc::CalcG::")),
        "expected lr_non_assoc::CalcG:: obligation in {u2:?}"
    );

    let shared_schema = std::sync::Arc::new(schema);
    let tests: Vec<_> = core.tests.iter().collect();
    let native_rows = evaluate_native_coverage(&core, &tests, &BTreeMap::new())
        .expect("native cov")
        .expect("supported");
    let mut merged = kayo_dsl::lang::coverage::RichCaseCoverage::default();
    for (t, (_, native_cov)) in tests.iter().zip(&native_rows) {
        let (_, core_cov) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
            &core,
            t,
            &shared_schema,
            &BTreeMap::new(),
        );
        assert_eq!(
            *native_cov, core_cov,
            "Native vs CoreEval parity mismatch on {}",
            t.name
        );
        if t.name == "t_scan_err" {
            assert!(
                core_cov
                    .hit_obligation_ids()
                    .contains("lr_error::CalcG::CalcG"),
                "non-prefix scan failure must mark lr_error::CalcG::CalcG"
            );
        }
        if t.name == "t_lp" {
            assert!(
                !core_cov
                    .hit_obligation_ids()
                    .contains("tok_boundary::CalcG::comment_0::ws_comment_overlap"),
                "comment without overlapping leading whitespace must NOT mark ws_comment_overlap"
            );
        }
        if t.name == "t_ws_cmt" {
            assert!(
                core_cov
                    .hit_obligation_ids()
                    .contains("tok_boundary::CalcG::comment_0::ws_comment_overlap"),
                "overlapping leading whitespace + comment must mark ws_comment_overlap"
            );
        }
        merged.merge(&core_cov);
    }
    let hits = merged.hit_obligation_ids();
    // Slot-aware precision: `(0x1 + 0x2) + 0x3` hits slot #0 (left child), NOT slot #1 (right child)!
    assert!(hits.contains("syntax_slot::CalcG::CalcAst::Add#0->CalcG::CalcAst::Add"));
    assert!(!hits.contains("syntax_slot::CalcG::CalcAst::Add#1->CalcG::CalcAst::Add"));
    // Negative & lexer-boundary obligations hit identically on both legs!
    assert!(hits.iter().any(|o| o.starts_with("lr_non_assoc::CalcG::")));
    assert!(hits.contains("lex_prefix::CalcG::Hex"));
    assert!(hits.contains("lr_error::CalcG::CalcG"));
    assert!(hits.contains("tok_boundary::CalcG::OptA::nullable_empty"));
    assert!(hits.contains("tok_boundary::CalcG::comment_0::ws_comment_overlap"));

    // Verify hub_interface_digest covers all 3 new families so hub waivers invalidate on grammar edits.
    let core_edited = elaborate_spec(&spec.replace(
        "Hex: U32 = \"0x[0-9a-f]+\",",
        "Hex: U32 = \"0x[0-9a-fA-F]+\",",
    ))
    .expect("elaborate edited");
    for fam in ["grammar_slots", "grammar_negatives", "lexer_boundaries"] {
        let d1 = kayo_dsl::lang::core_hash::hub_interface_digest(&core, fam, "CalcG");
        let d2 = kayo_dsl::lang::core_hash::hub_interface_digest(&core_edited, fam, "CalcG");
        assert!(!d1.is_empty(), "hub_interface_digest must support {fam}");
        assert_ne!(
            d1, d2,
            "hub_interface_digest for {fam} must change when CalcG's tokens/grammar change"
        );
    }
}

#[test]
fn mutant_dominator_ranking_and_summary_in_hillclimb() {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-mutant-dom-ranking-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");

    let spec = r#"
fn eval_src(s: Str) -> Int {
    if s == "a" {
        classify(10)
    } else {
        0
    }
}
fn classify(x: Int) -> Int {
    if x < 5 && x == 10 {
        1
    } else {
        2
    }
}
fn never_called(x: Int) -> Int {
    x + 1
}
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/a.txt"), "a").expect("write a");
    let manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[oracle]
kind = "none"

[[program]]
id = "c-a"
file = "cases/a.txt"
expect = "ok:int(2)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
    let opts = AuditOptions {
        legs: vec![CompareLeg::CoreEval],
        run_mutations: true,
        run_prove: false,
        gate: false,
        ..AuditOptions::default()
    };
    let report = run_audit(&tmp.join("hillclimb.toml"), &opts).expect("run_audit");
    let dom = report
        .mutations
        .dominator_summary
        .as_ref()
        .expect("dominator_summary must be computed when mutations run");
    assert!(
        dom.surviving_dominators > 0,
        "expected surviving dominators in {dom:?}"
    );
    let summary_text = kayo_dsl::lang::audit::render_summary_text(&report);
    assert!(
        summary_text.contains("Mutant dominators:"),
        "expected Mutant dominators line in summary:\n{summary_text}"
    );
    let html = kayo_dsl::lang::audit::html::render_audit_html(&report, false);
    assert!(
        html.contains("Ammann/Kurtz dominators"),
        "expected Ammann/Kurtz dominators summary in HTML report"
    );
    // Verify coverage-lies appear strictly BEFORE unreached/subsumed mutation gaps in `--next`!
    let mut_gaps: Vec<_> = report
        .gaps
        .iter()
        .filter(|g| g.severity == kayo_dsl::lang::audit::GapSeverity::Mutation)
        .collect();
    if let (Some(first_lie), Some(first_unreached)) = (
        mut_gaps.iter().position(|g| g.axis == "coverage-lies"),
        mut_gaps
            .iter()
            .position(|g| g.axis == "mutations" && !g.summary.contains("[subsumed")),
    ) {
        assert!(
            first_lie < first_unreached,
            "coverage-lies dominators must rank ahead of unreached mutants in --next: {mut_gaps:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Round 9 TDD regressions across desugar, Native rule_windows, Z3 StructLit/Option let, non_vacuous strict/waivers, MC/DC minimization, and multi-mode fmt_2d"
)]
fn round9_regressions_pipe_native_z3_waivers_mcdc_minimization_and_multi_fmt2d() {
    use kayo_dsl::lang::audit::patterns::{
        WaiverScope, WaiverSpec, WaiverStanding, compute_corpus_minimization,
        reconcile_waivers_with_fmt_mode,
    };
    use kayo_dsl::lang::coverage::{CoverageSchema, ObligationId, RichCaseCoverage};
    use kayo_dsl::lang::prove::{
        LawProofStatus, RuleWindowProofStatus, check_rule_window_reachability,
    };
    use kayo_dsl::lang::smt_ir::Plan;

    // 1. Lens A P1-1: `a |> (b |> f)` must be refused as a parse error (not rewritten to `f(a, b)`),
    // while `a |> sub(b |> inc)` remains valid.
    let bad_pipe = r"
fn sub(a: Int, b: Int) -> Int { a - b }
test t { 10 |> (3 |> sub) }
";
    assert!(
        elaborate_spec(bad_pipe).is_err(),
        "nested pipe on RHS `10 |> (3 |> sub)` must be rejected"
    );
    let good_pipe = r"
fn inc(x: Int) -> Int { x + 1 }
fn sub(a: Int, b: Int) -> Int { a - b }
test t { 10 |> sub(3 |> inc) }
";
    assert!(
        elaborate_spec(good_pipe).is_ok(),
        "pipe inside RHS call arguments `10 |> sub(3 |> inc)` must remain valid"
    );

    // 2. Lens C P0-1, P0-2, P1-1: StructLit.base in expr_has_try & lower_emit_expr, plus Option<Int> where let in lower_rule_window.
    let try_base_spec = r"
struct S { a: U8, b: U8 }
machine TryBaseM {
    tapes { x: U8, s: S, opt: Option<S>, }
    rule earlier {
        x: v => v,
        s: _ => new S { ..opt?, a: 1 },
    } where { requires v == 0; }
    rule target { x: v => 1, } where { requires v == 0; }
    rule after { x: v => 2, } where { requires v == 1; }
}
";
    let try_base_core = elaborate_spec(try_base_spec).expect("try_base_core");
    let (tb_status, tb_detail) =
        check_rule_window_reachability(&try_base_core, "TryBaseM", "target", "after");
    assert_ne!(
        tb_status,
        RuleWindowProofStatus::Unreachable,
        "earlier rule with `?` inside StructLit.base can fall through, so target->after is reachable: {tb_detail}"
    );

    let emit_base_spec = r"
struct S { a: U8, b: U8 }
fn mk(v: U8) -> S { new S { a: v, b: 0 } }
machine BadEmit {
    tapes { x: U8, }
    rule step() -> S {
        x: v => v,
    } where { new S { ..mk(200 + 100), a: 1 } }
}
";
    let emit_base_core = elaborate_spec(emit_base_spec).expect("emit_base_core");
    let (plan, _) = Plan::lower(&emit_base_core);
    assert!(
        !plan.bounds.is_empty() || !plan.unsupported_bounds.is_empty(),
        "lower_emit_expr must not drop checked arithmetic inside StructLit.base"
    );

    let opt_let_win_spec = r"
machine DivM {
    tapes { x: U8, y: U8, }
    rule step1 { x: a => q, y: b => b, } where { let Option::Some(q) = U8::checked_div(a, b); }
    rule step2 { x: a => a, } where { requires a == 0; }
}
";
    let opt_let_core = elaborate_spec(opt_let_win_spec).expect("opt_let_core");
    let (div_status, div_detail) =
        check_rule_window_reachability(&opt_let_core, "DivM", "step1", "step2");
    assert_eq!(
        div_status,
        RuleWindowProofStatus::ReachableHint,
        "Option<Int> where let in lower_rule_window must not fail with Z3 sort error: {div_detail}"
    );

    // 4. Lens D P1-3 + P2-2: `effect::` waiver target relevance and invalid-law waiver exclusion.
    let eff_spec = r"
effect Bus { fn write(a: U8, v: U8) -> Unit; }
law trivial: forall x: Int . { x == x };
";
    let eff_core = elaborate_spec(eff_spec).expect("eff_core");
    let eff_prove = prove_core_laws_with_z3(&eff_core).expect("prove eff_core");
    let z3_rows: Vec<kayo_dsl::lang::audit::ProofLawRow> = eff_prove
        .laws
        .iter()
        .map(|l| kayo_dsl::lang::audit::ProofLawRow {
            case_id: "spec".to_owned(),
            law_name: l.name.clone(),
            status: match l.status {
                LawProofStatus::Proved => "proved".to_owned(),
                LawProofStatus::Refuted => "refuted".to_owned(),
                LawProofStatus::Unknown => "unknown".to_owned(),
                LawProofStatus::ToolError => "tool-error".to_owned(),
            },
            discharge: None,
            detail: l.detail.clone().unwrap_or_default(),
        })
        .collect();
    let eff_u: BTreeSet<String> = ["effect::Bus::write".to_owned()].into_iter().collect();
    let empty_hits = BTreeSet::new();
    let (_, eff_rows, _) = reconcile_waivers_with_fmt_mode(
        &eff_core,
        &[WaiverSpec {
            scope: WaiverScope::Item,
            item: Some("effect::Bus::write".to_owned()),
            reason: "unrelated law".to_owned(),
            law: Some("trivial".to_owned()),
            ..WaiverSpec::default()
        }],
        &eff_u,
        &empty_hits,
        &z3_rows,
        &[],
        &[],
        &BTreeMap::new(),
        None,
    );
    assert_ne!(
        eff_rows[0].standing,
        WaiverStanding::Proved,
        "unrelated proved law must not grant WaiverStanding::Proved on effect::Bus::write"
    );
    let (bad_law_waived, _, bad_law_fails) = reconcile_waivers_with_fmt_mode(
        &eff_core,
        &[WaiverSpec {
            scope: WaiverScope::Item,
            item: Some("effect::Bus::write".to_owned()),
            reason: "typo law".to_owned(),
            law: Some("nonexistent_law".to_owned()),
            ..WaiverSpec::default()
        }],
        &eff_u,
        &empty_hits,
        &z3_rows,
        &[],
        &[],
        &BTreeMap::new(),
        None,
    );
    assert!(!bad_law_fails.is_empty());
    assert!(
        bad_law_waived.is_empty(),
        "waiver with unknown law must not insert into waived_ids"
    );

    // 5. Lens D P1-1: cross-case Guard MC/DC witnesses must not be falsely flagged zero_marginal.
    let mcdc_spec = r"
fn guarded(x: Int, y: Int) -> Int
    requires x > 0 && y > 0
{
    x + y
}
test c_tt { guarded(1, 1) }
test c_ft { guarded(0, 1) }
test c_tf { guarded(1, 0) }
";
    let mcdc_core = elaborate_spec(mcdc_spec).expect("mcdc_core");
    let mcdc_schema = std::sync::Arc::new(CoverageSchema::from_program(&mcdc_core));
    let mut per_case: BTreeMap<String, RichCaseCoverage> = BTreeMap::new();
    for t in &mcdc_core.tests {
        let (_, rich) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
            &mcdc_core,
            t,
            &mcdc_schema,
            &BTreeMap::new(),
        );
        per_case.insert(t.name.clone(), rich);
    }
    let mk_case = |id: &str| CaseAuditEntry {
        id: id.to_owned(),
        path: format!("{id}.txt"),
        group_key: "default".to_owned(),
        group_label: "Default".to_owned(),
        description: String::new(),
        outcome_kind: "ok".to_owned(),
        outcome_summary: "ok".to_owned(),
        legs: agreeing_core_eval(),
        parity_ok: true,
        mutants_killed: Vec::new(),
        mutants_survived: Vec::new(),
        rule_hits: BTreeMap::new(),
        review: CaseReviewInfo {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        },
        source: String::new(),
    };
    let min = compute_corpus_minimization(
        &[mk_case("c_tt"), mk_case("c_ft"), mk_case("c_tf")],
        &per_case,
        &[],
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
    );
    assert!(
        min.zero_marginal_cases.is_empty(),
        "load-bearing cross-case MC/DC flip witnesses must NOT be marked zero_marginal: {min:?}"
    );
    assert_eq!(min.minimal_spanning_cases.len(), 3);

    // 6. Lens D P1-2: multi-projection mode-qualified `fmt_2d` obligation IDs parse & reconcile with `fmt_2d` hub waivers.
    let qual_id = "grammar:G1::fmt_2d::block::own_line_comment";
    assert_eq!(
        ObligationId::parse(qual_id),
        Some(ObligationId::Fmt2d {
            directive: "block",
            rest: "own_line_comment",
        })
    );
    let multi_u: BTreeSet<String> = [qual_id.to_owned()].into_iter().collect();
    let fmt2d_digest =
        kayo_dsl::lang::core_hash::hub_interface_digest(&eff_core, "fmt_2d", "block");
    let (fmt2d_waived, _, fmt2d_fails) = reconcile_waivers_with_fmt_mode(
        &eff_core,
        &[WaiverSpec {
            scope: WaiverScope::Hub,
            family: Some("fmt_2d".to_owned()),
            target: Some("block".to_owned()),
            digest: Some(fmt2d_digest),
            reason: "multi-mode fmt_2d hub waiver".to_owned(),
            ..WaiverSpec::default()
        }],
        &multi_u,
        &empty_hits,
        &[],
        &[],
        &[],
        &BTreeMap::new(),
        Some("grammar:G1+grammar:G2"),
    );
    assert!(
        fmt2d_fails.is_empty() && fmt2d_waived.contains(qual_id),
        "multi-mode fmt_2d hub waiver must match qualified fmt_2d obligation: waived={fmt2d_waived:?} fails={fmt2d_fails:?}"
    );

    // 7. Lens D P0-1 + P0-2: `--no-prove` fails strict `non_vacuous` on unverified unwaived
    // `law_antecedent::`, auto-lapses hit `law_antecedent::` waivers, and accepts Lean-theorem waivers.
    let tmp = std::env::temp_dir().join(format!(
        "kayo-round9-no-prove-waivers-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let spec_src = r#"
fn is_pos(x: Int) -> Bool { x > 0 }
fn inc(x: Int) -> Int { x + 1 }
machine M {
    tapes { n: Int, }
    rule a { n: v => v + 1, } where { requires v == 0; }
    rule b { n: v => v + 1, } where { requires v == 1; }
}
fn eval_src(s: Str) -> Int {
    if s == "hit" && is_pos(5) { inc(5) } else { inc(0) }
}
law pos_law: forall x: Int . { is_pos(x) ==> (inc(x) > 1) };
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec_src).expect("write spec");
    std::fs::write(tmp.join("cases/miss.txt"), "miss").expect("write miss");
    std::fs::write(tmp.join("cases/hit.txt"), "hit").expect("write hit");

    // 7a. Unverified strict `non_vacuous` with unwaived uncovered `law_antecedent::pos_law` MUST fail gate under `--no-prove`.
    let m_unverified = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-miss"
file = "cases/miss.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), m_unverified).expect("write m_unverified");
    let rep_unv = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit unverified");
    assert!(
        !rep_unv.gate_ok
            && rep_unv
                .gate_failures
                .iter()
                .any(|f| f.contains("could not verify") && f.contains("law_antecedent::pos_law")),
        "strict non_vacuous must fail closed when Z3 did not run on unwaived/uncovered law_antecedent: {:?}",
        rep_unv.gate_failures
    );

    // 7b. Under `--no-prove`, a `law_antecedent::pos_law` waiver must NOT falsely auto-lapse
    // solely on `fn_hits` (avoiding an unwaivable Catch-22), and MUST satisfy `unverified_for_strict`.
    // Also verify a Lean-theorem-backed waiver (`law = "M_step_sound"`) is NOT falsely rejected as unknown under `--no-prove`.
    // Under `run_prove: true` (where Z3 proves `pos_law` non-vacuous and `is_pos` IS hit), it MUST auto-lapse!
    let m_lapsed_and_lean = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 2
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-hit"
file = "cases/hit.txt"
expect = "ok:int(6)"

[[waiver]]
scope = "item"
item = "law_antecedent::pos_law"
reason = "waived while Z3 disabled"
law = "pos_law"

[[waiver]]
scope = "item"
item = "rule_win::M::a->b"
reason = "lean theorem backed"
law = "M_step_sound"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), m_lapsed_and_lean).expect("write m_lapsed_and_lean");
    let rep_ll_no_prove = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit lapsed_and_lean no_prove");
    assert!(
        !rep_ll_no_prove
            .gate_failures
            .iter()
            .any(|f| f.contains("law_antecedent::pos_law")),
        "waiving unverified law_antecedent under --no-prove must not falsely auto-lapse or fail unverified_for_strict: {:?}",
        rep_ll_no_prove.gate_failures
    );
    assert!(
        !rep_ll_no_prove
            .gate_failures
            .iter()
            .any(|f| f.contains("M_step_sound")),
        "emitted Lean theorem `M_step_sound` must not be falsely rejected as unknown under --no-prove: {:?}",
        rep_ll_no_prove.gate_failures
    );

    let rep_ll_prove = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit lapsed_and_lean prove");
    assert!(
        rep_ll_prove
            .gate_failures
            .iter()
            .any(|f| f.contains("law_antecedent::pos_law") && f.contains("auto-lapsed")),
        "Z3-proved & hit law_antecedent waiver MUST auto-lapse under --prove: {:?}",
        rep_ll_prove.gate_failures
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Round 10 TDD regressions across hygienic List::fold, Z3 non-scalar emit/OptTape, multi-mode fmt prefix collision, WaiverTarget, and LawAntecedentEval"
)]
fn round10_regressions_fold_hygiene_z3_emit_opt_tape_multi_fmt_and_waiver_targets() {
    use kayo_dsl::lang::audit::patterns::{
        WaiverScope, WaiverSpec, WaiverStanding, reconcile_waivers_with_fmt_mode,
    };
    use kayo_dsl::lang::audit::{ProofLawRow, ProofLeanRow};
    use kayo_dsl::lang::coverage::CoverageSchema;
    use kayo_dsl::lang::prove::{
        LawProofStatus, WaiverTarget, check_rule_window_reachability,
        is_law_proved_for_waiver_kind,
    };

    // 1. Lens A P0: hygienic `List::fold` desugaring (capture, aliasing, p0 shadowing elem_var, inverted shadowing).
    let fold_spec = r"
test t_capture {
    let __fold_acc = 100;
    List::fold([10], 1, |_, x| x + __fold_acc) == 110
}
test t_alias {
    List::fold([(10, 20)], (1, 2), |(a, b), __fold_acc| (a + __fold_acc.0, b + __fold_acc.1)) == (11, 22)
}
test t_p0_shadows_elem_tmp {
    List::fold([(10, 20)], ((1, 2), 3), |(__fold_elem, _), (c, d)| ((c, d), 0)) == ((10, 20), 0)
}
test t_inverted_shadow {
    List::fold([10], (1, 2), |(a, b), a| (a + b, 0)) == (12, 0)
}
";
    let fold_core = elaborate_spec(fold_spec).expect("fold_core");
    let fold_schema = std::sync::Arc::new(CoverageSchema::from_program(&fold_core));
    for t in &fold_core.tests {
        let (out, _) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
            &fold_core,
            t,
            &fold_schema,
            &BTreeMap::new(),
        );
        assert!(
            format!("{out:?}").contains("Bool(true)"),
            "hygienic List::fold test `{}` failed: {out:?}",
            t.name
        );
    }

    // 2. Lens C P0-1: unbounded Int div/rem and `?` in non-scalar emit must NOT allow vacuous Steps law to pass as Proved.
    let dead_emit_spec = r"
machine DeadEmit emits List<Int> {
    tapes { x: Int, }
    rule boom { x: v => v, } where { emit [1 / 0]; }
}
law vacuous_step: forall [s1, s2] in DeadEmit::steps . s2.tapes.x == s1.tapes.x;
";
    let dead_emit_core = elaborate_spec(dead_emit_spec).expect("dead_emit_core");
    let dead_emit_rep = prove_core_laws_with_z3(&dead_emit_core).expect("prove dead_emit");
    assert_ne!(
        dead_emit_rep.laws[0].status,
        LawProofStatus::Proved,
        "vacuous Steps law with `emit [1 / 0]` must NOT be Proved: {:?}",
        dead_emit_rep.laws[0]
    );

    let dead_try_emit_spec = r"
enum Ev { A }
machine DeadTryEmit emits Ev {
    tapes { x: Int, }
    rule dead { x: v => v, } where {
        emit (if true { Option::None } else { Option::Some(Ev::A) })?;
    }
}
law vacuous_try: forall [s1, s2] in DeadTryEmit::steps . s2.tapes.x == s1.tapes.x;
";
    let dead_try_core = elaborate_spec(dead_try_emit_spec).expect("dead_try_core");
    let dead_try_rep = prove_core_laws_with_z3(&dead_try_core).expect("prove dead_try");
    assert_ne!(
        dead_try_rep.laws[0].status,
        LawProofStatus::Proved,
        "vacuous Steps law with `?` inside non-scalar emit must NOT be Proved: {:?}",
        dead_try_rep.laws[0]
    );

    // 3. Lens C P1-1: non-scalar `Option<Int>` tape must NOT cause Z3 sort ToolError in overlap or rule-window proofs.
    let opt_tape_spec = r"
machine OptTape {
    tapes { opt: Option<Int>, x: Int, }
    rule step1 { opt: o => o, x: v => v + 1, } where {
        let Option::Some(n) = o;
        requires v > 0;
    }
    rule step2 { x: v => v, } where { requires v == 0; }
}
";
    let opt_tape_core = elaborate_spec(opt_tape_spec).expect("opt_tape_core");
    let opt_tape_rep = prove_core_laws_with_z3(&opt_tape_core).expect("prove opt_tape");
    assert_eq!(
        opt_tape_rep.tool_errors, 0,
        "Option<Int> tape must not trigger Z3 sort ToolError: {opt_tape_rep:?}"
    );
    let (_, opt_detail) = check_rule_window_reachability(&opt_tape_core, "OptTape", "step1", "step2");
    assert!(
        !opt_detail.contains("incompatible") && !opt_detail.contains("tool error"),
        "check_rule_window_reachability on Option<Int> tape must not hit Z3 sort error: {opt_detail}"
    );

    // 4. Lens D P1-1: unrelated proved Z3 law must NOT grant `Proved` on formatter/grammar waivers,
    // and Lean theorem `Memory_step_sound` must NOT match machine `M`.
    let w_spec = r#"
tokens L { #[skip] Ws = "[ ]+", N: Int = "[0-9]+", }
grammar CalcG: L <-> Int { N(x) <-> x; }
machine M { tapes { x: Int, } rule r { x: v => v, } }
law trivial: forall x: Int . { x == x };
"#;
    let w_core = elaborate_spec(w_spec).expect("w_core");
    let z3_triv = vec![ProofLawRow {
        case_id: "spec".to_owned(),
        law_name: "trivial".to_owned(),
        status: "proved".to_owned(),
        discharge: None,
        detail: "proved".to_owned(),
    }];
    let lean_mem = vec![
        ProofLeanRow {
            case_id: "spec".to_owned(),
            theorem_name: "Memory_step_sound".to_owned(),
            kind: "step-soundness".to_owned(),
            status: "proved".to_owned(),
            zero_sorry: true,
            domain: Vec::new(),
        },
        ProofLeanRow {
            case_id: "spec".to_owned(),
            theorem_name: "M_step_sound".to_owned(),
            kind: "step-soundness".to_owned(),
            status: "proved".to_owned(),
            zero_sorry: true,
            domain: Vec::new(),
        },
        ProofLeanRow {
            case_id: "spec".to_owned(),
            theorem_name: "M_dead_rule".to_owned(),
            kind: "user-theorem".to_owned(),
            status: "proved".to_owned(),
            zero_sorry: true,
            domain: Vec::new(),
        },
    ];
    assert!(
        !is_law_proved_for_waiver_kind(&w_core, "trivial", WaiverTarget::Fmt, &z3_triv, &[]),
        "unrelated Z3 law must never grant Proved on WaiverTarget::Fmt"
    );
    assert!(
        !is_law_proved_for_waiver_kind(
            &w_core,
            "trivial",
            WaiverTarget::Grammar {
                grammar: "CalcG",
                symbol: Some("Expr"),
            },
            &z3_triv,
            &[],
        ),
        "unrelated Z3 law must never grant Proved on WaiverTarget::Grammar"
    );
    assert!(
        !is_law_proved_for_waiver_kind(
            &w_core,
            "Memory_step_sound",
            WaiverTarget::Machine("M"),
            &[],
            &lean_mem,
        ),
        "Lean theorem `Memory_step_sound` must NOT substring-match machine `M`"
    );
    assert!(
        !is_law_proved_for_waiver_kind(
            &w_core,
            "M_step_sound",
            WaiverTarget::Machine("M"),
            &[],
            &lean_mem,
        ),
        "generic auto-emitted Lean theorem `M_step_sound` must NOT grant Proved on scoped Machine waiver"
    );
    assert!(
        is_law_proved_for_waiver_kind(
            &w_core,
            "M_dead_rule",
            WaiverTarget::Machine("M"),
            &[],
            &lean_mem,
        ),
        "user-authored Lean theorem `M_dead_rule` MUST prefix-match machine `M`"
    );
    let fmt_u: BTreeSet<String> = [
        "fmt_2d::block::own_line_comment".to_owned(),
        "lr_error::CalcG::Expr".to_owned(),
    ]
    .into_iter()
    .collect();
    let (_, w_rows, _) = reconcile_waivers_with_fmt_mode(
        &w_core,
        &[
            WaiverSpec {
                scope: WaiverScope::Item,
                item: Some("fmt_2d::block::own_line_comment".to_owned()),
                reason: "unrelated".to_owned(),
                law: Some("trivial".to_owned()),
                ..WaiverSpec::default()
            },
            WaiverSpec {
                scope: WaiverScope::Item,
                item: Some("lr_error::CalcG::Expr".to_owned()),
                reason: "unrelated".to_owned(),
                law: Some("trivial".to_owned()),
                ..WaiverSpec::default()
            },
        ],
        &fmt_u,
        &BTreeSet::new(),
        &z3_triv,
        &[],
        &[],
        &BTreeMap::new(),
        None,
    );
    assert!(
        w_rows.iter().all(|r| r.standing != WaiverStanding::Proved),
        "unrelated proved law must not grant Proved on fmt_2d or lr_error waivers: {w_rows:?}"
    );

    // 6. Lens D P0-1: strict `non_vacuous` must fail closed under `--no-prove` even when the
    // antecedent's function IS called by a Holds case (because `fn_hits` does not check satisfiability!).
    let tmp = std::env::temp_dir().join(format!(
        "kayo-round10-vac-strict-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let vac_spec = r"
fn is_pos(x: Int) -> Bool { x > 0 }
fn eval_src(s: Str) -> Int { if is_pos(5) { 1 } else { 0 } }
law vac_law: forall x: Int . { (is_pos(x) && !is_pos(x)) ==> false };
";
    std::fs::write(tmp.join("spec/mini.kayo"), vac_spec).expect("write spec");
    std::fs::write(tmp.join("cases/ok.txt"), "ok").expect("write ok");
    let manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-ok"
file = "cases/ok.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
    let rep_vac = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit vac");
    assert!(
        !rep_vac.gate_ok
            && rep_vac
                .gate_failures
                .iter()
                .any(|f| f.contains("could not verify") && f.contains("law_antecedent::vac_law"))
            && rep_vac
                .gaps
                .iter()
                .any(|g| g.id == "law_antecedent::vac_law"),
        "strict non_vacuous must fail closed AND emit a GapItem for --next: fails={:?} gaps={:?}",
        rep_vac.gate_failures,
        rep_vac.gaps
    );
    let _ = std::fs::remove_dir_all(&tmp);

    // 7. Round 11 Lens A P0-1: `List::fold` hygiene with `Forall`/`Exists` `list_id` referencing `__fold_acc`/`__fold_elem`.
    let fold_quant_spec = r"
test t_forall_acc_capture {
    let __fold_acc = [-1];
    List::fold([1], [100], |acc @ _, _| if (forall y in __fold_acc. y > 0) { acc } else { [] }) == []
}
test t_exists_elem_capture {
    let __fold_elem = [-1];
    List::fold([[100]], 0, |_, elem @ _| if (exists y in __fold_elem. y > 0) { 1 } else { 0 }) == 0
}
";
    let fq_core = elaborate_spec(fold_quant_spec).expect("fold_quant_spec");
    let fq_schema = std::sync::Arc::new(CoverageSchema::from_program(&fq_core));
    for t in &fq_core.tests {
        let (out, _) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
            &fq_core,
            t,
            &fq_schema,
            &BTreeMap::new(),
        );
        assert!(
            format!("{out:?}").contains("Bool(true)"),
            "List::fold quantifier list_id hygiene test `{}` failed: {out:?}",
            t.name
        );
    }

    // 8. Round 11 Lens C P0-1: `lower_emit_expr` must NOT treat `Call`/`Assert` non-scalar emits as unconditionally total.
    let bad_call_emit = r"
enum Ev { A }
fn bomb(v: Int) -> Ev { let _ = 1 / 0; Ev::A }
machine Bad emits Ev {
    tapes { x: Int }
    rule boom { x: v => v, } where { emit bomb(v); }
}
law vacuous_call: forall [s1, s2] in Bad::steps . s2.tapes.x == s1.tapes.x;
";
    let bad_call_core = elaborate_spec(bad_call_emit).expect("bad_call_emit");
    let bad_call_rep = prove_core_laws_with_z3(&bad_call_core).expect("prove bad_call");
    assert_ne!(
        bad_call_rep.laws[0].status,
        LawProofStatus::Proved,
        "vacuous Steps law with `emit bomb(v)` must NOT be Proved: {:?}",
        bad_call_rep.laws[0]
    );

    let bad_assert_emit = r"
enum Ev { A }
machine Bad2 emits Ev {
    tapes { x: Int }
    rule boom { x: v => v, } where { emit { assert(false); Ev::A }; }
}
law vacuous_assert: forall [s1, s2] in Bad2::steps . s2.tapes.x == s1.tapes.x;
";
    let bad_assert_core = elaborate_spec(bad_assert_emit).expect("bad_assert_emit");
    let bad_assert_rep = prove_core_laws_with_z3(&bad_assert_core).expect("prove bad_assert");
    assert_ne!(
        bad_assert_rep.laws[0].status,
        LawProofStatus::Proved,
        "vacuous Steps law with `emit {{ assert false; Ev::A }}` must NOT be Proved: {:?}",
        bad_assert_rep.laws[0]
    );

    // 9. Round 11 Lens D P0-1 + P1-1: Z3-`unknown` `List<Int>` implication law with `head_pos` hit
    // must fail closed without a waiver (emitting a GapItem) and PASS cleanly WITH a waiver (no Catch-22!).
    let tmp2 = std::env::temp_dir().join(format!(
        "kayo-round11-z3-unknown-waiver-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp2);
    std::fs::create_dir_all(tmp2.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp2.join("cases")).expect("mkdir cases");
    let list_spec = r"
fn head_pos(xs: List<Int>) -> Bool {
    match xs {
        [x, ..] => x > 0,
        _ => false,
    }
}
fn eval_src(s: Str) -> Bool { head_pos([1]) && !head_pos([]) }
law list_law: forall xs: List<Int> . { head_pos(xs) ==> (List::len(xs) > 0) };
";
    std::fs::write(tmp2.join("spec/mini.kayo"), list_spec).expect("write list_spec");
    std::fs::write(tmp2.join("cases/ok.txt"), "ok").expect("write ok");
    let m_list_unwaived = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
non_vacuous = "strict"

[oracle]
kind = "none"

[[program]]
id = "c-ok"
file = "cases/ok.txt"
expect = "ok:bool(true)"
"#;
    std::fs::write(tmp2.join("hillclimb.toml"), m_list_unwaived).expect("write unwaived");
    let rep_list_unwaived = run_audit(
        &tmp2.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit list unwaived");
    assert!(
        !rep_list_unwaived.gate_ok
            && rep_list_unwaived
                .gaps
                .iter()
                .any(|g| g.id == "law_antecedent::list_law"),
        "Z3-unknown implication law under strict non_vacuous must fail gate and emit GapItem: fails={:?} gaps={:?}",
        rep_list_unwaived.gate_failures,
        rep_list_unwaived.gaps
    );
    let unwaived_sem_axis = rep_list_unwaived
        .axes
        .iter()
        .find(|a| a.key == "semantic-depth-coverage")
        .expect("semantic-depth-coverage axis on unwaived Z3-unknown law");
    assert!(
        unwaived_sem_axis.uncovered >= 1
            && unwaived_sem_axis.status != kayo_dsl::lang::audit::AxisStatus::Pass,
        "unverified unwaived law_antecedent must stay in active_universe as uncovered (never 100% Pass): {unwaived_sem_axis:?}"
    );

    let m_list_waived = format!(
        "{m_list_unwaived}\n[[waiver]]\nscope = \"item\"\nitem = \"law_antecedent::list_law\"\nreason = \"List<Int> outside Z3 scalar fragment\"\nlaw = \"list_law\"\n"
    );
    std::fs::write(tmp2.join("hillclimb.toml"), m_list_waived).expect("write waived");
    let rep_list_waived = run_audit(
        &tmp2.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit list waived");
    assert!(
        rep_list_waived.gate_ok,
        "waiving Z3-unknown law_antecedent whose fn is hit must pass gate cleanly (no Catch-22 auto-lapse): {:?}",
        rep_list_waived.gate_failures
    );
    let waived_sem_axis = rep_list_waived
        .axes
        .iter()
        .find(|a| a.key == "semantic-depth-coverage")
        .expect("semantic-depth-coverage axis on waived Z3-unknown law");
    assert!(
        waived_sem_axis.waived >= 1
            && waived_sem_axis.status == kayo_dsl::lang::audit::AxisStatus::PassWithWaivers,
        "waived unverified law_antecedent must report waived >= 1 and PassWithWaivers (not pure green Pass): {waived_sem_axis:?}"
    );
    let _ = std::fs::remove_dir_all(&tmp2);

    // 10. Round 12 Lens A P1-1: single-scalar non-ASCII token/comment branches (`※`) paired with a
    // shadowed ASCII branch (`//` + literal `/`) must NOT emit unsatisfiable `lex_prefix::` obligations.
    let utf8_lex_spec = r#"
enum E { Slash, Special(Str) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Comment = "//[^\n]*|※[^\n]*",
    Special: Str = "//|※",
}
grammar G: L <-> E {
    "/" <-> E::Slash;
    Special(s) <-> E::Special(s);
}
"#;
    let utf8_lex_core = elaborate_spec(utf8_lex_spec).expect("utf8_lex_spec");
    let utf8_schema = CoverageSchema::from_program(&utf8_lex_core);
    assert!(
        !utf8_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::comment_0" || id == "lex_prefix::G::Special"),
        "single-scalar non-ASCII branches must not emit unsatisfiable lex_prefix obligations: {:?}",
        utf8_schema.static_grammar_negatives
    );

    // 11. Round 12 Lens C P1-1: `lower_emit_expr` on `Expr::If` must NOT emit unconditioned
    // false-positive bounds warnings when a branch inlines a pure `Call` containing checked arithmetic.
    let if_inlined_emit_spec = r"
enum Ev { Val(U8), Max }
fn inc(x: U8) -> U8 { x + 1 }
machine SafeEmit emits Ev {
    tapes { x: U8, }
    rule step {
        x: v => v,
    } where {
        emit if v < 255 { Ev::Val(inc(v)) } else { Ev::Max };
    }
}
";
    let if_emit_core = elaborate_spec(if_inlined_emit_spec).expect("if_emit_core");
    let if_emit_rep = prove_core_laws_with_z3(&if_emit_core).expect("prove if_emit");
    assert!(
        !if_emit_rep
            .bounds_warnings
            .iter()
            .any(|w| w.location.contains("SafeEmit::step")),
        "conditional emit calling inlined inc(v) under v < 255 must not produce a false-positive overflow warning: {:?}",
        if_emit_rep.bounds_warnings
    );

    // 12. Round 13 Lens A P1-1, P1-2, P1-3:
    // (a) P1-1: wildcard/negated-class DFAs must complete `CoverageSchema::from_program` in O(|Q|*64), not O(1.1M).
    let wildcard_utf8_spec = r#"
enum E { Tok(Str) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Comment = "[^\n]+",
    Tok: Str = "[^0-9]|0x[0-9a-f]+",
}
grammar G: L <-> E {
    Tok(s) <-> E::Tok(s);
}
"#;
    let wildcard_core = elaborate_spec(wildcard_utf8_spec).expect("wildcard_utf8_spec");
    let t0 = std::time::Instant::now();
    let wildcard_schema = CoverageSchema::from_program(&wildcard_core);
    assert!(
        t0.elapsed().as_millis() < 1000,
        "state-deduplicated UTF-8 lex_prefix analysis must finish fast, took {:?}",
        t0.elapsed()
    );
    assert!(
        wildcard_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::Tok"),
        "expected lex_prefix::G::Tok from 0x branch: {:?}",
        wildcard_schema.static_grammar_negatives
    );

    // (b) P1-2: `Pair = "αβ"` on `"αγ"` (shared 0xCE lead byte on second scalar) must hit
    // `lex_prefix::G::Pair` identically in BOTH CoreEval and Native!
    let mb_shared_lead_spec = r#"
enum E { Pair(Str) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    Pair: Str = "αβ",
}
grammar G: L <-> E {
    Pair(s) <-> E::Pair(s);
}
fn check(s: Str) -> Option<E> { G_parse_str(s) }
test t_shared_lead { check("αγ") }
"#;
    let mb_core = elaborate_spec(mb_shared_lead_spec).expect("mb_shared_lead_spec");
    let mb_schema = std::sync::Arc::new(CoverageSchema::from_program(&mb_core));
    let mb_tests: Vec<_> = mb_core.tests.iter().collect();
    let mb_native = kayo_dsl::lang::compare::evaluate_native_coverage(
        &mb_core,
        &mb_tests,
        &BTreeMap::new(),
    )
    .expect("mb native cov")
    .expect("mb native supported");
    let (_, mb_core_cov) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
        &mb_core,
        mb_tests[0],
        &mb_schema,
        &BTreeMap::new(),
    );
    assert_eq!(
        mb_native[0].1, mb_core_cov,
        "Native vs CoreEval parity mismatch on multi-byte shared-lead lex_prefix"
    );
    assert!(
        mb_core_cov
            .hit_obligation_ids()
            .contains("lex_prefix::G::Pair"),
        "valid 2-byte prefix α before shared-lead γ must mark lex_prefix::G::Pair: {:?}",
        mb_core_cov.hit_obligation_ids()
    );

    // (c) P1-3: multi-byte non-accepting prefix `"→"` shadowed by literal `"→"` must NOT emit
    // unsatisfiable `lex_prefix::G::LongArrow`, while unshadowed `"←"` in `AltArrow` MUST emit!
    let mb_shadow_spec = r#"
enum E { Arrow, Long(Str), Alt(Str) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    LongArrow: Str = "→[a-z]+",
    AltArrow: Str = "(→|←)[a-z]+",
}
grammar G: L <-> E {
    "→" <-> E::Arrow;
    LongArrow(s) <-> E::Long(s);
    AltArrow(s) <-> E::Alt(s);
}
"#;
    let mb_shadow_core = elaborate_spec(mb_shadow_spec).expect("mb_shadow_spec");
    let mb_shadow_schema = CoverageSchema::from_program(&mb_shadow_core);
    assert!(
        !mb_shadow_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::LongArrow"),
        "shadowed multi-byte prefix → must NOT emit lex_prefix::G::LongArrow: {:?}",
        mb_shadow_schema.static_grammar_negatives
    );
    assert!(
        mb_shadow_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::AltArrow"),
        "unshadowed multi-byte prefix ← MUST emit lex_prefix::G::AltArrow: {:?}",
        mb_shadow_schema.static_grammar_negatives
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Round 14 TDD regressions across grammar-negative satisfiability, non-vacuous law alignment, fmt mode grouping/gates, corpus minimization, and self-test isolation"
)]
fn round14_regressions_grammar_negatives_non_vacuous_fmt_modes_and_minimization() {
    use kayo_dsl::lang::audit::patterns::compute_corpus_minimization;
    use kayo_dsl::lang::audit::review::{CaseReviewInfo, CaseReviewStatus};
    use kayo_dsl::lang::audit::{CaseAuditEntry, FlowPropertySpec, ObligationRow, PropertyRelation};
    use kayo_dsl::lang::coverage::CoverageSchema;

    // 1. Lens A P0-1: non-`/*` comments shadowed in every LR state (both ASCII `(*` and multi-byte `«`)
    //    must NOT emit unsatisfiable `lex_prefix::G::comment_0`.
    let ocaml_shadow_spec = r#"
enum E { Id(Str), Paren(E), Call(E, E) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Ocaml = "\\(\\*([^*]|\\*+[^*)])*\\*\\)",
    Id: Str = "[a-z]+",
}
grammar G: Lex <-> E {
    Id(s) <-> E::Id(s);
    "(" e ")" <-> E::Paren(e);
    f "(" a ")" <-> E::Call(f, a);
}
"#;
    let ocaml_core = elaborate_spec(ocaml_shadow_spec).expect("ocaml_shadow_spec");
    let ocaml_schema = CoverageSchema::from_program(&ocaml_core);
    assert!(
        !ocaml_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::comment_0"),
        "OCaml comment shadowed in every LR state must not emit lex_prefix::G::comment_0: {:?}",
        ocaml_schema.static_grammar_negatives
    );

    let guillemet_shadow_spec = r#"
enum E { Id(Str), Pre(E), Post(E) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Note = "«[^»]*»",
    Id: Str = "[a-z]+",
}
grammar G: Lex <-> E {
    Id(s) <-> E::Id(s);
    "«" e <-> E::Pre(e);
    e "«" <-> E::Post(e);
}
"#;
    let guillemet_core = elaborate_spec(guillemet_shadow_spec).expect("guillemet_shadow_spec");
    let guillemet_schema = CoverageSchema::from_program(&guillemet_core);
    assert!(
        !guillemet_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G::comment_0"),
        "multi-byte comment shadowed in every LR state must not emit lex_prefix::G::comment_0: {:?}",
        guillemet_schema.static_grammar_negatives
    );

    // 2. Lens A P0-2: wrapper nonterminal whose only LR state is error-free GOTO-only must NOT emit
    //    unsatisfiable `lr_error::G::Inner`.
    let wrapper_nt_spec = r#"
enum Root { Wrap(Inner) }
enum Inner { Pair(Leaf) }
enum Leaf { Num(Int) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: Lex <-> Root {
    Root { x:Inner ";" <-> Root::Wrap(x); }
    Inner { y:Leaf <-> Inner::Pair(y); }
    Leaf { Num(n) <-> Leaf::Num(n); }
}
"#;
    let wrapper_core = elaborate_spec(wrapper_nt_spec).expect("wrapper_nt_spec");
    let wrapper_schema = CoverageSchema::from_program(&wrapper_core);
    assert!(
        !wrapper_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lr_error::G::Inner"),
        "error-free GOTO-only wrapper NT must not emit unsatisfiable lr_error::G::Inner: {:?}",
        wrapper_schema.static_grammar_negatives
    );

    // 3. Lens D P1-1: `compute_corpus_minimization` must pin every participant of a multi-case
    //    `[[property]]` and every explicit `case:<cid>` entry on `[[obligation]]`.
    let make_case = |id: &str| CaseAuditEntry {
        id: id.to_owned(),
        path: format!("cases/{id}.txt"),
        group_key: "cases".to_owned(),
        group_label: "cases".to_owned(),
        description: String::new(),
        outcome_kind: "holds".to_owned(),
        outcome_summary: "holds".to_owned(),
        legs: agreeing_core_eval(),
        parity_ok: true,
        mutants_killed: Vec::new(),
        mutants_survived: Vec::new(),
        rule_hits: BTreeMap::new(),
        review: CaseReviewInfo {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        },
        source: String::new(),
    };
    let cases = vec![make_case("p1"), make_case("p2"), make_case("o1"), make_case("o2")];
    let props = vec![FlowPropertySpec {
        name: "fmt-converges".to_owned(),
        description: String::new(),
        projection: "fmt".to_owned(),
        relation: PropertyRelation::EquivalentOutputs,
        cases: vec!["p1".to_owned(), "p2".to_owned()],
        waive: None,
    }];
    let obls = vec![ObligationRow {
        id: "both-cases".to_owned(),
        category: "Core".to_owned(),
        description: "requires o1 and o2".to_owned(),
        reached: true,
        matched: vec!["case:o1".to_owned(), "case:o2".to_owned()],
        missing: Vec::new(),
        witness_cases: vec!["o1".to_owned(), "o2".to_owned()],
        pin_all_witnesses: false,
    }];
    let min = compute_corpus_minimization(
        &cases,
        &BTreeMap::new(),
        &obls,
        &props,
        &BTreeMap::new(),
        &BTreeMap::new(),
    );
    assert!(
        min.zero_marginal_cases.is_empty() && min.minimal_spanning_cases.len() == 4,
        "all participants of conjunctive multi-case properties and obligations must stay pinned: {min:?}"
    );

    // 4. Lens C P1-1, D P0-1, D P0-2, D P1-2: end-to-end spec-flow checks.
    let tmp = std::env::temp_dir().join(format!(
        "kayo-round14-audit-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let spec = r#"
enum Mini { Num(Int), Add(Mini, Mini) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar MiniG: Lex <-> Mini {
    Num(n) <-> Mini::Num(n);
    a "+" b <-> Mini::Add(a, b);
    precedence { left Mini::Add; }
}
fn f(x: Int) -> Int { x + 1 }
fn eval_src(s: Str) -> Int { f(1) }
query q_self_only(src: Str) -> Bool { src == "test self_marker { f(0) == 1 }" }
law bad_and: forall x: Int . { (f(x) == f(x)) && ((f(x) < f(x)) ==> false) };
law bad_if: forall x: Int . { if x >= 0 { (f(x) < f(x)) ==> false } else { x < 0 } };
test self_marker { f(0) == 1 }
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/a.txt"), "1").expect("write a");

    // 4a. Unknown `grammar` on `[[projection]] kind = "fmt"` must error (not silently pass).
    let bad_grammar_manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[audit]
require_fmt_completeness = true

[[projection]]
name = "result"
kind = "end"

[[projection]]
name = "fmt"
kind = "fmt"
grammar = "MiniTypo"

[oracle]
kind = "none"

[[program]]
id = "c-a"
file = "cases/a.txt"
expect = "ok:int(2)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), bad_grammar_manifest).expect("write bad grammar");
    assert!(
        run_audit(
            &tmp.join("hillclimb.toml"),
            &AuditOptions {
                legs: vec![CompareLeg::CoreEval],
                run_mutations: false,
                run_prove: false,
                gate: true,
                ..AuditOptions::default()
            }
        )
        .is_err(),
        "unknown grammar in [[projection]] kind = \"fmt\" must return Err"
    );

    // 4b. `require_fmt_completeness = true` with NO `kind = "fmt"` projection must fail gate,
    //     AND `q_self_only` must NOT be satisfied by `spec-self-tests` (D P1-2),
    //     AND `bad_and` / `bad_if` must NOT emit Z3-credited `law_antecedent::*` (C P1-1).
    let no_fmt_manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[coverage]
depth = 1
non_vacuous = "strict"

[audit]
require_fmt_completeness = true

[oracle]
kind = "none"

[[obligation]]
id = "self-leak-check"
category = "Core"
description = "must not match spec self-tests"
query = "q_self_only"

[[program]]
id = "c-a"
file = "cases/a.txt"
expect = "ok:int(2)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), no_fmt_manifest).expect("write no fmt");
    let rep_no_fmt = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: true,
            gate: true,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit no_fmt");
    assert!(
        !rep_no_fmt.gate_ok
            && rep_no_fmt
                .gate_failures
                .iter()
                .any(|f| f.contains("require_fmt_completeness")),
        "require_fmt_completeness = true without fmt projection must fail gate: {:?}",
        rep_no_fmt.gate_failures
    );
    let self_ob = rep_no_fmt
        .coverage
        .obligations
        .iter()
        .find(|o| o.id == "self-leak-check")
        .expect("self-leak-check obligation");
    assert!(
        !self_ob.reached,
        "spec-self-tests must NOT satisfy corpus query obligation: {self_ob:?}"
    );
    assert!(
        !rep_no_fmt
            .gaps
            .iter()
            .any(|g| g.id == "law_antecedent::bad_and" || g.id == "law_antecedent::bad_if"),
        "unconditional-sibling And/If laws must not emit misleading law_antecedent obligations: {:?}",
        rep_no_fmt.gaps
    );

    // 4c. Duplicate same-mode `[[projection]] kind = "fmt"` over different domains must NOT double
    //     `constructs_total` or duplicate `missing_constructs` (D P0-1).
    let dup_fmt_manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[[projection]]
name = "result"
kind = "end"

[[projection]]
name = "fmt-single"
kind = "fmt"
grammar = "MiniG"
applies_to = "single"

[[projection]]
name = "fmt-all"
kind = "fmt"
grammar = "MiniG"
applies_to = "all"

[oracle]
kind = "none"

[[program]]
id = "c-a"
file = "cases/a.txt"
expect = "ok:int(2)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), dup_fmt_manifest).expect("write dup fmt");
    let rep_dup = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: false,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit dup fmt");
    let fc = rep_dup
        .fmt_completeness
        .as_ref()
        .expect("fmt_completeness present");
    assert_eq!(
        fc.mode, "grammar:MiniG",
        "same-mode duplicate fmt projections must stay a single mode (not grammar:MiniG+grammar:MiniG)"
    );
    let uniq_missing: BTreeSet<&String> = fc.missing_constructs.iter().collect();
    assert_eq!(
        uniq_missing.len(),
        fc.missing_constructs.len(),
        "duplicate same-mode fmt projections must not duplicate missing_constructs: {:?}",
        fc.missing_constructs
    );
    assert_eq!(
        fc.constructs_total, 2,
        "MiniG has 2 productions (Num, Add), must not double-count to 4: {fc:?}"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Round 15 Opus TDD regressions across lex_prefix ties/GOTO rows, BracketVar passthrough precision, and query/min_hits/fmt corpus minimization"
)]
fn round15_opus_regressions_lex_prefix_passthrough_and_minimization() {
    use kayo_dsl::lang::coverage::CoverageSchema;

    // 1. Lens A P0-1: tied-max walk in `classify_non_accepting_prefix` credits BOTH `comment_0`
    //    and `Num` on `"-x"` with exact CoreEval vs Native parity!
    let dash_spec = r#"
enum E { N(Int) }
tokens DashLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Dash = "--[^\n]*",
    Num: Int = "-?[0-9]+",
}
grammar DashG: DashLex <-> E {
    Num(n) <-> E::N(n);
}
fn check(s: Str) -> Option<E> { DashG_parse_str(s) }
test t_dash { check("-x") }
"#;
    let dash_core = elaborate_spec(dash_spec).expect("dash_spec");
    let dash_schema = std::sync::Arc::new(CoverageSchema::from_program(&dash_core));
    let dash_tests: Vec<_> = dash_core.tests.iter().collect();
    let dash_native = kayo_dsl::lang::compare::evaluate_native_coverage(
        &dash_core,
        &dash_tests,
        &BTreeMap::new(),
    )
    .expect("dash native")
    .expect("dash supported");
    let (_, dash_core_cov) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
        &dash_core,
        dash_tests[0],
        &dash_schema,
        &BTreeMap::new(),
    );
    assert_eq!(
        dash_native[0].1, dash_core_cov,
        "CoreEval vs Native parity mismatch on tied-walk lex_prefix"
    );
    let dash_hits = dash_core_cov.hit_obligation_ids();
    assert!(
        dash_hits.contains("lex_prefix::DashG::comment_0")
            && dash_hits.contains("lex_prefix::DashG::Num"),
        "tied maximal walk on \"-x\" must mark BOTH comment_0 and Num: {dash_hits:?}"
    );

    // 2. Lens A P0-2: GOTO-only state rows must NOT admit unsatisfiable `lex_prefix::GotoG::Q`.
    let goto_spec = r#"
enum R { A(X, Str), B }
enum X { Mk }
tokens QLex {
    #[skip] Ws = "[ \t\r\n]+",
    Q: Str = "'[a-z]*'",
}
grammar GotoG: QLex <-> R {
    R {
        x:X Q(s) <-> R::A(x, s);
        "a" "'" "c" <-> R::B;
    }
    X {
        "a" <-> X::Mk;
    }
}
"#;
    let goto_core = elaborate_spec(goto_spec).expect("goto_spec");
    let goto_schema = CoverageSchema::from_program(&goto_core);
    assert!(
        !goto_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::GotoG::Q"),
        "GOTO-only state must not emit unsatisfiable lex_prefix::GotoG::Q: {:?}",
        goto_schema.static_grammar_negatives
    );

    // 3. Lens B P0-1: `GrammarRhs::BracketVar(v)` must only follow the item bound to `v`
    //    (not dropped nonterminals like `b:Blk`).
    let pass_spec = r#"
enum Root { Rule(Rhs) }
enum Rhs { Val(Int) }
enum Blk { Empty }
tokens PLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar PassG: PLex <-> Root {
    Root { "r" e:RuleEnd <-> Root::Rule(e); }
    RuleEnd -> Rhs { "<->" rhs:Rhs "where" b:Blk ";" <-> rhs; }
    Rhs { Num(n) <-> Rhs::Val(n); }
    Blk { "{" "}" <-> Blk::Empty; }
}
"#;
    let pass_core = elaborate_spec(pass_spec).expect("pass_spec");
    let pass_schema = CoverageSchema::from_program(&pass_core);
    assert!(
        !pass_schema
            .static_syntax_paths
            .iter()
            .any(|(_, child)| child.contains("Blk::")),
        "dropped nonterminal b:Blk in BracketVar pass-through must NOT appear in static_syntax_paths: {:?}",
        pass_schema.static_syntax_paths
    );
    assert!(
        pass_schema
            .static_syntax_paths
            .iter()
            .any(|(p, c)| p == "PassG::Root::Rule" && c == "PassG::Rhs::Val"),
        "bound nonterminal rhs:Rhs in BracketVar pass-through MUST appear in static_syntax_paths: {:?}",
        pass_schema.static_syntax_paths
    );

    // 4. Lens D P1-1 & P1-2: conjunctive `query` + `cases`, `min_hits >= 2`, and sole per-case
    //    formatter witnesses must ALL be pinned (never reported as `zero_marginal_cases`).
    let tmp = std::env::temp_dir().join(format!(
        "kayo-round15-minimization-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("spec")).expect("mkdir spec");
    std::fs::create_dir_all(tmp.join("cases")).expect("mkdir cases");
    let spec = r#"
enum Mini { Num(Int), Add(Mini, Mini) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar MiniG: Lex <-> Mini {
    Num(n) <-> Mini::Num(n);
    a "+" b <-> Mini::Add(a, b);
    precedence { left Mini::Add; }
}
fn eval_src(s: Str) -> Int { 1 }
query always_ok(src: Str) -> Bool { true }
"#;
    std::fs::write(tmp.join("spec/mini.kayo"), spec).expect("write spec");
    std::fs::write(tmp.join("cases/q1.txt"), "1").expect("write q1");
    std::fs::write(tmp.join("cases/q2.txt"), "2").expect("write q2");
    std::fs::write(tmp.join("cases/fmt_sole.txt"), "1 + 2").expect("write fmt_sole");
    let manifest = r#"
[spec]
entry = "spec/mini.kayo"
driver = "source"
eval = "eval_src"
legs = ["core-eval"]

[[projection]]
name = "result"
kind = "end"

[[projection]]
name = "fmt"
kind = "fmt"
grammar = "MiniG"

[oracle]
kind = "none"

[[obligation]]
id = "conjunctive-query"
category = "Core"
description = "query must hold on both q1 and q2"
query = "always_ok"
cases = ["q1", "q2"]

[[program]]
id = "q1"
file = "cases/q1.txt"
expect = "ok:int(1)"

[[program]]
id = "q2"
file = "cases/q2.txt"
expect = "ok:int(1)"

[[program]]
id = "fmt_sole"
file = "cases/fmt_sole.txt"
expect = "ok:int(1)"
"#;
    std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
    let rep = run_audit(
        &tmp.join("hillclimb.toml"),
        &AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: false,
            run_prove: false,
            gate: false,
            ..AuditOptions::default()
        },
    )
    .expect("run_audit round15");
    let min = rep
        .coverage
        .corpus_minimization
        .as_ref()
        .expect("corpus_minimization present");
    assert!(
        min.zero_marginal_cases.is_empty() && min.minimal_spanning_cases.len() == 3,
        "q1/q2 (conjunctive query) and fmt_sole (sole Mini::Add formatter witness) must ALL be pinned: {min:?}"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Round 16 Opus TDD regressions across 2-scalar comment shadowing, tied ws_comment_overlap, GOTO lr_error subsumption, law_antecedent standing, and mixed-criteria minimization"
)]
fn round16_opus_regressions_grammar_negatives_standing_and_mixed_criteria() {
    use kayo_dsl::lang::audit::patterns::{
        WaiverScope, WaiverSpec, WaiverStanding, compute_corpus_minimization,
        reconcile_waivers_with_fmt_mode,
    };
    use kayo_dsl::lang::audit::review::{CaseReviewInfo, CaseReviewStatus};
    use kayo_dsl::lang::audit::{CaseAuditEntry, ObligationRow, ProofLawRow, ProofLeanRow};
    use kayo_dsl::lang::coverage::CoverageSchema;

    // 1. Lens A P0-3: comment `<!--...-->` whose 1-byte `<` is blocked by `guard_1b` AND whose
    //    2-byte `<!` is shadowed by literal `"<!"` must NOT emit `lex_prefix::G2::comment_0`.
    let html_cmt_spec = r#"
enum R { A(List<T>) }
enum T { Bang }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] HtmlCmt = "<!--[^>]*-->",
}
grammar G2: L <-> R {
    R { "<" xs:T* <-> R::A(xs); }
    T { "<!" <-> T::Bang; }
}
"#;
    let html_core = elaborate_spec(html_cmt_spec).expect("html_cmt_spec");
    let html_schema = CoverageSchema::from_program(&html_core);
    assert!(
        !html_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lex_prefix::G2::comment_0"),
        "2-scalar shadowed comment must not emit lex_prefix::G2::comment_0: {:?}",
        html_schema.static_grammar_negatives
    );

    // 2. Lens A P0-4: tied `ws_comment_overlap` between `Line` and `Doc` must credit BOTH
    //    `comment_0` and `comment_1` identically in CoreEval and Native!
    let doc_cmt_spec = r#"
enum E { N(Int) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Line = "[ \t]*//[^\n]*",
    #[skip] Doc = "[ \t]*///[^\n]*",
    Num: Int = "[0-9]+",
}
grammar DocG: L <-> E {
    Num(n) <-> E::N(n);
}
fn check(s: Str) -> Option<E> { DocG_parse_str(s) }
test t_doc { check("  /// hello\n1") }
"#;
    let doc_core = elaborate_spec(doc_cmt_spec).expect("doc_cmt_spec");
    let doc_schema = std::sync::Arc::new(CoverageSchema::from_program(&doc_core));
    let doc_tests: Vec<_> = doc_core.tests.iter().collect();
    let doc_native = kayo_dsl::lang::compare::evaluate_native_coverage(
        &doc_core,
        &doc_tests,
        &BTreeMap::new(),
    )
    .expect("doc native")
    .expect("doc supported");
    let (_, doc_core_cov) = kayo_dsl::lang::core_eval::eval_test_with_shared_schema(
        &doc_core,
        doc_tests[0],
        &doc_schema,
        &BTreeMap::new(),
    );
    assert_eq!(
        doc_native[0].1, doc_core_cov,
        "CoreEval vs Native parity mismatch on tied ws_comment_overlap"
    );
    let doc_hits = doc_core_cov.hit_obligation_ids();
    assert!(
        doc_hits.contains("tok_boundary::DocG::comment_0::ws_comment_overlap")
            && doc_hits.contains("tok_boundary::DocG::comment_1::ws_comment_overlap"),
        "tied ws_comment_overlap must credit both comment_0 and comment_1: {doc_hits:?}"
    );

    // 3. Lens A P0-5: GOTO-only state entered on `Num` re-lexed by wider active token `Word`
    //    must NOT emit unsatisfiable `lr_error::G1::M`.
    let relex_spec = r#"
enum S { A(M), B(E, Int) }
enum M { Mk(E, F) }
enum E { Mk(X) }
enum X { Mk }
enum F { W(Str) }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Word: Str = "[a-z0-9]+",
}
grammar G1: L <-> S {
    S {
        "a" m:M <-> S::A(m);
        "b" e:E Num(n) <-> S::B(e, n);
    }
    M { e:E f:F <-> M::Mk(e, f); }
    E { x:X <-> E::Mk(x); }
    X { "x" <-> X::Mk; }
    F { Word(w) <-> F::W(w); }
}
"#;
    let relex_core = elaborate_spec(relex_spec).expect("relex_spec");
    let relex_schema = CoverageSchema::from_program(&relex_core);
    assert!(
        !relex_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lr_error::G1::M"),
        "GOTO-only state whose entering lookahead Num is subsumed by active Word must not emit lr_error::G1::M: {:?}",
        relex_schema.static_grammar_negatives
    );

    // 4. Lens D P0-1: `law_antecedent::L` must NOT get `WaiverStanding::Proved` via Lean (no
    //    vacuity check) OR via a different proved law on the same machine!
    let vac_standing_spec = r"
fn pos(x: Int) -> Bool { x > 0 }
machine M {
    tapes { x: Int }
    rule inc { x: v => v + 1, }
}
law vac_expr: forall x: Int . { (x > 0 && x < 0 && pos(x)) ==> (x == 1) };
law step_vac: forall [s1, s2] in M::steps . { (s1.tapes.x > 0 && s1.tapes.x < 0) ==> (s2.tapes.x >= 0) };
law other_m_law: forall x: Int . { x == x };
";
    let vs_core = elaborate_spec(vac_standing_spec).expect("vac_standing_spec");
    let lean_vac = vec![ProofLeanRow {
        case_id: "spec".to_owned(),
        theorem_name: "vac_expr".to_owned(),
        kind: "user-theorem".to_owned(),
        status: "proved".to_owned(),
        zero_sorry: true,
        domain: Vec::new(),
    }];
    let z3_other = vec![ProofLawRow {
        case_id: "spec".to_owned(),
        law_name: "other_m_law".to_owned(),
        status: "proved".to_owned(),
        discharge: None,
        detail: "proved".to_owned(),
    }];
    let vs_u: BTreeSet<String> = [
        "law_antecedent::vac_expr".to_owned(),
        "law_antecedent::step_vac".to_owned(),
    ]
    .into_iter()
    .collect();
    let (_, vs_rows, _) = reconcile_waivers_with_fmt_mode(
        &vs_core,
        &[
            WaiverSpec {
                scope: WaiverScope::Item,
                item: Some("law_antecedent::vac_expr".to_owned()),
                reason: "lean only, z3 did not verify".to_owned(),
                law: Some("vac_expr".to_owned()),
                ..WaiverSpec::default()
            },
            WaiverSpec {
                scope: WaiverScope::Item,
                item: Some("law_antecedent::step_vac".to_owned()),
                reason: "cites different law".to_owned(),
                law: Some("other_m_law".to_owned()),
                ..WaiverSpec::default()
            },
        ],
        &vs_u,
        &BTreeSet::new(),
        &z3_other,
        &lean_vac,
        &[],
        &BTreeMap::new(),
        None,
    );
    assert!(
        vs_rows.iter().all(|r| r.standing != WaiverStanding::Proved),
        "law_antecedent waivers must never get Proved without a Z3 proved row for the waived law itself: {vs_rows:?}"
    );

    // 5. Lens D P1-2: mixed-criteria obligation (`fmt_pattern` + `refusal`) must pin BOTH witnesses.
    let mk = |id: &str| CaseAuditEntry {
        id: id.to_owned(),
        path: format!("cases/{id}.txt"),
        group_key: "cases".to_owned(),
        group_label: "cases".to_owned(),
        description: String::new(),
        outcome_kind: "holds".to_owned(),
        outcome_summary: "holds".to_owned(),
        legs: agreeing_core_eval(),
        parity_ok: true,
        mutants_killed: Vec::new(),
        mutants_survived: Vec::new(),
        rule_hits: BTreeMap::new(),
        review: CaseReviewInfo {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        },
        source: String::new(),
    };
    let mix_cases = vec![mk("r1"), mk("f1")];
    let mix_obls = vec![ObligationRow {
        id: "mixed".to_owned(),
        category: "Core".to_owned(),
        description: "fmt_pattern + refusal".to_owned(),
        reached: true,
        matched: vec![
            "fmt_pattern:P@f1".to_owned(),
            "refusal:E1 (r1)".to_owned(),
        ],
        missing: Vec::new(),
        witness_cases: vec!["f1".to_owned(), "r1".to_owned()],
        pin_all_witnesses: false,
    }];
    let mix_min = compute_corpus_minimization(
        &mix_cases,
        &BTreeMap::new(),
        &mix_obls,
        &[],
        &BTreeMap::from([("E1".to_owned(), vec!["r1".to_owned()])]),
        &BTreeMap::new(),
    );
    assert!(
        mix_min.zero_marginal_cases.is_empty() && mix_min.minimal_spanning_cases.len() == 2,
        "mixed-criteria obligation must pin both refusal witness r1 and fmt_pattern witness f1: {mix_min:?}"
    );
}

#[test]
fn round17_opus_audit_regressions() {
    use kayo_lang_eval::lang::grammar_lr::compile_token_dfa;
    use kayo_lang_verify::lang::prove::{
        ProofLawRow, ProofLeanRow, WaiverTarget, is_law_proved_for_waiver_kind,
    };

    // 1. Lens C P0-1: A user-authored `Steps` law whose name collides with a generic auto-emitted
    //    Lean structural theorem (`M_step_sound`, kind `"step-soundness"`) must NOT bypass Z3 I-8
    //    `_init`/`_base` and earn `Proved` from the generic Lean row.
    let collide_spec = r"
machine M {
    tapes { x: Int }
    rule inc { x: v => v + 1, }
}
law M_step_sound: forall [s1, s2] in M::steps . { s2.tapes.x >= s1.tapes.x };
";
    let collide_core = elaborate_spec(collide_spec).expect("collide_spec");
    let generic_lean = vec![ProofLeanRow {
        case_id: "spec".to_owned(),
        theorem_name: "M_step_sound".to_owned(),
        kind: "step-soundness".to_owned(),
        status: "proved".to_owned(),
        zero_sorry: true,
        domain: Vec::new(),
    }];
    let z3_steps_no_init = vec![ProofLawRow {
        case_id: "spec".to_owned(),
        law_name: "M_step_sound".to_owned(),
        status: "proved".to_owned(),
        discharge: None,
        detail: "proved".to_owned(),
    }];
    assert!(
        !is_law_proved_for_waiver_kind(
            &collide_core,
            "M_step_sound",
            WaiverTarget::Machine("M"),
            &z3_steps_no_init,
            &generic_lean,
        ),
        "generic Lean step-soundness row must not mask user Steps law M_step_sound or bypass I-8 _init"
    );

    // 2. Lens A P0-1: Proper-prefix re-lexing (`Num = [0-9]+` vs `Digit = [0-9]`) and literal
    //    prefix re-lexing (`"=="` vs `"="`) in GOTO-only states must NOT emit unsatisfiable
    //    `lr_error::G::M`.
    let prefix_relex_spec = r#"
enum S { A(M), B(E, Int), C(E) }
enum M { Mk(E, F) }
enum E { Mk(X) }
enum X { Mk }
enum F { D(Str), Eq }
tokens L {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Digit: Str = "[0-9]",
}
grammar G1: L <-> S {
    S {
        "a" m:M <-> S::A(m);
        "b" e:E Num(n) <-> S::B(e, n);
        "c" e:E "==" <-> S::C(e);
    }
    M { e:E f:F <-> M::Mk(e, f); }
    E { x:X <-> E::Mk(x); }
    X { "x" <-> X::Mk; }
    F {
        Digit(d) <-> F::D(d);
        "=" <-> F::Eq;
    }
}
"#;
    let prefix_core = elaborate_spec(prefix_relex_spec).expect("prefix_relex_spec");
    let prefix_schema = CoverageSchema::from_program(&prefix_core);
    assert!(
        !prefix_schema
            .static_grammar_negatives
            .iter()
            .any(|id| id == "lr_error::G1::M"),
        "GOTO-only state whose lookaheads are prefix-subsumed must not emit lr_error::G1::M: {:?}",
        prefix_schema.static_grammar_negatives
    );

    // 4. Lens A P0-2: Rust `compile_token_dfa` enforces the exact portable Kayo token-regex
    //    dialect (ASCII `(?i)` / `\d` / `\w`, Unicode `\s`, `(?<name>...)`, rejecting non-portable
    //    PCRE/Unicode features).
    let dfa_named = compile_token_dfa(r"(?<n>a)b").expect("named group (?<n>...)");
    assert_eq!(dfa_named.longest_prefix("ab"), Some(2));

    let dfa_ci_neg = compile_token_dfa(r"(?i)[^k]").expect("(?i)[^k]");
    assert_eq!(dfa_ci_neg.longest_prefix("k"), None);
    assert_eq!(dfa_ci_neg.longest_prefix("K"), None);
    assert_eq!(
        dfa_ci_neg.longest_prefix("\u{212A}"),
        Some("\u{212A}".len()),
        "ASCII-only (?i)[^k] must accept Kelvin sign U+212A consistently with eval_base.kayo"
    );

    for bad in [
        r"\p{L}",
        r"[[:alpha:]]",
        r"\u0041",
        r"\x{41}",
        r"(?m)a",
        r"(?x)a",
        r"(?U)a",
        r"(?-u)a",
        r"[a-z&&b]",
        r"a{300}",
    ] {
        assert!(
            compile_token_dfa(bad).is_err(),
            "compile_token_dfa must reject non-portable regex `{bad}`"
        );
    }
}

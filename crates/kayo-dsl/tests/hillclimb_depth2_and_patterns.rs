#![forbid(unsafe_code)]
//! Comprehensive meta-test suite pinning Invariants I-1..I-8, 2D formatter/grammar coverage,
//! depth-2 semantic coverage, unified waivers, and pattern matching.

use std::collections::{BTreeMap, BTreeSet};

use kayo_dsl::lang::audit::patterns::{
    FmtPatternSpec, FmtTokenMatcher, HubEdges, WaiverScope, WaiverSpec, WaiverStanding,
    build_obligation_leg_matrix, evaluate_query_obligation, match_fmt_pattern_in_kayo_source,
    reconcile_waivers, uncovered_obligations_for_fuzzing, validate_obligation_query_for_driver,
};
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
use kayo_dsl::lang::depset::{Fmt2dCacheEntry, eval_program_rich_coverage_cached};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::prove::{
    RuleWindowProofStatus, check_rule_window_reachability, is_law_proved_for_waiver,
    prove_core_laws_with_z3, z3_available,
};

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
    let tc = ToolchainId::dev();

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
        directive: Some("block".to_owned()),
        token: Some(FmtTokenMatcher {
            leading: vec!["newline_block_comment".to_owned()],
            ..FmtTokenMatcher::default()
        }),
        ..FmtPatternSpec::default()
    };
    assert!(match_fmt_pattern_in_kayo_source(sample_kayo, &pat_newline_block));

    let pat_trailing_off = FmtPatternSpec {
        id: "pat-trailing-off".to_owned(),
        token: Some(FmtTokenMatcher {
            text: Some(";".to_owned()),
            trailing: vec!["fmt_off_trailing".to_owned()],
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
query has_let(src: Str) -> Bool { Str::starts_with(src, "let ") }
query trace_only(tr: Trace<M>) -> Bool { tr.last.tapes.x == 0 }
"#;
    let q_core = elaborate_spec(q_spec).expect("elaborate query spec");

    assert!(validate_obligation_query_for_driver(&q_core, "has_let", "source").is_ok());
    assert!(
        validate_obligation_query_for_driver(&q_core, "trace_only", "source").is_err(),
        "Trace<M> query must be statically rejected on outcome-only driver `source`"
    );
    assert!(validate_obligation_query_for_driver(&q_core, "trace_only", "kayo-tests").is_ok());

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
        },
        ObligationRow {
            id: "ob-c2".to_owned(),
            category: "cat".to_owned(),
            description: String::new(),
            reached: true,
            matched: vec!["case:c2".to_owned()],
            missing: Vec::new(),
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

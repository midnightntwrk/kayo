#![forbid(unsafe_code)]
//! Integration tests for `.kayo` `FLOW.toml` external oracle adapters, mutation killing,
//! live Z3 verification (`law`, `M::steps`, rule guard disjointness, checked-arithmetic bounds),
//! and isolation of unproved laws from KORE simplification.

use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_leg};
use kayo_dsl::lang::flow::{
    KayoFlowMutationInput, is_kayo_flow_manifest, run_kayo_flow, run_kayo_flow_mutations,
};
use kayo_dsl::lang::prove::{
    LawProofStatus, OverlapZ3Status, prove_core_laws_with_z3, z3_available,
};
use kayo_dsl::lang::{compile_spec, elaborate_spec};
use kayo_kore::{parse_definition, validate_definition};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_test_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-flow-test-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn flow_kayo_tests_with_external_jsonl_oracle_and_mutations() {
    let dir = temp_test_dir("jsonl");
    let spec_path = dir.join("arith.kayo");
    fs::write(
        &spec_path,
        r"
fn double_plus_one(x: Int) -> Int {
    x * 2 + 1
}

test case_five {
    double_plus_one(5)
}

test case_zero {
    double_plus_one(0)
}
",
    )
    .expect("write spec");

    let flow_path = dir.join("FLOW.toml");
    fs::write(
        &flow_path,
        r#"
[spec]
entry = "arith.kayo"
driver = "kayo-tests"
legs = ["core-eval"]

[oracle]
kind = "command"
cmd = ["sh", "-c", "read line; case \"$line\" in *case_five*) printf '{\"outcome\":\"finished:int(11)\"}\\n' ;; *) printf '{\"outcome\":\"finished:int(1)\"}\\n' ;; esac"]

[[program]]
id = "case_five"
file = "case_five"

[[program]]
id = "case_zero"
file = "case_zero"
"#,
    )
    .expect("write FLOW.toml");

    assert!(is_kayo_flow_manifest(&flow_path));
    let (manifest, loaded, report) =
        run_kayo_flow(&flow_path, Some(&[CompareLeg::CoreEval]), None).expect("run flow");
    assert!(report.is_clean(), "{}", report.render_text());
    assert_eq!(report.holds, 2);

    let mut overrides = BTreeMap::new();
    let mutated = fs::read_to_string(&spec_path)
        .expect("read spec")
        .replace("x * 2 + 1", "x * 2 + 2");
    overrides.insert(spec_path.canonicalize().unwrap_or(spec_path), mutated);
    let mut_report = run_kayo_flow_mutations(
        &manifest,
        &loaded,
        &report,
        &[KayoFlowMutationInput {
            id: "wrong-offset".to_owned(),
            misunderstanding: "wrong offset".to_owned(),
            expect_survive: false,
            overrides,
        }],
        Some(&[CompareLeg::CoreEval]),
        false,
    )
    .expect("run mutations");
    assert_eq!(mut_report.killed, 1, "{}", mut_report.render_text());
    assert_eq!(mut_report.does_not_hold, 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn z3_prove_valid_and_refuted_laws() {
    if !z3_available() {
        eprintln!("skipping z3_prove_valid_and_refuted_laws: `z3` binary not on PATH");
        return;
    }

    let src = r"
fn my_abs(x: Int) -> Int {
    if x < 0 { 0 - x } else { x }
}

fn my_max(a: Int, b: Int) -> Int {
    if a >= b { a } else { b }
}

law abs_nonneg: forall x: Int. my_abs(x) >= 0;
law abs_in_range: forall x: Int. x >= -170141183460469231731687303715884105727 ==> my_abs(x) >= 0;
law max_ge_lhs: forall a: Int, b: Int. my_max(a, b) >= a;
law u8_wrap_comm: forall a: U8, b: U8. U8::wrapping_add(a, b) == U8::wrapping_add(b, a);
law false_claim: forall x: Int. x + 1 == x + 2;
";
    let core = elaborate_spec(src).expect("elaborate");
    let report = prove_core_laws_with_z3(&core).expect("prove with z3");

    assert_eq!(report.total, 5, "{}", report.render_text());
    assert_eq!(report.proved, 4, "{}", report.render_text());
    assert_eq!(report.refuted, 1, "{}", report.render_text());
    assert_eq!(report.unknown, 0, "{}", report.render_text());

    {
        let name = "false_claim";
        let law = report.laws.iter().find(|l| l.name == name).expect(name);
        assert_eq!(law.status, LawProofStatus::Refuted);
        assert!(law.detail.is_some());
    }
}

#[test]
fn z3_prove_machine_steps_inductive_laws_overlaps_and_bounds() {
    if !z3_available() {
        eprintln!("skipping z3_prove_machine_steps_inductive_laws_overlaps_and_bounds: no `z3`");
        return;
    }

    let valid_src = fs::read_to_string(
        repo_root().join("semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo"),
    )
    .expect("read corpus 17");
    let valid_src = valid_src
        + r"
fn total(a: Int, b: Int) -> Int { a + b }
law wide_conservation_and_progress:
    forall [s1, s2] in TokenBank::steps.
        total(U64::to_int(s1.tapes.alice), U64::to_int(s1.tapes.bob)) == total(U64::to_int(s2.tapes.alice), U64::to_int(s2.tapes.bob))
        && s2.tapes.gas < s1.tapes.gas;
";
    let valid_core = elaborate_spec(&valid_src).expect("elaborate corpus 17");
    let valid_report = prove_core_laws_with_z3(&valid_core).expect("prove corpus 17");
    assert_eq!(valid_report.refuted, 1, "{}", valid_report.render_text());
    assert_eq!(valid_report.laws[0].name, "conservation_and_progress");
    assert_eq!(valid_report.laws[0].status, LawProofStatus::Refuted);
    assert_eq!(valid_report.laws[1].status, LawProofStatus::Proved);
    assert_eq!(valid_report.proved, 1, "{}", valid_report.render_text());
    assert_eq!(
        valid_report.bounds_safe,
        2,
        "{}",
        valid_report.render_text()
    );
    assert_eq!(
        valid_report.bounds_warnings.len(),
        1,
        "expected bob + 1 overflow warning at u64::MAX: {}",
        valid_report.render_text()
    );

    let buggy_src = fs::read_to_string(
        repo_root().join("semantics/kayo-lang/corpus/30-refuse-law-violated.kayo"),
    )
    .expect("read corpus 30");
    let buggy_core = elaborate_spec(&buggy_src).expect("elaborate corpus 30");
    let buggy_report = prove_core_laws_with_z3(&buggy_core).expect("prove corpus 30");
    assert!(!buggy_report.is_clean(), "{}", buggy_report.render_text());
    assert_eq!(buggy_report.refuted, 1, "{}", buggy_report.render_text());
    assert!(
        buggy_report.laws[0]
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("BuggyBank::inflate_transfer")),
        "{}",
        buggy_report.render_text()
    );
}

#[test]
fn z3_guard_disjointness_overlap_and_function_bounds() {
    if !z3_available() {
        return;
    }
    let guard_src = r"
fn safe_sub(a: U8, b: U8) -> U8 requires a >= b {
    a - b
}

fn unsafe_add(a: U8, b: U8) -> U8 {
    a + b
}

machine DisjointGuards {
    tapes { x: U64 }
    rule low  { x: n => n + 1 } where { requires n < 10; }
    rule mid  { x: n => n + 2 } where { requires n >= 10 && n < 20; }
    rule high { x: n => n - 1 } where { requires n >= 20; }
}

machine OverlappingGuards {
    tapes { x: U64 }
    rule a { x: n => n + 1 } where { requires n <= 10; }
    rule b { x: n => n - 1 } where { requires n >= 10; }
}
";
    let guard_core = elaborate_spec(guard_src).expect("elaborate guard_src");
    let guard_report = prove_core_laws_with_z3(&guard_core).expect("prove guard_src");

    // DisjointGuards pairs must all be proven Disjoint by Z3!
    let disjoint_entries: Vec<_> = guard_report
        .overlaps
        .iter()
        .filter(|o| o.machine == "DisjointGuards")
        .collect();
    assert!(
        !disjoint_entries.is_empty(),
        "{}",
        guard_report.render_text()
    );
    for entry in &disjoint_entries {
        assert_eq!(
            entry.status,
            OverlapZ3Status::Disjoint,
            "{}",
            guard_report.render_text()
        );
    }

    // OverlappingGuards (n <= 10 vs n >= 10) must be flagged Overlapping at n = 10!
    let overlap_entry = guard_report
        .overlaps
        .iter()
        .find(|o| o.machine == "OverlappingGuards")
        .expect("OverlappingGuards entry");
    assert_eq!(
        overlap_entry.status,
        OverlapZ3Status::Overlapping,
        "{}",
        guard_report.render_text()
    );

    // safe_sub is proven safe, unsafe_add triggers a bounds warning!
    assert!(
        guard_report.bounds_safe >= 1,
        "expected safe_sub proven overflow-free: {}",
        guard_report.render_text()
    );
    assert!(
        guard_report
            .bounds_warnings
            .iter()
            .any(|w| w.location == "fn unsafe_add"),
        "expected unsafe_add bounds warning: {}",
        guard_report.render_text()
    );
}

#[test]
fn symbolic_backend_evaluates_laws_without_assuming_them() {
    let src = r"
fn enc(x: Int) -> Int { x + 7 }
fn dec(x: Int) -> Int { x - 7 }
fn add2(a: Int, b: Int) -> Int { a + b }

law dec_enc_id: forall x: Int. dec(enc(x)) == x;

law add2_comm: forall a: Int, b: Int. add2(a, b) == add2(b, a);

test smoke {
    (dec_enc_id(42), add2_comm(2, 3))
}
";
    let compiled = compile_spec(src).expect("compile spec");
    let kore_file = compiled
        .symbolic
        .files
        .iter()
        .find(|f| {
            Path::new(&f.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
        })
        .expect("emitted kore file");

    assert!(!kore_file.contents.contains("simplification{}()"));
    assert_eq!(
        evaluate_leg(CompareLeg::Symbolic, src),
        CanonicalOutcome::Finished {
            value: "tuple(bool(true), bool(true))".into()
        }
    );

    let def = parse_definition(&kore_file.contents).expect("parse emitted KORE");
    validate_definition(&def).expect("validate emitted KORE");
}

#[test]
fn z3_distinguishes_corpus_47_disjoint_guards_from_sum_overflow() {
    if !z3_available() {
        eprintln!("skipping z3_proves_corpus_47: `z3` binary not on PATH");
        return;
    }
    let src = fs::read_to_string(
        repo_root().join("semantics/kayo-lang/corpus/47-z3-disjoint-guards-and-law.kayo"),
    )
    .expect("read corpus 47");
    let src = src
        + r"
fn total(x: Int, y: Int) -> Int { x + y }
law wide_sum_conserved:
    forall [s1, s2] in DisjointStepper::steps.
        total(U64::to_int(s1.tapes.x), U64::to_int(s1.tapes.y)) == total(U64::to_int(s2.tapes.x), U64::to_int(s2.tapes.y))
        && s2.tapes.fuel < s1.tapes.fuel;
";
    let core = elaborate_spec(&src).expect("elaborate corpus 47");
    let report = prove_core_laws_with_z3(&core).expect("prove corpus 47 with Z3");
    assert_eq!(report.laws.len(), 2, "{}", report.render_text());
    assert_eq!(report.laws[0].name, "sum_conserved");
    assert_eq!(report.laws[0].status, LawProofStatus::Refuted);
    assert_eq!(
        report.laws[1].status,
        LawProofStatus::Proved,
        "{}",
        report.render_text()
    );
    assert!(
        report
            .overlaps
            .iter()
            .any(|o| o.status == OverlapZ3Status::Disjoint),
        "expected Z3-proved disjoint rule pair in corpus 47:\n{}",
        report.render_text()
    );
    assert!(
        report
            .overlaps
            .iter()
            .all(|o| o.status == OverlapZ3Status::Disjoint),
        "unexpected overlap in corpus 47:\n{}",
        report.render_text()
    );
}

#[test]
fn external_semantics_flow_manifests_hold() {
    let Ok(ext_root) = std::env::var("KAYO_EXTERNAL_SEMANTICS_DIR") else {
        return;
    };
    let sem_root = PathBuf::from(ext_root);
    if !sem_root.exists() {
        return;
    }

    for (spec, min_cases) in [
        ("evm", 19_usize),
        ("mir", 12_usize),
        ("gameboy-mini", 1_usize),
        ("wasm", 520_usize),
    ] {
        let flow = sem_root.join(spec).join("hillclimb.toml");
        if !flow.exists() {
            continue;
        }
        let (_, _, report) = run_kayo_flow(&flow, Some(&[CompareLeg::CoreEval]), None)
            .unwrap_or_else(|e| panic!("run {}: {e}", flow.display()));
        assert!(report.is_clean(), "{}", report.render_text());
        assert!(
            report.holds >= min_cases,
            "{}: expected at least {min_cases} holds, got {}",
            flow.display(),
            report.holds
        );
    }
}

#[test]
#[expect(clippy::too_many_lines, reason = "tests all rows of the Z3 pure-function UF soundness truth table")]
fn z3_pure_function_uf_soundness_truth_table() {
    if !z3_available() {
        return;
    }
    let src = r"
fn byte_or(s: Str, i: U64) -> Int {
    match Str::byte_at(s, i) {
        Option::Some(b) => U8::to_int(b),
        Option::None => 0,
    }
}

fn is_ident_start(b: Int) -> Bool {
    (b >= 97 && b <= 122) || (b >= 65 && b <= 90) || b == 95
}

fn count_spaces(s: Str, i: U64) -> U64 {
    if i < Str::len(s) && byte_or(s, i) == 32 {
        count_spaces(s, i + 1)
    } else {
        i
    }
}

fn peek_top(xs: List<U64>) -> U64 {
    let n = List::len(xs);
    if n <= 0 { 0 } else { List::get_or(xs, n - 1, 0) }
}

machine UfDisjointScanner {
    tapes { src: Str, pos: U64, indents: List<U64>, at_bol: Bool }
    states { Scanning, terminal Eof }

    rule bol_indent: Scanning -> Scanning { src: s, pos: p => next_i, indents: st, at_bol: true => false } where {
        requires p < Str::len(s);
        let next_i = count_spaces(s, p);
        requires next_i < Str::len(s) && byte_or(s, next_i) != 10 && next_i - p > peek_top(st);
    }
    rule bol_dedent: Scanning -> Scanning { src: s, pos: p, indents: st, at_bol: true } where {
        requires p < Str::len(s);
        let next_i = count_spaces(s, p);
        requires next_i < Str::len(s) && byte_or(s, next_i) != 10 && next_i - p < peek_top(st);
    }
    rule bol_blank: Scanning -> Scanning { src: s, pos: p => next_i + 1, at_bol: true } where {
        requires p < Str::len(s);
        let next_i = count_spaces(s, p);
        requires next_i < Str::len(s) && byte_or(s, next_i) == 10;
    }
    rule colon: Scanning -> Scanning { src: s, pos: p => p + 1, at_bol: false } where {
        requires p < Str::len(s) && byte_or(s, p) == 58;
    }
    rule word: Scanning -> Scanning { src: s, pos: p => p + 1, at_bol: false } where {
        requires p < Str::len(s) && is_ident_start(byte_or(s, p));
    }
    rule eof_done: Scanning -> Eof { src: s, pos: p } where {
        requires p >= Str::len(s);
    }
}

// Actually overlapping UF pair -> MUST return Unknown (NEVER Disjoint, NEVER spurious Overlapping!)
machine UfNonDisjoint {
    tapes { src: Str, pos: U64 }
    rule r1 { src: s, pos: p => p + 1 } where { requires byte_or(s, p) >= 50; }
    rule r2 { src: s, pos: p => p + 2 } where { requires byte_or(s, p) <= 60; }
}

// Exact pure-Int overlapping pair -> MUST still return Overlapping!
machine ExactOverlap {
    tapes { x: Int }
    rule a { x: v => v + 1 } where { requires v >= 0; }
    rule b { x: v => v + 2 } where { requires v <= 10; }
}

test t { 0 }
";
    let core = elaborate_spec(src).expect("elaborate UF truth table spec");
    let report = prove_core_laws_with_z3(&core).expect("run z3");

    let scanner_ovs: Vec<_> = report
        .overlaps
        .iter()
        .filter(|o| o.machine == "UfDisjointScanner")
        .collect();
    assert!(
        !scanner_ovs.is_empty(),
        "expected Z3 overlap checks on UfDisjointScanner"
    );
    assert!(
        scanner_ovs
            .iter()
            .all(|o| o.status == OverlapZ3Status::Disjoint),
        "every UfDisjointScanner rule pair must be proved Disjoint via UF:\n{}",
        report.render_text()
    );

    let uf_overlap = report
        .overlaps
        .iter()
        .find(|o| o.machine == "UfNonDisjoint")
        .expect("UfNonDisjoint pair");
    assert_eq!(
        uf_overlap.status,
        OverlapZ3Status::Unknown,
        "SAT under UF must return Unknown (never Disjoint, never fake Overlapping)"
    );

    let exact_overlap = report
        .overlaps
        .iter()
        .find(|o| o.machine == "ExactOverlap")
        .expect("ExactOverlap pair");
    assert_eq!(
        exact_overlap.status,
        OverlapZ3Status::Overlapping,
        "exact pure-Int overlap must still report Overlapping"
    );
}

#![forbid(unsafe_code)]
//! Structural `mutual` blocks of the Lean emitter, built and audited with Lean.

use super::TypeCtx;
use crate::lang::analyze::{BounceReason, lean_structural_shape_check};
use crate::lang::backend::lean::audit::{self, AuditPolicy, Mode, PERMITTED_AXIOMS};
use crate::lang::backend::lean::{LeanBackend, TOOLCHAIN, emit_lean_spec};
use crate::lang::core_ir::{CoreProgram, LeanStructuralScc};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Three functions over a recursive `enum` and its nested `List`, two of which propagate `Err`.
const CHECKER: &str = "pub enum Ex { Leaf(Bool), Not(Ex), All(List<Ex>), Both(Ex, Ex) }
pub fn ok(e: Ex) -> Result<Bool, Str> {
    match e {
        Ex::Leaf(b) => if b { Result::Ok(true) } else { Result::Err(\"leaf\") },
        Ex::Not(x) => { let v = ok(x)?; Result::Ok(v) },
        Ex::All(xs) => ok_all(xs),
        Ex::Both(a, b) => { let _ = ok(a)?; ok_right(b) },
    }
}
pub fn ok_all(es: List<Ex>) -> Result<Bool, Str> {
    match es {
        [] => Result::Ok(true),
        [h, t @ ..] => { let _ = ok(h)?; ok_all(t) },
    }
}
pub fn ok_right(e: Ex) -> Result<Bool, Str> {
    match e {
        Ex::Both(_, b) => ok(b),
        Ex::Not(x) => ok_right(x),
        _ => Result::Ok(true),
    }
}
test t { ok(Ex::Not(Ex::Leaf(true))) }
";

/// No function of [`CHECKER`] refuses, by the functional induction principle of its block.
const PROOF: &str = "module
public import Spec

namespace KayoSpec

public theorem ok_never_refuses :
    (∀ e, ∃ r, __kayo_fn_ok e = .ok r) ∧ (∀ e, ∃ r, __kayo_fn_ok_right e = .ok r) ∧
      ∀ es, ∃ r, __kayo_fn_ok_all es = .ok r := by
  refine kayo_ok_right_mutual_induct (fun e => ∃ r, __kayo_fn_ok e = .ok r)
    (fun e => ∃ r, __kayo_fn_ok_right e = .ok r) (fun es => ∃ r, __kayo_fn_ok_all es = .ok r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b
    rw [__kayo_fn_ok.eq_def]
    cases b <;> exact ⟨_, rfl⟩
  · intro x ⟨r, h⟩
    rw [__kayo_fn_ok.eq_def]
    simp only [h]
    cases r <;> exact ⟨_, rfl⟩
  · intro xs ⟨r, h⟩
    rw [__kayo_fn_ok.eq_def]
    simp only [h]
    exact ⟨_, rfl⟩
  · intro a b ⟨r, h⟩ ⟨s, k⟩
    rw [__kayo_fn_ok.eq_def]
    simp only [h, k]
    cases r <;> exact ⟨_, rfl⟩
  · intro a b ⟨r, h⟩
    rw [__kayo_fn_ok_right.eq_def]
    exact ⟨r, h⟩
  · intro x ⟨r, h⟩
    rw [__kayo_fn_ok_right.eq_def]
    exact ⟨r, h⟩
  · intro t notBoth notNot
    rw [__kayo_fn_ok_right.eq_def]
    cases t with
    | Both a b => exact (notBoth a b rfl).elim
    | Not x => exact (notNot x rfl).elim
    | _ => exact ⟨_, rfl⟩
  · rw [__kayo_fn_ok_all.eq_def]
    exact ⟨_, rfl⟩
  · intro h t ⟨r, hh⟩ ⟨s, ht⟩
    rw [__kayo_fn_ok_all.eq_def]
    simp only [hh, ht]
    cases r <;> exact ⟨_, rfl⟩

end KayoSpec
";

const EX: &str = "pub struct Wrap { inner: Ex }
pub enum Ex { Leaf(Bool), Not(Ex), All(List<Ex>), W(Wrap) }
";

/// Components that the checked recursion classes accept and that fall back to the fuel
/// dispatcher, each with the rule it breaks.
const FALLBACKS: [(&str, &str); 5] = [
    (
        "rule 7: a member calls a fuel-bounded function",
        "partial fn spin(n: Int) -> Int { if n <= 0 { 0 } else { spin(n - 1) } }
fn a(e: Ex) -> Int { match e { Ex::Not(x) => b(x), _ => spin(1) } }
fn b(e: Ex) -> Int { match e { Ex::Not(x) => a(x), _ => 0 } }
",
    ),
    (
        "rule 4: a call inside List::fold",
        "fn a(e: Ex) -> Int { match e { Ex::All(xs) => List::fold(xs, 0, |acc, x| acc + b(x)), _ => 0 } }
fn b(e: Ex) -> Int { match e { Ex::Not(x) => a(x), _ => 1 } }
",
    ),
    (
        "rules 5 and 6: a field access as the decreasing argument",
        "fn a(e: Ex) -> Int { match e { Ex::W(w) => b(w.inner), _ => 0 } }
fn b(e: Ex) -> Int { match e { Ex::Not(x) => a(x), _ => 1 } }
",
    ),
    (
        "rule 2: the body is not a match on the decreasing parameter",
        "fn a(e: Ex) -> Int { if e == Ex::Leaf(true) { 0 } else { match e { Ex::Not(x) => b(x), _ => 0 } } }
fn b(e: Ex) -> Int { match e { Ex::Not(x) => a(x), _ => 1 } }
",
    ),
    (
        "rule 6: a call on a binder inside a nested match on it",
        "fn a(e: Ex) -> Int { match e { Ex::Not(x) => match x { Ex::Not(y) => b(y), _ => b(x) }, _ => 0 } }
fn b(e: Ex) -> Int { match e { Ex::Not(x) => a(x), _ => 1 } }
",
    ),
];

fn core(source: &str) -> CoreProgram {
    crate::lang::elaborate_spec(source).expect("fixture")
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn block(members: &[&str]) -> LeanStructuralScc {
    LeanStructuralScc {
        members: members.iter().map(|m| ((*m).to_owned(), 0)).collect(),
    }
}

/// Checks the single-file Lean source `source` with the pinned toolchain.
fn check_v1(source: &str) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("Probe.lean");
    std::fs::write(&path, source).expect("write");
    let result = kayo_process::ProcessSpec::new("lean")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .arg(path)
        .run()
        .expect("lean");
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(result.success(), "{stdout}\n{}\n{source}", String::from_utf8_lossy(&result.stderr));
    assert!(!stdout.contains("warning:"), "{stdout}");
}

#[test]
fn structural_component_is_one_sorted_mutual_block_with_wrappers_in_the_arms() {
    let core = core(CHECKER);
    assert_eq!(core.lean_structural_sccs(), [block(&["ok", "ok_all", "ok_right"])]);
    let types = TypeCtx::from_core(&core);
    let tags: BTreeMap<&str, &str> =
        types.structural.iter().map(|(m, first)| (m.as_str(), first.as_str())).collect();
    assert_eq!(tags, BTreeMap::from([("ok", "ok"), ("ok_all", "ok"), ("ok_right", "ok")]));
    assert!(types.fuel.is_empty() && types.timeout.is_empty());

    let source = emit_lean_spec(&core).expect("v1");
    for expected in [
        "@[expose] section\nmutual\ndef __kayo_fn_ok (e : Ex) : KayoRes (Except String Bool) :=\n  match e with\n  | (Ex.Leaf b) => kayoFinishErr ((if b then",
        "\n  | (Ex.All xs) => kayoFinishErr ((KayoLift.kLift (__kayo_fn_ok_all xs)) : KayoErr String (Except String Bool))\n",
        "\ntermination_by structural e\ndef __kayo_fn_ok_all (es : (List Ex)) : KayoRes (Except String Bool) :=\n  match es with\n  | [] => kayoFinishErr (",
        "\ntermination_by structural es\ndef __kayo_fn_ok_right (e : Ex) : KayoRes (Except String Bool) :=\n  match e with\n  | (Ex.Both _ b) => (KayoLift.kLift (__kayo_fn_ok b))\n",
        "\ntermination_by structural e\nend\n\
         abbrev kayo_ok_mutual_induct := @__kayo_fn_ok.mutual_induct\n\
         abbrev kayo_ok_all_mutual_induct := @__kayo_fn_ok.mutual_induct\n\
         abbrev kayo_ok_right_mutual_induct := @__kayo_fn_ok.mutual_induct\n\
         example : True := by have := @__kayo_fn_ok.eq_def; trivial\n\
         example : True := by have := @__kayo_fn_ok_all.eq_def; trivial\n\
         example : True := by have := @__kayo_fn_ok_right.eq_def; trivial\n\
         example : True := by have := @__kayo_fn_ok.mutual_induct; trivial\nend\n",
    ] {
        assert!(source.contains(expected), "{expected}\n{source}");
    }
    for fuel in ["kayo_okIn", "kayo_okOut", "kayo_ok_step", "kayo_ok_fuel_mono", "__kayo_fn_ok_fuel"] {
        assert!(!source.contains(fuel), "{fuel}\n{source}");
    }
    check_v1(&source);
}

#[test]
fn single_structural_function_keeps_its_wrapper_around_the_match() {
    let core = core(
        "pub enum Ex { Leaf(Bool), Not(Ex) }
pub fn leaf(e: Ex) -> Result<Bool, Str> { match e { Ex::Leaf(b) => Result::Ok(b), _ => Result::Err(\"no\") } }
pub fn solo(e: Ex) -> Result<Bool, Str> { match e { Ex::Not(x) => { let v = solo(x)?; Result::Ok(v) }, _ => leaf(e) } }
pub fn all(es: List<Ex>) -> Result<Bool, Str> { match es { [] => Result::Ok(true), [h, t @ ..] => { let _ = leaf(h)?; all(t) } } }
",
    );
    assert_eq!(core.lean_structural_sccs(), []);
    assert!(TypeCtx::from_core(&core).structural.is_empty());
    let source = emit_lean_spec(&core).expect("v1");
    assert!(!source.contains("mutual\ndef __kayo_fn_") && !source.contains("mutual_induct"), "{source}");
    for expected in [
        "def __kayo_fn_solo (e : Ex) : KayoRes (Except String Bool) :=\n  kayoFinishErr ((match e with | (Ex.Not x) => ",
        "(Except String Bool))\ntermination_by structural e\n",
        "def __kayo_fn_all (es : (List Ex)) : KayoRes (Except String Bool) :=\n  kayoFinishErr ((match es with | [] => ",
    ] {
        assert!(source.contains(expected), "{expected}\n{source}");
    }
}

#[test]
fn component_that_breaks_a_rule_falls_back_to_the_fuel_dispatcher() {
    for (rule, fns) in FALLBACKS {
        let core = core(&format!("{EX}{fns}test t {{ a(Ex::Leaf(true)) }}\n"));
        let candidate = rule.starts_with("rule 7");
        let expected = if candidate { vec![block(&["a", "b"])] } else { Vec::new() };
        assert_eq!(core.lean_structural_sccs(), expected, "{rule}");
        let types = TypeCtx::from_core(&core);
        assert!(types.structural.is_empty(), "{rule}");
        assert_eq!(types.fuel.get("a").map(String::as_str), Some("kayo_a"), "{rule}");
        assert_eq!(types.fuel.get("b").map(String::as_str), Some("kayo_a"), "{rule}");
        let source = emit_lean_spec(&core).expect("v1");
        assert!(source.contains("inductive kayo_aIn where"), "{rule}\n{source}");
        assert!(!source.contains("mutual\ndef __kayo_fn_") && !source.contains("mutual_induct"), "{rule}");
        check_v1(&source);
    }
}

/// Blocks whose decreasing parameters are an `Option`, a `struct` and a `List` of tuples of one
/// recursive family, plain `List`s, and members with leading `let`s. `p` and `q` break rule 3.
/// `ta` and `tb` read the element of a plain `List` and recurse on its tail. `na` recurses on a
/// binder inside an `@` pattern.
const FAMILIES: &str = "pub struct Wrap { inner: Ex, tag: Int }
pub enum Ex { Leaf(Bool), Not(Ex), Maybe(Option<Ex>), W(Wrap), Kids(List<(Str, Ex)>), P((Ex, Ex)) }
fn a(e: Ex) -> Int { match e { Ex::Maybe(o) => b(o), Ex::W(w) => c(w), Ex::Kids(ks) => d(ks), _ => 0 } }
fn b(o: Option<Ex>) -> Int { match o { Option::Some(x) => a(x), Option::None => 1 } }
fn c(w: Wrap) -> Int { match w { Wrap { inner, tag } => a(inner) + tag } }
fn d(ks: List<(Str, Ex)>) -> Int { match ks { [] => 0, [(_, e), rest @ ..] => a(e) + d(rest) } }
fn even(l: List<U8>) -> Bool { match l { [] => true, [_, t @ ..] => odd(t) } }
fn odd(l: List<U8>) -> Bool { match l { [] => false, [_, t @ ..] => even(t) } }
fn p(e: Ex) -> Int { match e { Ex::P(t) => q(t), _ => 0 } }
fn q(t: (Ex, Ex)) -> Int { match t { (x, _) => p(x) } }
fn le(e: Ex, k: Int) -> Int { let j = k + 1; match e { Ex::Not(x) => lf(x, j), _ => j } }
fn lf(e: Ex, k: Int) -> Int { let (u, v) = (k, k); match e { Ex::Not(x) => le(x, u + v), _ => 0 } }
fn ta(l: List<(Int, Bool)>) -> Int { match l { [] => 0, [(n, keep), t @ ..] => if keep { n + tb(t) } else { tb(t) } } }
fn tb(l: List<(Int, Bool)>) -> Int { match l { [] => 1, [(n, _), t @ ..] => n + ta(t) } }
fn na(e: Ex) -> Int { match e { Ex::Not(y @ Ex::Not(z)) => if y == Ex::Leaf(true) { 0 } else { nb(z) }, _ => 0 } }
fn nb(e: Ex) -> Int { match e { Ex::Not(x) => na(x), _ => 1 } }
test t { a(Ex::Leaf(true)) + p(Ex::Leaf(true)) + le(Ex::Leaf(true), 1) + ta([]) + na(Ex::Leaf(true)) }
";

#[test]
fn blocks_over_nested_containers_plain_lists_and_leading_lets_build() {
    let core = core(FAMILIES);
    let types = TypeCtx::from_core(&core);
    let tags: BTreeMap<&str, &str> =
        types.structural.iter().map(|(m, first)| (m.as_str(), first.as_str())).collect();
    let expected = [
        ("a", "a"),
        ("b", "a"),
        ("c", "a"),
        ("d", "a"),
        ("even", "even"),
        ("le", "le"),
        ("lf", "le"),
        ("na", "na"),
        ("nb", "na"),
        ("odd", "even"),
        ("ta", "ta"),
        ("tb", "ta"),
    ];
    assert_eq!(tags, BTreeMap::from(expected));
    assert_eq!(types.fuel.get("q").map(String::as_str), Some("kayo_p"));
    let source = emit_lean_spec(&core).expect("v1");
    for expected in [
        "def __kayo_fn_b (o : (Option Ex)) : KayoRes Int :=\n  match o with\n  | (Option.some x) => ",
        "\ntermination_by structural ks\n",
        "def __kayo_fn_le (e : Ex) (k : Int) : KayoRes Int :=\n  match e with\n  | (Ex.Not x) => (do let __k_lv_0 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int)));",
        "\n  | _ => (do let __k_lv_1 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int)));",
    ] {
        assert!(source.contains(expected), "{expected}\n{source}");
    }
    check_v1(&source);
}

/// Components whose recursive calls Lean 4.37 cannot eliminate, each with its first member and
/// the binder that is not a strict subterm.
const NOT_BELOW: [(&str, &str, &str); 2] = [
    (
        "rule 5: a binder inside an element pattern of a plain List component",
        "all_a",
        "enum Tree { Leaf, Node(List<Tree>) }
fn all_a(ts: List<Tree>) -> Bool { match ts { [] => true,
    [Tree::Leaf, rest @ ..] => all_b(rest),
    [Tree::Node(kids), rest @ ..] => all_b(kids) && all_b(rest) } }
fn all_b(ts: List<Tree>) -> Bool { match ts { [] => true,
    [Tree::Leaf, rest @ ..] => all_a(rest),
    [Tree::Node(kids), rest @ ..] => all_a(kids) && all_a(rest) } }
test t { all_a([Tree::Node([Tree::Leaf]), Tree::Leaf]) }
",
    ),
    (
        "rule 5: the variable of an @ pattern below a constructor",
        "a",
        "enum Ex { Leaf, Not(Ex) }
fn a(e: Ex) -> Bool { match e { Ex::Not(y @ Ex::Not(z)) => b(y) && b(z), _ => true } }
fn b(e: Ex) -> Bool { match e { Ex::Not(y) => a(y), _ => true } }
test t { a(Ex::Not(Ex::Not(Ex::Leaf))) }
",
    ),
];

#[test]
fn component_that_recurses_outside_of_below_falls_back_to_the_fuel_dispatcher() {
    for (rule, first, source) in NOT_BELOW {
        let core = core(source);
        assert_eq!(core.lean_structural_sccs(), [], "{rule}");
        let types = TypeCtx::from_core(&core);
        assert!(types.structural.is_empty(), "{rule}");
        let group = format!("kayo_{first}");
        assert!(types.fuel.len() == 2 && types.fuel.values().all(|g| *g == group), "{rule}");
        let source = emit_lean_spec(&core).expect("v1");
        assert!(source.contains(&format!("inductive {group}In where")), "{rule}\n{source}");
        assert!(!source.contains("mutual\ndef __kayo_fn_") && !source.contains("mutual_induct"), "{rule}");
        check_v1(&source);
    }
}

const TREE: &str = "enum Tree { Leaf(Int), Node(List<Tree>), Bin(Tree, Tree), W(Wr) }
struct Wr { inner: Tree, k: Int }
";

/// Single recursive functions that Lean 4.37 checks as they are.
const SINGLES: &str = "fn first_if(e: Tree, b: Bool) -> Int { if b { 0 } else { match e { Tree::Bin(a, _) => first_if(a, b), _ => 1 } } }
fn pattern(e: Tree) -> Int { match e { Tree::W(Wr { inner, k }) => pattern(inner) + k, _ => 0 } }
fn const_fold(e: Tree) -> Int { match e { Tree::Bin(a, _) => List::fold([1, 2], 0, |c, x| c + x + const_fold(a)), _ => 1 } }
fn heads(l: List<Tree>) -> Int { match l { [] => 0, [Tree::Node(k), r @ ..] => heads(k) + heads(r), [_, r @ ..] => heads(r) } }
fn alias(e: Tree) -> Int { match e { Tree::Bin(a, _) => { let b = a; alias(b) }, _ => 1 } }
";

/// Single functions that the Core classifies as structural and that Lean 4.37 rejects as
/// structural recursion.
const BOUNCED: &str = "fn sum_tree(e: Tree) -> Int { match e { Tree::Node(xs) => List::fold(xs, 0, |a, x| a + sum_tree(x)), Tree::Leaf(n) => n, _ => 0 } }
fn field(e: Tree) -> Int { match e { Tree::W(w) => field(w.inner), _ => 0 } }
fn at_binder(e: Tree) -> Int { match e { Tree::Bin(y @ Tree::Bin(a, _), _) => at_binder(y) + at_binder(a), _ => 0 } }
";

#[test]
fn single_function_that_breaks_a_rule_bounces_to_the_fuel_dispatcher() {
    let core = core(&format!(
        "{TREE}{SINGLES}{BOUNCED}test t {{ sum_tree(Tree::Node([Tree::Leaf(1), Tree::Leaf(2)])) }}\n"
    ));
    let types = TypeCtx::from_core(&core);
    for name in ["first_if", "pattern", "const_fold", "heads", "alias"] {
        assert_eq!(lean_structural_shape_check(&core, &[name]), Ok(block(&[name])), "{name}");
        assert!(!types.fuel.contains_key(name), "{name}");
    }
    let bounced: BTreeSet<&str> = types.bounced.keys().map(String::as_str).collect();
    assert_eq!(bounced, BTreeSet::from(["at_binder", "field", "sum_tree"]));
    for (name, reason) in &types.bounced {
        let expected = BounceReason::NotBelow { function: name.clone(), callee: name.clone() };
        assert_eq!(reason, &expected);
        assert_eq!(types.fuel.get(name), Some(&format!("kayo_{name}")));
    }
    let source = emit_lean_spec(&core).expect("v1");
    assert!(source.contains("inductive kayo_sum_treeIn where"), "{source}");
    check_v1(&source);
}

#[test]
fn list_fold_over_the_children_of_a_tree_builds_with_fuel() {
    let core = core(
        "enum Tree { Leaf(Int), Node(List<Tree>) }
fn sum_tree(e: Tree) -> Int { match e { Tree::Node(xs) => List::fold(xs, 0, |a, x| a + sum_tree(x)), Tree::Leaf(n) => n } }
test t { sum_tree(Tree::Node([Tree::Leaf(1), Tree::Node([Tree::Leaf(2)])])) }
",
    );
    let types = TypeCtx::from_core(&core);
    assert!(matches!(types.bounced.get("sum_tree"), Some(BounceReason::NotBelow { .. })));
    assert_eq!(types.fuel.get("sum_tree").map(String::as_str), Some("kayo_sum_tree"));
    check_v1(&emit_lean_spec(&core).expect("v1"));
}

fn write(dir: &Path, file: &str, text: &str) {
    std::fs::write(dir.join(file), text).expect("write");
}

/// The generated module of `dir` that holds the `mutual` block.
fn block_module(dir: &Path) -> (String, String) {
    std::fs::read_dir(dir.join("Spec"))
        .expect("Spec")
        .map(|entry| entry.expect("entry"))
        .find_map(|entry| {
            let text = std::fs::read_to_string(entry.path()).expect("read");
            let file = format!("Spec/{}", entry.file_name().to_string_lossy());
            text.contains("\nmutual\ndef __kayo_fn_ok ").then_some((file, text))
        })
        .expect("mutual block")
}

#[test]
fn structural_block_proves_a_theorem_by_mutual_induct_and_passes_the_audit() {
    let _lock = audit::lake_lock();
    let tmp = tempfile::tempdir().expect("tempdir");
    let dir = tmp.path();
    LeanBackend::write_modular_project(&core(CHECKER), dir, &root().join("lean/kayo-prelude"))
        .expect("project");
    write(dir, "Spec/MutualProof.lean", PROOF);

    let log = audit::run(dir, Mode::Build(false)).expect("lake build");
    assert!(!log.contains("warning"), "{log}");
    let summary = audit::run_with_policy(dir, Mode::Audit { paranoid: false }, &AuditPolicy::default())
        .expect("audit");
    let theorems: BTreeSet<&str> = summary.theorem_names.iter().map(String::as_str).collect();
    assert!(theorems.contains("KayoSpec.ok_never_refuses"), "{theorems:?}");
    assert!(summary.axioms.iter().all(|a| PERMITTED_AXIOMS.contains(&a.as_str())), "{:?}", summary.axioms);

    let (file, text) = block_module(dir);
    let check = "example : True := by have := @__kayo_fn_ok.mutual_induct; trivial\n";
    assert!(text.contains(check), "{text}");
    for broken in [
        text.replace(check, "example : True := by have := @__kayo_fn_ok.mutual_induct_; trivial\n"),
        text.replace("@__kayo_fn_ok_all.eq_def;", "@__kayo_fn_ok_all.eq_def_;"),
    ] {
        assert_ne!(broken, text);
        write(dir, &file, &broken);
        let error =
            audit::run_with_policy(dir, Mode::Audit { paranoid: false }, &AuditPolicy::default())
                .expect_err("broken block");
        assert!(!error.to_string().is_empty());
    }
}

#[test]
fn spec_components_without_fuel_callees_become_structural_blocks() {
    let entry = root().join("semantics/kayo-lang/spec/main.kayo");
    let (_, core) =
        crate::lang::load_and_elaborate_with_overrides(&entry, &BTreeMap::new()).expect("spec");
    let types = TypeCtx::from_core(&core);
    let blocks: BTreeSet<Vec<&str>> = types
        .structural
        .values()
        .map(|first| {
            let members = types.structural.iter().filter(|(_, f)| *f == first);
            members.map(|(m, _)| m.as_str()).collect()
        })
        .collect();
    for expected in [
        vec![
            "expr_to_pat",
            "exprs_to_pat_list",
            "inits_to_field_pat_list",
            "list_elem_to_pat",
            "list_elems_to_pat_list",
        ],
        vec!["state_expr_targets", "state_match_arms_targets"],
        vec!["state_match_arms_value", "state_value"],
    ] {
        assert!(blocks.contains(&expected), "{expected:?}\n{blocks:?}");
    }
    let candidates: BTreeSet<&str> = core
        .lean_structural_sccs()
        .iter()
        .flat_map(|scc| scc.members.iter().map(|(m, _)| m.as_str()))
        .collect();
    for partial in ["check_hier_state_arms", "check_hier_state_expr"] {
        assert!(candidates.contains(partial), "{candidates:?}");
        assert!(types.fuel.contains_key(partial) && !types.structural.contains_key(partial));
    }
    for (member, reason) in &types.bounced {
        assert!(types.fuel.values().filter(|g| **g == types.fuel[member]).count() > 1, "{reason}");
    }
    for member in types.structural.keys() {
        assert!(!types.timeout.contains(member) && !types.fuel.contains_key(member), "{member}");
    }
}

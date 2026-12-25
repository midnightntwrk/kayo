#![forbid(unsafe_code)]
//! Index casts, reserved names and refusals of const-generic programs, built with Lean.

use super::v2::{V2Options, V2Package, emit_v2_package, lint_v2_source};
use super::{LeanBackend, TOOLCHAIN, batch_source, emit_lean_spec, lean_exec_program};
use crate::lang::backend::Backend;
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

const WORD: &str = "pub struct Word<const N: Nat> { bits: List<Bool> }
pub fn concat<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Word<A + B> { new Word { bits: List::concat(x.bits, y.bits) } }
";

/// Members whose declared index `A + B` renders as `A + 1 + B` at the instance `<A + 1, B>`,
/// while the value has the normal form `A + B + 1`.
const MEMBERS: &str = "pub struct Pair<const A: Nat, const B: Nat> { both: Word<A + B>, tag: U8 }
pub fn mkp<const A: Nat, const B: Nat>(w: Word<A + B + 1>) -> Pair<A + 1, B> { new Pair { both: w, tag: 0 } }
pub fn unp<const A: Nat, const B: Nat>(p: Pair<A + 1, B>) -> Word<A + B + 1> { match p { Pair { both: b, .. } => b } }
pub fn unp_let<const A: Nat, const B: Nat>(p: Pair<A + 1, B>) -> Word<A + B + 1> { let Pair { both: b, .. } = p; b }
pub fn upd<const A: Nat, const B: Nat>(p: Pair<A + 1, B>, w: Word<A + B + 1>) -> Pair<A + 1, B> { new Pair { ..p, both: w } }
pub enum E<const A: Nat, const B: Nat> { J(Word<A + B>), K, S { w: Word<A + B>, tag: U8 }, T(Word<A + B>, F64), Q { w: Word<A + B>, big: F64 } }
pub fn mke<const A: Nat, const B: Nat>(w: Word<A + B + 1>) -> E<A + 1, B> { E::J(w) }
pub fn une<const A: Nat, const B: Nat>(e: E<A + 1, B>, d: Word<A + B + 1>) -> Word<A + B + 1> { match e { E::J(w) => w, E::K => d, _ => d } }
pub fn mks<const A: Nat, const B: Nat>(w: Word<A + B + 1>) -> E<A + 1, B> { E::S { w: w, tag: 1 } }
pub fn uns<const A: Nat, const B: Nat>(e: E<A + 1, B>, d: Word<A + B + 1>) -> Word<A + B + 1> { match e { E::S { w: v, .. } => v, _ => d } }
pub fn unt<const A: Nat, const B: Nat>(e: E<A + 1, B>, d: Word<A + B + 1>) -> Word<A + B + 1> { match e { E::T(w, 1.5) => w, _ => d } }
pub fn unq<const A: Nat, const B: Nat>(e: E<A + 1, B>, d: Word<A + B + 1>) -> Word<A + B + 1> { match e { E::Q { w: v, big: 1.5 } => v, _ => d } }
pub fn nested<const A: Nat, const B: Nat>(e: Option<E<A + 1, B>>, d: Word<A + B + 1>) -> Word<A + B + 1> { match e { Option::Some(E::J(w)) => w, _ => d } }
pub fn closed(w: Word<5>) -> E<2, 3> { E::J(w) }
";

/// Calls whose callee names its type parameter differently from the caller.
const CALLS: &str = "pub struct Vec<T, const N: Nat> { items: List<T> }
pub fn app<T, const A: Nat, const B: Nat>(x: Vec<T, A>, y: Vec<T, B>) -> Vec<T, A + B> { new Vec { items: List::concat(x.items, y.items) } }
pub fn use8(x: Vec<U8, 2>, y: Vec<U8, 3>) -> Vec<U8, 5> { app(x, y) }
pub fn swp<U, const A: Nat, const B: Nat>(x: Vec<U, A>, y: Vec<U, B>) -> Vec<U, A + B> { app(y, x) }
pub fn callee<U, const A: Nat>(x: Word<A>, u: U) -> (Word<A>, U) { (x, u) }
pub fn caller<V, const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>, v: V) -> (Word<A + B>, V) { callee(concat(y, x), v) }
pub fn id<U>(u: U) -> U { u }
pub fn f<V>(v: V) -> V { id(v) }
";

/// Indexed values inside a type that is not a const-generic data type, which a type-level
/// `cast` transports unless the indices are closed.
const CONTAINERS: &str = "pub fn opt<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Option<Word<A + B>> { Option::Some(concat(x, y)) }
pub fn opt2<const A: Nat, const B: Nat>(x: Word<A>, y: Word<B>) -> Option<Word<A + B>> { opt(y, x) }
pub fn dbl<const N: Nat>(x: Option<Word<2 * N>>) -> Option<Word<2 * N>> { x }
pub fn dbl2(x: Option<Word<4>>) -> Option<Word<4>> { dbl(x) }
";

/// Field and variant names that the generated transport would shadow without a reserved prefix.
const NAMES: &str = "pub struct W<const N: Nat> { cast: U8, ext: U8 }
pub fn g<const N: Nat>(w: W<N>) -> U8 { w.cast }
pub struct V<const N: Nat> { hdr: U8, hdr_cast: List<V<N>> }
pub enum En<const N: Nat> { cons(V<N>), nil, self(V<N>), cast }
pub fn hdr<const N: Nat>(v: V<N + 1>) -> U8 { v.hdr }
";

/// A value parameter named like the former bound hypothesis `h_N`.
const BOUNDS: &str = "pub fn tail_word<const N: Nat >= 1>(w: Word<N>) -> Word<N - 1> { new Word { bits: w.bits } }
pub fn shadow<const N: Nat >= 1>(h_N: Word<N>) -> Word<N - 1> { tail_word(h_N) }
";

/// Literals and unit constructors whose index no surrounding type pins.
const UNPINNED: &str = "pub enum Tag<const A: Nat, const B: Nat> { J(Word<A + B>, U8), K, S { n: U8 }, U {} }
pub fn len3() -> U64 { let w = new Word::<3> { bits: [true] }; List::len(w.bits) }
pub fn lenn<const N: Nat>(k: Word<N>) -> U64 { let w = new Word::<N + 1> { bits: [true] }; List::len(w.bits) + List::len(k.bits) }
pub fn unit() -> U64 { let e = Tag::<1, 2>::K; match e { Tag::J(w, _) => List::len(w.bits), _ => 0 } }
pub fn unit_open<const N: Nat>(k: Word<N>) -> U64 { let e = Tag::<N, 2>::K; match e { Tag::J(w, _) => List::len(w.bits), _ => List::len(k.bits) } }
pub fn fields() -> U8 { let e = Tag::<1, 2>::S { n: 1 }; match e { Tag::S { n } => n, _ => 0 } }
pub fn empty() -> U64 { let e = Tag::<1, 2>::U {}; match e { Tag::J(w, _) => List::len(w.bits), _ => 0 } }
";

const UNPINNED_TEST: &str = "test t { let w = new Word::<3> { bits: [true] }; List::len(w.bits) }\n";

/// Const parameters named like the former binders `x`, `y`, `xs`, `a0` and `h0` of the transport.
const LOWERCASE: &str = "pub struct Wx<const x: Nat> { bits: Word<x + 1> }
pub struct Wy<const xs: Nat, const a0: Nat> { y: Word<xs + a0>, h0: List<Word<a0>> }
pub struct Wh<const y: Nat, const h0: Nat> { x: Word<y>, xs: Word<h0> }
pub enum Wz<const x: Nat, const a0: Nat> { c(Word<x + a0>, List<Word<x>>), d }
pub fn fx<const x: Nat>(w: Wx<x + 1>) -> Word<x + 2> { w.bits }
";

const PROOFS: &str = "
open Fix Fix.Word Fix.Pair Fix.E Fix.V Fix.En

theorem pair_ext (A B : Nat) (p q : Pair A B) (h : p.both = q.both) (t : p.tag = q.tag) :
    p = q := by
  ext1 <;> assumption

theorem mkp_both (A B : Nat) (w : Word (A + B + 1)) :
    (__kayo_fn_mkp A B w).both = w.__kayo_cast (by omega) := by
  simp [__kayo_fn_mkp]

theorem unp_mkp (A B : Nat) (w : Word (A + B + 1)) :
    __kayo_fn_unp A B (__kayo_fn_mkp A B w) = w := by
  simp [__kayo_fn_unp, __kayo_fn_mkp]

theorem une_mke (A B : Nat) (w d : Word (A + B + 1)) :
    __kayo_fn_une A B (__kayo_fn_mke A B w) d = w := by
  simp [__kayo_fn_une, __kayo_fn_mke]

theorem self_cast (N M : Nat) (h : N = M) (v : V N) :
    (En.self v).__kayo_cast h = En.self (v.__kayo_cast h) := by
  simp

theorem hdr_cast_cast (N M : Nat) (h : N = M) (v : V N) :
    (v.__kayo_cast h).hdr_cast = V.__kayo_castList h v.hdr_cast := by
  simp
";

fn core(parts: &[&str]) -> CoreProgram {
    crate::lang::elaborate_spec(&parts.concat()).expect("fixture")
}

fn everything() -> CoreProgram {
    core(&[WORD, MEMBERS, CALLS, CONTAINERS, NAMES, BOUNDS])
}

fn v1(core: &CoreProgram) -> String {
    emit_lean_spec(core).expect("v1")
}

fn v2(core: &CoreProgram) -> BTreeMap<String, String> {
    let pkg = V2Package::from_core(core, "Fix").expect("lower");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let opts = V2Options {
        prelude_dir: root.join("lean/kayo-prelude"),
        plausible_dir: None,
    };
    emit_v2_package(&pkg, &opts)
        .expect("emit")
        .files
        .into_iter()
        .map(|f| (f.path, f.contents))
        .collect()
}

/// Body of `__kayo_fn_{name}` in `source`: the line after its signature.
fn definition<'a>(source: &'a str, name: &str) -> &'a str {
    let start = source
        .find(&format!("def __kayo_fn_{name} "))
        .unwrap_or_else(|| panic!("no definition of `{name}`"));
    source[start..].lines().nth(1).expect("body")
}

fn is_lean(path: &str) -> bool {
    Path::new(path).extension().is_some_and(|ext| ext == "lean")
}

fn refusal(core: &CoreProgram) -> String {
    let Err(LangError::Backend { backend, detail }) = LeanBackend.emit(core) else {
        panic!("the program must be refused");
    };
    assert_eq!(backend, "lean");
    detail
}

/// Output of a successful build.
fn built(result: &kayo_process::ProcessOutput, source: &str) -> String {
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.success(),
        "{stdout}\n{}\n{source}",
        String::from_utf8_lossy(&result.stderr)
    );
    stdout.into_owned()
}

fn build_v1(core: &CoreProgram) {
    build_v1_with(core, "");
}

/// Builds the Lean v1 source of `core` with `proofs` at the end of its namespace.
pub(super) fn build_v1_with(core: &CoreProgram, proofs: &str) {
    let mut source = v1(core);
    let end = source.rfind("end KayoSpec").expect("namespace");
    source.insert_str(end, proofs);
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("Probe.lean");
    std::fs::write(&path, &source).expect("write");
    let result = kayo_process::ProcessSpec::new("lean")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .arg(path)
        .run()
        .expect("lean");
    built(&result, &source);
}

fn build_v2(core: &CoreProgram, proofs: &str) -> tempfile::TempDir {
    build_v2_targets(core, proofs, &["Fix.Spec", "Fix.Impl", "Fix.Proofs"])
}

fn build_v2_targets(core: &CoreProgram, proofs: &str, targets: &[&str]) -> tempfile::TempDir {
    let (dir, log) = lake_build_v2(core, proofs, targets);
    assert!(!log.contains("warning:"), "{log}");
    dir
}

/// Builds `targets` of the Lean v2 package of `core` with `proofs` in its prover module, and
/// returns the log.
pub(super) fn lake_build_v2(
    core: &CoreProgram,
    proofs: &str,
    targets: &[&str],
) -> (tempfile::TempDir, String) {
    let dir = tempfile::tempdir().expect("tempdir");
    let mut sources = String::new();
    for (path, contents) in v2(core) {
        if is_lean(&path) {
            assert_eq!(lint_v2_source(&path, &contents), Vec::<String>::new());
        }
        let contents = if path == "Fix/Proofs.lean" {
            contents.replace("\nend Fix.Challenge", &format!("{proofs}\nend Fix.Challenge"))
        } else {
            contents
        };
        if path == "Fix/Spec.lean" || path == "Fix/Impl.lean" {
            sources.push_str(&contents);
        }
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, contents).expect("write");
    }
    let result = kayo_process::ProcessSpec::new("lake")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .current_dir(dir.path())
        .arg("build")
        .args(targets)
        .run()
        .expect("lake");
    let log = built(&result, &sources);
    (dir, log)
}

#[test]
fn members_are_cast_between_the_normal_form_and_the_instance() {
    let spec = v1(&core(&[WORD, MEMBERS]));
    let cast = "(by first | (simp +arith; done) | omega)";
    let field = format!("(w.__kayo_cast {cast} : (Word (A + 1 + B)))");
    assert!(
        definition(&spec, "mkp").contains(&format!("({{ both := {field}, tag := (0 : UInt8) }} : (Pair (A + 1) B))")),
        "{}",
        definition(&spec, "mkp")
    );
    assert!(
        definition(&spec, "upd").contains(&format!("with both := {field} }} : (Pair (A + 1) B))")),
        "{}",
        definition(&spec, "upd")
    );
    assert!(
        definition(&spec, "mke").contains(&format!("((E.J {field}) : (E (A + 1) B))")),
        "{}",
        definition(&spec, "mke")
    );
    assert!(
        definition(&spec, "mks").contains(&format!("((E.S {field} (1 : UInt8)) : (E (A + 1) B))")),
        "{}",
        definition(&spec, "mks")
    );
    let bound = |x: &str| format!("(let {x} := ({x}.__kayo_cast {cast} : (Word (A + B + 1))); ");
    for (name, x) in [("unp", "b"), ("une", "w"), ("uns", "v"), ("nested", "w")] {
        assert!(definition(&spec, name).contains(&bound(x)), "{}", definition(&spec, name));
    }
    assert!(
        definition(&spec, "unp_let")
            .contains(&format!("(((__k_lv_0).both).__kayo_cast {cast} : (Word (A + B + 1)))")),
        "{}",
        definition(&spec, "unp_let")
    );
    // A pattern that Lean cannot match natively casts each member while it destructures.
    for (name, x, member) in [("unt", "w", "__k_cv_"), ("unq", "v", "__k_sv_")] {
        let body = definition(&spec, name);
        let start = body.find(&format!("(let {x} := ({member}")).unwrap_or_else(|| panic!("{body}"));
        assert!(
            body[start..].contains(&format!(".__kayo_cast {cast} : (Word (A + B + 1))); ")),
            "{body}"
        );
    }
    assert!(
        definition(&spec, "closed").contains("((E.J w) : (E 2 3))"),
        "{}",
        definition(&spec, "closed")
    );
}

#[test]
fn call_casts_name_the_type_arguments_of_the_caller() {
    let spec = v1(&core(&[WORD, CALLS]));
    for name in ["use8", "swp", "caller", "f"] {
        let body = definition(&spec, name);
        let names_callee_parameter = body
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|word| word == "T" || (name != "swp" && word == "U"));
        assert!(!names_callee_parameter, "{name}: {body}");
    }
    assert!(!definition(&spec, "use8").contains("cast"), "{}", definition(&spec, "use8"));
    assert!(!definition(&spec, "f").contains("cast"), "{}", definition(&spec, "f"));
    assert!(
        definition(&spec, "swp").contains(": (Vec U (A + B)))"),
        "{}",
        definition(&spec, "swp")
    );
    let caller = definition(&spec, "caller");
    assert!(
        caller.contains(": (Word (A + B))) v)") && caller.matches("cast").count() == 1,
        "{caller}"
    );
}

#[test]
fn type_level_cast_is_skipped_for_closed_indices() {
    let spec = v1(&core(&[WORD, CONTAINERS]));
    assert!(
        definition(&spec, "opt2").contains(
            "(_root_.cast (by first | (simp +arith; done) | omega) ((__kayo_fn_opt B A y x)) : (Option (Word (A + B))))"
        ),
        "{}",
        definition(&spec, "opt2")
    );
    assert!(
        definition(&spec, "dbl2").contains("(__kayo_fn_dbl 2 x)"),
        "{}",
        definition(&spec, "dbl2")
    );
}

#[test]
fn generated_transport_has_reserved_scoped_names() {
    let files = v2(&core(&[WORD, NAMES]));
    let spec = &files["Fix/Spec.lean"];
    for decl in [
        "namespace W\n@[scoped ext, scoped grind ext] theorem __kayo_ext {N : Nat} {__kayo_x __kayo_y : (W N)} (__kayo_h0 : __kayo_x.cast = __kayo_y.cast) (__kayo_h1 : __kayo_x.ext = __kayo_y.ext) : __kayo_x = __kayo_y := by",
        "@[scoped simp, scoped grind =] def __kayo_cast {N N' : Nat} (_ : N = N') (__kayo_x : (W N)) : (W N') :=\n  ⟨__kayo_x.cast, __kayo_x.ext⟩",
        "theorem __kayo_cast_self {N : Nat} (__kayo_h_N : N = N) (__kayo_x : (W N)) : __kayo_x.__kayo_cast __kayo_h_N = __kayo_x := rfl",
        "theorem __kayo_cast_cast {N N' N'' : Nat}",
        "def __kayo_castList {N N' : Nat} (__kayo_h_N : N = N') (__kayo_xs : List (W N)) : List (W N') := by",
        "theorem __kayo_cast_proj_hdr {N N' : Nat}",
        "theorem __kayo_cast_proj_hdr_cast {N N' : Nat} (__kayo_h_N : N = N') (__kayo_x : (V N)) :\n    (__kayo_x.__kayo_cast __kayo_h_N).hdr_cast = (V.__kayo_castList (by subst_vars; rfl) __kayo_x.hdr_cast) := by",
        "theorem __kayo_cast_ctor_self {N N' : Nat} (__kayo_h_N : N = N') (__kayo_a0 : (V N)) :\n    (En.self __kayo_a0 : (En N)).__kayo_cast __kayo_h_N = En.self (__kayo_a0.__kayo_cast (by subst_vars; rfl)) := by",
        "theorem __kayo_cast_ctor_cast {N N' : Nat} (__kayo_h_N : N = N') :\n    (En.cast : (En N)).__kayo_cast __kayo_h_N = En.cast := by",
    ] {
        assert!(spec.contains(decl), "{decl}\n{spec}");
    }
    for (path, src) in files.iter().filter(|(path, _)| is_lean(path)) {
        assert_eq!(lint_v2_source(path, src), Vec::<String>::new());
    }
    for attr in ["@[ext, scoped grind ext]", "@[ext(iff := false)]", "@[ext (iff := false)]"] {
        let global = spec.replace("@[scoped ext, scoped grind ext]", attr);
        assert!(
            lint_v2_source("Fix/Spec.lean", &global)
                .iter()
                .any(|v| v.contains(&format!("global `{attr}`"))),
            "the lint must reject the global attribute `{attr}`"
        );
    }
    assert_eq!(
        lint_v2_source("Fix/Spec.lean", &spec.replace("@[scoped ext,", "@[scoped ext(iff := false),")),
        Vec::<String>::new()
    );
}

#[test]
fn unpinned_literal_and_unit_constructor_are_ascribed() {
    let spec = v1(&core(&[WORD, UNPINNED]));
    for (name, term) in [
        ("len3", "({ bits := [true] } : (Word 3))"),
        ("lenn", "({ bits := [true] } : (Word (N + 1)))"),
        ("unit", "(Tag.K : (Tag 1 2))"),
        ("unit_open", "(Tag.K : (Tag N 2))"),
        ("empty", "(Tag.U : (Tag 1 2))"),
    ] {
        assert!(definition(&spec, name).contains(term), "{}", definition(&spec, name));
    }
}

#[test]
fn transport_binders_do_not_capture_a_const_parameter() {
    let spec = v1(&core(&[WORD, LOWERCASE]));
    for decl in [
        "theorem __kayo_ext {x : Nat} {__kayo_x __kayo_y : (Wx x)} (__kayo_h0 : __kayo_x.bits = __kayo_y.bits) : __kayo_x = __kayo_y := by",
        "def __kayo_cast {x x' : Nat} (__kayo_h_x : x = x') (__kayo_x : (Wx x)) : (Wx x') := by",
        "def __kayo_castList {xs xs' : Nat} {a0 a0' : Nat} (__kayo_h_xs : xs = xs') (__kayo_h_a0 : a0 = a0') (__kayo_xs : List (Wy xs a0)) : List (Wy xs' a0') := by",
        "theorem __kayo_cast_ctor_c {x x' : Nat} {a0 a0' : Nat} (__kayo_h_x : x = x') (__kayo_h_a0 : a0 = a0') (__kayo_a0 : (Word (a0 + x))) (__kayo_a1 : (List (Word x))) :",
    ] {
        assert!(spec.contains(decl), "{decl}\n{spec}");
    }
}

#[test]
fn bound_hypothesis_has_a_reserved_name() {
    let spec = v1(&core(&[WORD, BOUNDS]));
    assert!(
        spec.contains("def __kayo_fn_shadow (N : Nat) (__kayo_h_N : 1 ≤ N) (h_N : (Word N)) : (Word (N - 1)) :="),
        "{}",
        definition(&spec, "shadow")
    );
}

#[test]
fn machine_that_uses_its_const_nat_parameter_is_refused() {
    for (machine, what) in [
        (TAPE, "tape `w`"),
        ("machine M<const N: Nat> { tapes { n: U8 } states { Idle, Busy(Word<N>) } rule step: Idle -> Idle { n: x => x + 1 } where { requires n < 3; } }\n", "state `Busy`"),
        ("machine M<const N: Nat> { tapes { n: U8 } rule push(w: Word<N>) { n: x => x + 1 } where { requires n < 3; } }\n", "rule `push`"),
    ] {
        let detail = refusal(&core(&[WORD, machine, RELATION]));
        assert!(
            detail.starts_with(&format!("const-generic-machine: {what} of machine `M` mentions")),
            "{detail}"
        );
    }
    assert!(LeanBackend.emit(&core(&[WORD, CELL])).is_ok());
}

/// Lean v2 lowers a machine only as the closed instance that a refinement names, so it emits
/// no declaration of the generic machine.
#[test]
fn lean_v2_emits_no_declaration_of_a_const_generic_machine() {
    let files = v2(&core(&[WORD, TAPE, RELATION]));
    for (path, src) in &files {
        assert!(!src.contains("MTapes") && !src.contains("(Word N)"), "{path}\n{src}");
    }
}

const TAPE: &str = "machine M<const N: Nat> { tapes { w: Word<N>, n: U8 } rule step { n: x => x + 1 } where { requires n < 3; } }\n";
const RELATION: &str = "relation r(a: M<4>);\n";

const CELL: &str = "machine Cell<const N: Nat> {
    tapes { n: U8 }
    rule step { n: x => x + 1 } where { requires n < 3; }
}
relation same_cell(a: Cell<4>, b: Cell<4>);
";

#[test]
fn const_generic_programs_build_in_lean_v1() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v1(&everything());
    build_v1(&core(&[WORD, CELL]));
    build_v1(&core(&[WORD, UNPINNED, UNPINNED_TEST]));
    build_v1(&core(&[WORD, LOWERCASE]));
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang/corpus/345-turbofish-forms.kayo");
    build_v1(&core(&[&std::fs::read_to_string(corpus).expect("corpus")]));
}

#[test]
fn const_generic_programs_build_in_lean_v2() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v2(&everything(), PROOFS);
    build_v2(&core(&[WORD, TAPE, RELATION]), "");
    build_v2(&core(&[WORD, UNPINNED]), "");
    build_v2(&core(&[WORD, LOWERCASE]), "");
}

/// Functions that read a const parameter as an `Int`.
const READABLE: &str = "pub fn width<const N: Nat >= 1>() -> Int { N }
pub fn sum_n<const A: Nat, const B: Nat>(w: Word<A + B>) -> Int { A + B + 1 }
pub fn word_len<const N: Nat>(w: Word<N>) -> Int { N }
";

/// Recursive const-generic functions, which are members of a fuel group.
const RECURSIVE: &str = "pub partial fn countdown<const N: Nat>(k: Int) -> Int { if (k <= 0) { N } else { countdown::<N>(k - 1) } }
pub partial fn swap_sum<const A: Nat, const B: Nat>(k: Int) -> Int { if (k <= 0) { A } else { B + swap_sum::<B, A>(k - 1) } }
";

const CLOSED_TESTS: &str = "test width8 { width::<8>() }
test countdown4 { countdown::<4>(3) }
test word7 { let w = new Word::<7> { bits: [true] }; word_len(w) }
test swap25 { swap_sum::<2, 5>(3) }
test sum34 { sum_n::<3, 4>(new Word::<7> { bits: [] }) }
";

const READABLE_PROOFS: &str = "
open KayoSpec Fix

theorem width_pos (N : Nat) (h : 1 ≤ N) : __kayo_fn_width N h ≥ 1 := by
  simp only [__kayo_fn_width]
  omega

theorem sum_n_eq (A B : Nat) (w : Word (A + B)) :
    __kayo_checked_sum_n A B w = .ok (A + B + 1) := by
  simp [__kayo_checked_sum_n, KayoInt.kAdd, kayoCheckInt]
";

/// Standard output of the program `source`.
fn run_v1(source: &str) -> String {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("Probe.lean");
    std::fs::write(&path, source).expect("write");
    let result = kayo_process::ProcessSpec::new("lean")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .arg("--run")
        .arg(path)
        .run()
        .expect("lean");
    built(&result, source)
}

#[test]
fn readable_const_parameter_is_an_int_coercion() {
    let program = core(&[WORD, READABLE]);
    let spec = v1(&program);
    assert_eq!(definition(&spec, "width").trim(), "((N : Int))");
    assert_eq!(definition(&spec, "word_len").trim(), "((N : Int))");
    let sum = definition(&spec, "sum_n");
    assert!(sum.contains("((A : Int))") && sum.contains("((B : Int))"), "{sum}");
    for (path, src) in v2(&program).iter().filter(|(path, _)| is_lean(path)) {
        assert_eq!(lint_v2_source(path, src), Vec::<String>::new());
        for name in ["N", "A", "B"] {
            assert!(!src.contains(&format!("Int.ofNat {name}")), "{path}\n{src}");
        }
    }
}

#[test]
fn readable_const_parameter_builds_in_lean_v2() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v2(&core(&[WORD, READABLE]), READABLE_PROOFS);
}

#[test]
fn lean_v1_executes_the_closed_program() {
    let open = core(&[WORD, READABLE, RECURSIVE, CLOSED_TESTS]);
    assert!(refusal(&open).starts_with("const-generic-fuel-fn: const-generic fn `countdown`"));
    let closed = lean_exec_program(&open).expect("closes");
    assert!(closed.fns.iter().all(|f| f.generic_params.is_empty()));
    let single = emit_lean_spec(&closed).expect("v1");
    let tests: Vec<_> = open.tests.iter().collect();
    let bare = open.with_tests(Vec::new()).expect("no tests");
    let (batch, _) = batch_source(&bare, &tests).expect("batch");
    for source in [&single, &batch] {
        assert!(!source.contains("(N : Nat)"), "{source}");
    }
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    let single = format!("{single}\ndef main : IO Unit := IO.println KayoSpec.__kayo_test_main\n");
    assert!(run_v1(&single).ends_with("finished:int(8)\n"));
    let batch = run_v1(&batch);
    let results: Vec<&str> = batch.lines().filter(|l| l.starts_with("finished:")).collect();
    assert_eq!(
        results,
        ["finished:int(8)", "finished:int(4)", "finished:int(7)", "finished:int(17)", "finished:int(8)"],
        "{batch}"
    );
}

fn corpus(name: &str) -> CoreProgram {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang/corpus")
        .join(name);
    core(&[&std::fs::read_to_string(path).expect("corpus")])
}

fn v2_refusal(core: &CoreProgram) -> String {
    let Err(LangError::Backend { backend, detail }) = V2Package::from_core(core, "Fix") else {
        panic!("the program must be refused");
    };
    assert_eq!(backend, "lean");
    detail
}

/// A machine whose rule guard, and no rule diff, reads the const parameter.
const GUARD: &str = "machine Counter<const N: Nat> { tapes { x: Int } rule add { x: v => v + 1 } where { requires v < N; } }\n";

/// A machine none of whose rules reads the const parameter that its laws read.
const LAWFUL: &str = "machine Counter<const N: Nat> { tapes { x: Int } rule add { x: v => v + 1 } where { requires v < 10; } }\n";
const STEPS_LAW: &str = "law adds: forall [s1, s2] in Counter::steps. s2.tapes.x == s1.tapes.x + N;\n";
const RUNS_LAW: &str = "law stops: forall [a, .., b] in Counter::runs. b.tapes.x == N;\n";
const LAW_TEST: &str = "test t { let fours = Counter::<4>::run({ x: 0 }); fours.last.tapes.x }\n";

#[test]
fn rule_that_reads_the_const_nat_parameter_is_refused() {
    let rule = "const-generic-machine: rule `add` of machine `Counter` mentions";
    for name in ["393-const-param-machine-rule.kayo", "394-const-param-machine-law.kayo"] {
        let open = corpus(name);
        let detail = refusal(&open);
        assert!(detail.starts_with(rule), "{detail}");
        let closed = lean_exec_program(&open).expect("closes");
        emit_lean_spec(&closed).expect("the closed program is lowered");
    }
    let detail = refusal(&core(&[GUARD]));
    assert!(detail.starts_with(rule), "{detail}");
}

#[test]
fn law_that_reads_the_const_nat_parameter_is_refused() {
    for (law, name) in [(STEPS_LAW, "adds"), (RUNS_LAW, "stops")] {
        let expected =
            format!("const-generic-machine: law `{name}` over machine `Counter` mentions");
        for program in [core(&[LAWFUL, law]), core(&[LAWFUL, law, LAW_TEST])] {
            let detail = refusal(&program);
            assert!(detail.starts_with(&expected), "{detail}");
            let detail = v2_refusal(&program);
            assert!(detail.starts_with(&expected), "{detail}");
        }
    }
    let detail = v2_refusal(&corpus("394-const-param-machine-law.kayo"));
    assert!(
        detail.starts_with("const-generic-machine: law `adds` over machine `Counter` mentions"),
        "{detail}"
    );
    let open = core(&[LAWFUL, STEPS_LAW, LAW_TEST]);
    let closed = lean_exec_program(&open).expect("closes");
    emit_lean_spec(&closed).expect("the closed program is lowered");
    assert!(LeanBackend.emit(&core(&[LAWFUL])).is_ok());
}

/// Spellings that the emitted Lean generates or names unqualified.
const RESERVED: [&str; 12] = [
    "__k_a_0", "__kayo_x", "__req", "__prev", "__dec", "Int", "Bool", "List", "UInt64", "KayoRes",
    "pure", "decide",
];

#[test]
fn binder_with_a_reserved_lean_spelling_is_refused() {
    for name in RESERVED {
        let expected = format!("reserved-identifier: `{name}` in fn `f` ");
        for source in [
            format!("pub fn f<const {name}: Nat>(k: Int) -> Int {{ k + 1 + {name} }}\n"),
            format!("pub fn f<const {name}: Nat>(k: Int) -> Int {{ k + 1 }}\n"),
            format!("pub fn f({name}: Int, k: Int) -> Int {{ k + 1 + {name} }}\n"),
            format!("pub fn f(k: Int) -> Int {{ let {name} = k; k + 1 }}\n"),
        ] {
            let program = core(&[&source]);
            let detail = refusal(&program);
            assert!(detail.starts_with(&expected), "{source}{detail}");
            let detail = v2_refusal(&program);
            assert!(detail.starts_with(&expected), "{source}{detail}");
        }
    }
    let closed = core(&[
        "pub fn f<const __k_a_0: Nat>(k: Int) -> Int { k + 1 + __k_a_0 }\ntest t { f::<40>(1) }\n",
    ]);
    let closed = lean_exec_program(&closed).expect("closes");
    emit_lean_spec(&closed).expect("the closed program has no const parameter");
}

/// A function whose binders have the spellings that the front end synthesizes or that the rule
/// lowering avoids, none of which the emitted Lean generates.
const UNRESERVED: &str = "pub fn g<const K: Nat>(__bits: Int, __inst: Int, __kayo_arg_v: Int, __fold_acc_0: Int, env: Int, n: Int, x: Int) -> Int { __bits + __inst + __kayo_arg_v + __fold_acc_0 + env + n + x + K }\n";

const UNRESERVED_PROOFS: &str = "
open KayoSpec Fix

theorem g_eq (K : Nat) : __kayo_checked_g K 1 2 3 4 5 6 7 = .ok (28 + K) := by
  simp [__kayo_checked_g, KayoInt.kAdd, kayoCheckInt, KayoLift.kLift]
";

#[test]
fn committed_sources_have_no_reserved_binder() {
    LeanBackend.emit(&core(&[UNRESERVED])).expect("v1");
    V2Package::from_core(&core(&[UNRESERVED]), "Fix").expect("v2");
    let mut dirs = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics")];
    let mut checked = 0;
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).expect("dir") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                dirs.push(path);
                continue;
            }
            if path.extension().is_none_or(|ext| ext != "kayo") {
                continue;
            }
            let source = std::fs::read_to_string(&path).expect("read");
            let Ok(open) = crate::lang::elaborate_spec(&source) else {
                continue;
            };
            let closed = lean_exec_program(&open).ok();
            for program in std::iter::once(&open).chain(closed.as_deref()) {
                if let Err(e) = super::reserved::refuse_reserved_binders(program) {
                    panic!("{}: {e:?}", path.display());
                }
                checked += 1;
            }
        }
    }
    assert!(checked > 500, "{checked}");
}

#[test]
fn unreserved_binders_build_in_lean_v2() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v2(&core(&[UNRESERVED]), UNRESERVED_PROOFS);
}

/// Named constants in type indices, and one that no type index names.
const CONSTS: &str = "pub const W: Int = 2 * 4;
pub const A: Int = B + 1;
pub const B: Int = 3;
pub const R: Int = 10;
pub fn fw(w: Word<W>) -> Word<W> { w }
pub fn gw<const N: Nat>(w: Word<W + N>) -> Word<W + N> { w }
pub fn hw(w: Word<2 * W - 1>) -> Word<2 * W - 1> { w }
pub fn aw(w: Word<A>) -> Word<A> { w }
pub fn wide() -> Int { width::<W>() }
pub fn get_w() -> Int { W }
pub fn get_r() -> Int { R }
";

const CONST_PROOFS: &str = "
open KayoSpec Fix

public theorem below_w (n : Int) (h : n < W) : n < 8 := by
  rw [__kayo_const_W_eq] at h
  omega

public theorem get_w_plus_a : __kayo_fn_get_w + A = 12 := by
  simp only [__kayo_fn_get_w]
  have hw := __kayo_const_W_eq
  have ha := __kayo_const_A_eq
  omega

public theorem wide_is_w : __kayo_fn_wide = W := by
  simp only [__kayo_fn_wide, __kayo_fn_width, __kayo_const_W_eq, Id.run, pure]
  omega
";

const BRIDGES: [&str; 2] = ["__kayo_const_W_eq", "__kayo_const_A_eq"];

fn const_program(w: &str) -> CoreProgram {
    core(&[WORD, READABLE, &CONSTS.replace("2 * 4", w)])
}

/// Asserts that `output` of `#print axioms` reports each of `count` theorems, none of which
/// depends on an axiom outside the standard three.
fn assert_standard_axioms(output: &str, count: usize) {
    let reports: Vec<&str> = output.lines().filter(|l| l.contains("depend")).collect();
    assert_eq!(reports.len(), count, "{output}");
    for report in reports {
        let axioms = report
            .split_once('[')
            .map_or("", |(_, list)| list.trim_end_matches(']'));
        for axiom in axioms.split(',').map(str::trim).filter(|a| !a.is_empty()) {
            assert!(
                ["propext", "Classical.choice", "Quot.sound"].contains(&axiom),
                "{report}"
            );
        }
    }
}

#[test]
fn type_used_const_is_a_literal_index_with_a_bridge_theorem() {
    let program = const_program("2 * 4");
    let sources: Vec<String> = std::iter::once(v1(&program))
        .chain(
            v2(&program)
                .into_iter()
                .filter(|(path, _)| is_lean(path))
                .map(|(path, src)| {
                    assert_eq!(lint_v2_source(&path, &src), Vec::<String>::new());
                    src
                }),
        )
        .collect();
    let spec = |s: &&String| s.contains("def W : Int :=");
    assert_eq!(sources.iter().filter(spec).count(), 2);
    for source in sources.iter().filter(spec) {
        for theorem in [
            "theorem __kayo_const_W_eq : W = (8 : Int) := by first | decide +kernel | rfl\n",
            "theorem __kayo_const_A_eq : A = (4 : Int) := by first | decide +kernel | rfl\n",
        ] {
            assert_eq!(source.matches(theorem).count(), 1, "{source}");
        }
        assert_eq!(
            source.matches("theorem __kayo_const_").count(),
            2,
            "{source}"
        );
        assert!(source.contains("def R : Int :=") && source.contains("def B : Int :="));
    }
    let fns: Vec<&String> = sources
        .iter()
        .filter(|s| s.contains("def __kayo_fn_fw "))
        .collect();
    assert_eq!(fns.len(), 2);
    for source in fns {
        for signature in [
            "def __kayo_fn_fw (w : (Word 8)) : (Word 8) :=",
            "def __kayo_fn_gw (N : Nat) (w : (Word (N + 8))) : (Word (N + 8)) :=",
            "def __kayo_fn_hw (w : (Word 15)) : (Word 15) :=",
            "def __kayo_fn_aw (w : (Word 4)) : (Word 4) :=",
        ] {
            assert!(source.contains(signature), "{signature}\n{source}");
        }
        assert!(
            definition(source, "wide").contains("__kayo_fn_width 8 "),
            "{source}"
        );
    }
}

#[test]
fn program_without_a_type_used_const_has_no_bridge_theorem() {
    let program = core(&[
        WORD,
        "pub const R: Int = 10;\npub fn get_r() -> Int { R }\n",
    ]);
    assert!(!v1(&program).contains("__kayo_const_"));
    for (path, src) in v2(&program) {
        assert!(!src.contains("__kayo_const_"), "{path}\n{src}");
    }
}

#[test]
fn downstream_v2_declaration_follows_the_value_of_a_type_used_const() {
    let decls = |w: &str| {
        let pkg = V2Package::from_core(&const_program(w), "Fix").expect("lower");
        let downstream: Vec<_> = (pkg
            .spec
            .iter()
            .chain(&pkg.impl_reviewed)
            .chain(&pkg.impl_subject))
        .filter(|d| d.name != "__types")
        .cloned()
        .collect();
        assert!(downstream.iter().any(|d| d.name == "__kayo_fn_fw"));
        downstream
    };
    assert_eq!(decls("2 * 4"), decls("8"));
    let (eight, sixteen) = (decls("8"), decls("16"));
    let changed: Vec<&str> = (eight.iter().zip(&sixteen))
        .filter(|(a, b)| a != b)
        .map(|(a, _)| a.name.as_str())
        .collect();
    assert_eq!(
        changed,
        [
            "__kayo_fn_fw",
            "__kayo_fn_gw",
            "__kayo_fn_hw",
            "__kayo_fn_wide"
        ]
    );
}

#[test]
fn bridge_theorems_build_in_lean_v1() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    let mut source = v1(&const_program("2 * 4"));
    for theorem in BRIDGES {
        let _ = writeln!(source, "#print axioms KayoSpec.{theorem}");
    }
    assert!(!source.contains("sorry"));
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("Probe.lean");
    std::fs::write(&path, &source).expect("write");
    let result = kayo_process::ProcessSpec::new("lean")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .arg(path)
        .run()
        .expect("lean");
    assert_standard_axioms(&built(&result, &source), BRIDGES.len());
}

#[test]
fn bridge_theorems_rewrite_a_proof_in_lean_v2() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    let dir = build_v2(&const_program("2 * 4"), CONST_PROOFS);
    let mut probe = "import Fix.Proofs\n".to_owned();
    for theorem in BRIDGES {
        let _ = writeln!(probe, "#print axioms Fix.{theorem}");
    }
    for theorem in ["below_w", "get_w_plus_a", "wide_is_w"] {
        let _ = writeln!(probe, "#print axioms Fix.Challenge.{theorem}");
    }
    std::fs::write(dir.path().join("Axioms.lean"), &probe).expect("write");
    let result = kayo_process::ProcessSpec::new("lake")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .current_dir(dir.path())
        .args(["env", "lean", "Axioms.lean"])
        .run()
        .expect("lake");
    assert_standard_axioms(&built(&result, &probe), BRIDGES.len() + 3);
}

/// Deferred consts `X`, `Y` and `Z`, each named like a local binder of the fn its initializer
/// calls: a parameter, a `let` and a fold accumulator.
const DEFERRED_BINDERS: &str = "pub fn f(X: Int) -> Int { X + 1 }
pub const X: Int = f(1);
pub fn g() -> Int { X }
pub fn h(n: Int) -> Int { let Y = n + 1; Y }
pub const Y: Int = h(2);
pub fn s(n: Int) -> Int { List::fold([n], 0, |Z, e| Z + e) }
pub const Z: Int = s(3);
pub fn total() -> Int { X + Y + Z }
";

/// `H` calls a hidden fn. `S` calls only a transparent fn, and its fold accumulator is named
/// like `H`.
const DEFERRED_SIDES: &str = "pub fn hidden(n: Int) -> Int { n + 1 }
pub transparent fn shown(n: Int) -> Int { n + 2 }
pub const H: Int = hidden(1);
pub const S: Int = shown(List::fold([1], 0, |H, e| H + e));
pub fn read_h() -> Int { H }
pub transparent fn t() -> Int { S + 1 }
pub law t_comm: forall n: Int. t() + n == n + S + 1;
";

fn decl_names(decls: &[super::v2::V2Decl]) -> Vec<&str> {
    decls.iter().map(|d| d.name.as_str()).collect()
}

fn decl_at(side: &[&str], name: &str) -> usize {
    side.iter()
        .position(|n| *n == name)
        .unwrap_or_else(|| panic!("no `{name}` in {side:?}"))
}

/// Position of the declaration of fn `name`, whose identifier depends on whether it can refuse.
fn fn_at(side: &[&str], name: &str) -> usize {
    side.iter()
        .position(|n| {
            n.strip_prefix("__kayo_fn_")
                .or_else(|| n.strip_prefix("__kayo_checked_"))
                == Some(name)
        })
        .unwrap_or_else(|| panic!("no fn `{name}` in {side:?}"))
}

fn assert_before(source: &str, first: &str, second: &str) {
    let at = |needle: &str| {
        source
            .find(needle)
            .unwrap_or_else(|| panic!("no `{needle}`\n{source}"))
    };
    assert!(at(first) < at(second), "`{first}` must precede `{second}`\n{source}");
}

#[test]
fn deferred_const_follows_the_fn_whose_binder_has_its_name() {
    let program = core(&[DEFERRED_BINDERS]);
    let spec = v1(&program);
    for (callee, name, reader) in [("f", "X", "g"), ("h", "Y", "total"), ("s", "Z", "total")] {
        let def = format!("def {name} : Int :=");
        assert_before(&spec, &format!("def __kayo_fn_{callee} "), &def);
        assert_before(&spec, &def, &format!("def __kayo_fn_{reader} "));
    }
    let pkg = V2Package::from_core(&program, "Fix").expect("lower");
    let subject = decl_names(&pkg.impl_subject);
    for (callee, name) in [("f", "X"), ("h", "Y"), ("s", "Z")] {
        assert!(fn_at(&subject, callee) < decl_at(&subject, name), "{subject:?}");
        assert!(decl_at(&subject, name) < fn_at(&subject, "total"), "{subject:?}");
    }
}

#[test]
fn deferred_const_named_like_a_binder_builds_in_lean() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v1(&core(&[DEFERRED_BINDERS]));
    build_v2(&core(&[DEFERRED_BINDERS]), "");
}

#[test]
fn deferred_const_is_emitted_in_its_declaring_module() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    std::fs::create_dir(&src).expect("mkdir");
    for (name, contents) in [
        (
            "kayo.toml",
            "[package]\nname = \"deferred-const\"\nversion = \"0.1.0\"\nedition = \"kayo-2026\"\nentry = \"main.kayo\"\n",
        ),
        (
            "lib.kayo",
            "pub fn f(n: Int) -> Int { n + 1 }\npub const C: Int = f(1);\npub fn usec() -> Int { C + 1 }\n",
        ),
        (
            "mid.kayo",
            "import lib::{f, C};\npub const M: Int = f(C);\npub fn usem() -> Int { M }\n",
        ),
        (
            "main.kayo",
            "import lib::{C, usec};\nimport mid::{M, usem};\npub fn both() -> Int { C + M + usec() + usem() }\ntest t { both() }\n",
        ),
    ] {
        std::fs::write(src.join(name), contents).expect("write");
    }
    let program = crate::lang::elaborate_project_or_path(&src).expect("project");
    let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude");
    let output = LeanBackend::emit_modular(&program, &prelude).expect("emit");
    let files: BTreeMap<&str, &str> = output
        .files
        .iter()
        .map(|f| (f.path.as_str(), f.contents.as_str()))
        .collect();
    for (module, name, callee, reader) in [
        ("Spec/Lib.lean", "C", None, "usec"),
        ("Spec/Mid.lean", "M", None, "usem"),
        ("Spec/Lib.lean", "C", Some("f"), "usec"),
    ] {
        let def = format!("def {name} : Int :=");
        for (path, contents) in &files {
            assert_eq!(contents.contains(&def), *path == module, "{name} in {path}\n{contents}");
        }
        assert_before(files[module], &def, &format!("def __kayo_fn_{reader} "));
        if let Some(callee) = callee {
            assert_before(files[module], &format!("def __kayo_fn_{callee} "), &def);
        }
    }
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    let out = dir.path().join("lean");
    let mut sources = String::new();
    for (path, contents) in &files {
        let _ = writeln!(sources, "-- {path}\n{contents}");
        let path = out.join(path);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, contents).expect("write");
    }
    let result = kayo_process::ProcessSpec::new("lake")
        .env("ELAN_TOOLCHAIN", TOOLCHAIN)
        .env("LEAN_NUM_THREADS", "1")
        .current_dir(&out)
        .arg("build")
        .run()
        .expect("lake");
    built(&result, &sources);
}

#[test]
fn deferred_const_takes_the_side_of_the_fns_it_calls() {
    let pkg = V2Package::from_core(&core(&[DEFERRED_SIDES]), "Fix").expect("lower");
    let (spec, subject) = (decl_names(&pkg.spec), decl_names(&pkg.impl_subject));
    assert!(fn_at(&spec, "shown") < decl_at(&spec, "S"), "{spec:?}");
    assert!(decl_at(&spec, "S") < fn_at(&spec, "t"), "{spec:?}");
    assert!(fn_at(&subject, "hidden") < decl_at(&subject, "H"), "{subject:?}");
    assert!(decl_at(&subject, "H") < fn_at(&subject, "read_h"), "{subject:?}");
    assert!(!spec.contains(&"H") && !subject.contains(&"S"));
}

#[test]
fn spec_reader_of_a_hidden_deferred_const_is_refused_in_lean_v2() {
    let hidden = "hidden Subject const `H`, which reaches a non-transparent fn (E-transparent-private-ref)";
    for (reader, who) in [
        ("pub transparent fn bad() -> Int { H + 1 }\n", "transparent fn `bad`"),
        ("pub transparent fn bad(n: Int) -> Int requires n < H { n }\n", "transparent fn `bad`"),
        ("pub law bad: forall n: Int. n + H == H + n;\n", "law `bad`"),
        ("pub law bad: H == 2;\n", "law `bad`"),
        (
            "law_group G@\"1\" { law bad: forall n: Int. n + H == H + n; }\n",
            "law `bad`",
        ),
    ] {
        let program = core(&[DEFERRED_SIDES, reader]);
        assert_eq!(
            v2_refusal(&program),
            format!("{who} refers to {hidden}"),
            "{reader}"
        );
        LeanBackend.emit(&program).expect("v1 has one module");
    }
    let chained = core(&[
        DEFERRED_SIDES,
        "pub const H2: Int = H + 1;\npub transparent fn bad() -> Int { H2 }\n",
    ]);
    assert_eq!(
        v2_refusal(&chained),
        "transparent fn `bad` refers to hidden Subject const `H2`, which reaches a non-transparent fn (E-transparent-private-ref)"
    );
}

#[test]
fn deferred_const_of_a_transparent_fn_builds_in_lean_v2_spec() {
    if !crate::lang::compare::lean_toolchain_available() {
        return;
    }
    build_v1(&core(&[DEFERRED_SIDES]));
    build_v2_targets(&core(&[DEFERRED_SIDES]), "", &["Fix.Spec", "Fix.Impl"]);
}

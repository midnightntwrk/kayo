#![forbid(unsafe_code)]
//! Machine state sets in the statements and `Sem` values of both Lean backends, built with Lean.

use super::const_generic_tests::{build_v1_with, lake_build_v2};
use super::support::check_lean_support;
use super::v2::V2Package;
use super::{LeanClosingPolicy, LeanProfile, LeanUnsupported, emit_lean_spec, lean_type};
use crate::lang::core_ir::{AdmittedStates, CoreProgram, DeclNamespace, TypeExpr};
use crate::lang::slice::SliceProfile;

const CONN: &str =
    "machine Conn { tapes { n: U8 } states { Closed, Open, Busy(U8), Held { by: U8 } }
    rule open(): Closed -> Open { n: x => x } }
";

/// A generic machine that holds machines.
const SWITCH: &str = "machine Sw<T> { tapes { v: T, w: List<T> } rule go() { v: x => x } }
law switch: forall s: Sw<Conn::Open>. s.v is Conn::Open;
law nested: forall s: Sw<Sw<Conn::Open>>. s.v.v is Conn::Open;
machine Slot<T> { tapes { k: U64 } states { Empty, Has(T) } rule fill(d: T): Empty -> Has(d) { k: x => x } }
law payload: forall q: Slot<Conn::Open>. match q { Slot::Has(c) => c is Conn::Open, _ => true };
";

/// One law per type that can hold a machine, true only of the states that the type admits.
const LAWS: &str = "struct Boxed { c: Conn::Open }
struct Gen<T> { c: T }
enum Choice { None, One(Conn::Open), Two { a: U8, c: Conn::{Open, Busy} } }
premise direct: forall c: Conn::{Open, Busy}. c is Conn::Open || c is Conn::Busy(_);
law held: forall c: Conn::Held. c is Conn::Held { by: _ };
law option: forall o: Option<Conn::Open>. match o { Option::Some(c) => c is Conn::Open, Option::None => true };
law result: forall r: Result<U8, Conn::Open>. match r { Result::Err(c) => c is Conn::Open, Result::Ok(_) => true };
law list: forall l: List<Conn::Open>. match l { [c, ..] => c is Conn::Open, _ => true };
law tuple: forall p: (U8, Conn::Open). p.1 is Conn::Open;
law boxed: forall b: Boxed. b.c is Conn::Open;
law generic: forall b: Gen<Conn::Open>. b.c is Conn::Open;
law choice: forall e: Choice. match e { Choice::One(c) => c is Conn::Open, Choice::Two { a: _, c } => c is Conn::Open || c is Conn::Busy(_), Choice::None => true };
law map: forall m: Map<U8, Conn::Open>. true;
law set: forall m: Set<Conn::Open>. true;
law any: forall c: Conn. true;
law full: forall c: Conn::{Closed, Open, Busy, Held}. true;
";

fn core(parts: &[&str]) -> CoreProgram {
    crate::lang::elaborate_spec(&parts.concat()).unwrap_or_else(|e| panic!("{e}"))
}

/// The statement of law `name` in `source`.
fn law<'s>(source: &'s str, name: &str) -> &'s str {
    let start = source
        .find(&format!("def law_{name} : Prop :="))
        .expect("law");
    source[start..].lines().nth(1).expect("statement")
}

/// Each law of [`LAWS`] holds, and its body is false of a machine in a state outside the type.
const LAW_PROOFS: &str = r"
theorem direct_holds : law_direct := by
  rintro ⟨s, n⟩ h; cases s <;> first | rfl | cases h
theorem held_holds : law_held := by
  rintro ⟨s, n⟩ h; cases s <;> first | rfl | cases h
theorem option_holds : law_option := by
  rintro (_ | ⟨s, n⟩) h <;> try rfl
  cases s <;> first | rfl | simp at h
theorem result_holds : law_result := by
  rintro (⟨s, n⟩ | _) h <;> try rfl
  cases s <;> first | rfl | simp at h
theorem list_holds : law_list := by
  rintro (_ | ⟨⟨s, n⟩, l⟩) h <;> try rfl
  have := h _ List.mem_cons_self
  cases s <;> first | rfl | cases this
theorem tuple_holds : law_tuple := by
  rintro ⟨a, ⟨s, n⟩⟩ h; cases s <;> first | rfl | cases h
theorem boxed_holds : law_boxed := by
  rintro ⟨⟨s, n⟩⟩ h; cases s <;> first | rfl | cases h
theorem generic_holds : law_generic := by
  rintro ⟨⟨s, n⟩⟩ h; cases s <;> first | rfl | cases h
theorem choice_holds : law_choice := by
  rintro (_ | ⟨⟨s, n⟩⟩ | ⟨a, ⟨s, n⟩⟩) h <;> try rfl
  all_goals cases s <;> first | rfl | simp at h
theorem direct_needs_the_guard : __kayo_law_direct __KayoHooks.empty ⟨.Closed, 0⟩ = .ok false := rfl
theorem unguarded_is_false :
    ¬ ∀ c : Conn__Inst, __kayo_law_direct __KayoHooks.empty c = .ok true :=
  fun h => nomatch h ⟨.Closed, 0⟩
example (m : KayoMap UInt8 Conn__Inst) : Decidable (∀ p ∈ m.entries, (p.2.__state matches .Open ..)) :=
  inferInstance
";

#[test]
fn a_law_over_a_state_set_holds_of_the_admitted_states_only() {
    let core = core(&[CONN, LAWS]);
    let source = emit_lean_spec(&core).expect("v1");
    for (name, guard) in [
        ("direct", "(c.__state matches .Busy .. | .Open ..) → "),
        ("held", "(c.__state matches .Held ..) → "),
        (
            "option",
            "((match o with | some __wf1 => decide (__wf1.__state matches .Open ..) | _ => true) = true) → ",
        ),
        ("list", "(∀ __wf1 ∈ l, (__wf1.__state matches .Open ..)) → "),
        ("generic", "(b.c.__state matches .Open ..) → "),
        (
            "map",
            "m.WF → (∀ __wf1 ∈ m.entries, (__wf1.2.__state matches .Open ..)) → ",
        ),
        (
            "set",
            "m.WF → (∀ __wf1 ∈ m.elems, (__wf1.__state matches .Open ..)) → ",
        ),
        ("any", ""),
        ("full", ""),
    ] {
        let (_, statement) = law(&source, name).split_once("), ").expect("binder");
        assert_eq!(
            statement.split_once("__kayo_law_").expect("body").0,
            guard,
            "{name}"
        );
    }
    if crate::lang::compare::lean_toolchain_available() {
        build_v1_with(&core, LAW_PROOFS);
    }
}

/// Builds the Lean v2 package of `core` with `proofs`, where only the scaffolded goals are a
/// `sorry`.
fn build_v2(core: &CoreProgram, proofs: &str) {
    let (_, log) = lake_build_v2(core, proofs, &["Fix.Spec", "Fix.Impl", "Fix.Proofs"]);
    let goals = core.refinements.len() + core.laws.iter().filter(|l| !l.is_premise).count();
    assert_eq!(
        log.matches("declaration uses `sorry`").count(),
        goals,
        "{log}"
    );
}

/// `core` with only `R` and `laws`, without the fuel-bounded helpers of the held machines.
fn sliced(core: &CoreProgram, laws: &[&str]) -> CoreProgram {
    let laws = laws.iter().map(|l| (DeclNamespace::Law, (*l).to_owned()));
    let roots: Vec<_> = core
        .refinements
        .iter()
        .map(|r| (DeclNamespace::Refinement, r.name.clone()))
        .chain(laws)
        .collect();
    core.try_slice(&roots, SliceProfile::Lean).expect("slice")
}

/// Both sides hold a restricted machine and take one as an input.
const REFINEMENT: &str = "abi Port { rule bump(); rule put(d: Conn::Open); }
machine Impl : Port { tapes { c: Conn::Open, k: U64 } rule bump() { k: x => x } rule put(d: Conn::Open) { c: _ => d } }
machine Spec : Port { tapes { c: Conn::Open, m: Map<U8, Conn::Open> } rule bump() { c: x => x } rule put(d: Conn::Open) { c: _ => d } }
premise opened: forall c: Conn::Open. c is Conn::Open;
refinement R : Impl => Spec { observes = { bump, put }; }
";

const REFINEMENT_PROOFS: &str = r"
open Fix
theorem opened_holds : Premises.law_opened := by
  rintro ⟨s, n⟩ h; cases s <;> first | rfl | cases h
example (n : UInt8) (m) :
    ¬ R.Spec.sem.init () (⟨⟨⟨.Closed, n⟩, m⟩, ()⟩, .idle) := by
  rintro ⟨_, h, _⟩; cases h
example (n : UInt8) : R.Spec.sem.init () (⟨⟨⟨.Open, n⟩, ⟨[]⟩⟩, ()⟩, .idle) :=
  ⟨rfl, rfl, List.Pairwise.nil, by simp⟩
example (n : UInt8) : ¬ R.admitted (.put ⟨.Closed, n⟩) := nofun
example (n : UInt8) (c) :
    ¬ ∃ s, R.Spec.sem.step (c, .idle) [.input (.put ⟨.Closed, n⟩)] s := by
  rintro ⟨_, ⟨_, _, _, h, a⟩ | ⟨_, _, _, _, h, _⟩⟩
  · cases h; cases a
  · cases h
example (n : UInt8) (c) :
    R.Spec.sem.step (c, .idle) [.input (.put ⟨.Open, n⟩)] (c, .call (.put ⟨.Open, n⟩)) :=
  .inl ⟨_, rfl, rfl, rfl, rfl⟩
example (c) : R.Spec.sem.step (c, .idle) [.input .bump] (c, .call .bump) :=
  .inl ⟨_, rfl, rfl, rfl, trivial⟩
";

#[test]
fn a_sem_starts_with_and_takes_only_machines_in_the_admitted_states() {
    let core = sliced(&core(&[CONN, REFINEMENT]), &["opened"]);
    V2Package::from_core(&core, "Fix").expect("lower");
    if crate::lang::compare::lean_toolchain_available() {
        build_v2(&core, REFINEMENT_PROOFS);
    }
}

/// The refinement `R : imp => spec` over generic sides with rows of a generic `abi`.
fn generic(imp: &str, spec: &str) -> CoreProgram {
    let source = format!(
        "abi Port<T> {{ rule bump(); rule put(d: T) -> T; }}
machine Impl<T> : Port<T> {{ tapes {{ c: T, k: U64 }} rule bump() {{ k: x => x }} rule put(d: T) -> T {{ c: _ => d }} where {{ d }} }}
machine Spec<T> : Port<T> {{ tapes {{ c: T, l: List<T> }} rule bump() {{ c: x => x }} rule put(d: T) -> T {{ c: _ => d }} where {{ d }} }}
refinement R : {imp} => {spec} {{ observes = {{ bump, put }}; }}
"
    );
    sliced(&core(&[CONN, &source]), &[])
}

const GENERIC_PROOFS: &str = r"
example (n : UInt8) (l) : ¬ R.Spec__Conn.sem.init () (⟨⟨⟨.Closed, n⟩, l⟩, ()⟩, .idle) := by
  rintro ⟨_, h, _⟩; cases h
example (n m : UInt8) :
    ¬ R.Spec__Conn.sem.init () (⟨⟨⟨.Open, n⟩, [⟨.Closed, m⟩]⟩, ()⟩, .idle) := by
  rintro ⟨_, _, h⟩; cases h _ List.mem_cons_self
example (n m : UInt8) :
    R.Spec__Conn.sem.init () (⟨⟨⟨.Open, n⟩, [⟨.Open, m⟩]⟩, ()⟩, .idle) :=
  ⟨rfl, rfl, by simp⟩
example (n : UInt8) : ¬ R.admitted (.put ⟨.Closed, n⟩) := nofun
example (n : UInt8) : R.admitted (.put ⟨.Open, n⟩) := rfl
";

#[test]
fn a_state_set_in_the_arguments_of_a_side_constrains_its_sem() {
    let core = generic("Impl<Conn::Open>", "Spec<Conn::Open>");
    let closed = LeanClosingPolicy::ClosedUses.close(&core).expect("closes");
    check_lean_support(&closed, LeanProfile::Refine)
        .map(|_| ())
        .expect("supported");
    let pkg = V2Package::from_core(&core, "Fix").expect("lower");
    for (sem, wf) in [
        ("R.Impl__Conn", "(c.tapes.c.__state matches .Open ..)\n"),
        (
            "R.Spec__Conn",
            "((c.tapes.c.__state matches .Open ..) ∧ (∀ __wf1 ∈ c.tapes.l, (__wf1.__state matches .Open ..)))\n",
        ),
    ] {
        let source = &pkg
            .sems
            .iter()
            .find(|s| s.machine == sem)
            .expect("Sem")
            .source;
        assert!(
            source.contains(&format!(
                "def {sem}.wf (c : {}Cfg) : Prop :=\n  {wf}",
                &sem[2..]
            )),
            "{source}"
        );
    }
    if crate::lang::compare::lean_toolchain_available() {
        build_v2(&core, GENERIC_PROOFS);
    }

    let plain = V2Package::from_core(&generic("Impl<Conn>", "Spec<Conn>"), "Fix").expect("lower");
    assert!(
        plain
            .sems
            .iter()
            .all(|s| !s.source.contains(".wf") && !s.source.contains("admitted"))
    );
}

fn refusals(core: &CoreProgram, profile: LeanProfile) -> LeanUnsupported {
    let closed = LeanClosingPolicy::ClosedUses.close(core).expect("closes");
    let refusal = check_lean_support(&closed, profile).err().expect("refused");
    let lowered = match profile {
        LeanProfile::Exec => emit_lean_spec(&closed).err(),
        LeanProfile::Refine => V2Package::from_core(core, "Fix").err(),
    };
    assert_eq!(lowered, Some(refusal.clone().into_error()));
    refusal
}

fn restricted(ty: TypeExpr, states: &[&str]) -> TypeExpr {
    let states: AdmittedStates = states.iter().map(|s| (*s).to_owned()).collect();
    TypeExpr::MachineStates(Box::new(ty), states)
}

fn conn_open() -> TypeExpr {
    restricted(TypeExpr::Named("Conn".to_owned(), Vec::new()), &["Open"])
}

#[test]
fn a_state_set_that_a_sem_cannot_state_is_refused() {
    let one_machine = generic("Impl<Conn::Open>", "Impl<Conn::Open>");
    V2Package::from_core(&one_machine, "Fix").expect("both sides agree");
    let machine = |name: &str| name.to_owned();
    let twice = core(&[
        CONN,
        "machine Hold<T> { tapes { c: T, k: U64 } rule bump() { k: x => x } }
refinement R : Hold<Conn::Open> => Hold<Conn> { }
",
    ]);
    assert_eq!(
        refusals(&sliced(&twice, &[]), LeanProfile::Refine),
        LeanUnsupported::ConflictingSides {
            refinement: machine("R"),
            machine: machine("Hold__Conn")
        }
    );
    // The checker refuses a side with a state set of its own.
    let own = core(&[CONN, "refinement R : Conn => Conn { }\n"]);
    let own = sliced(&own, &[]);
    let own = own
        .try_reseal(|p| p.refinements[0].spec_ty = conn_open())
        .expect("reseal");
    assert_eq!(
        refusals(&own, LeanProfile::Refine),
        LeanUnsupported::RestrictedSide {
            refinement: machine("R"),
            machine: machine("Conn")
        }
    );
    let recursive = core(&[
        CONN,
        "struct Tree { c: Conn::Open, next: List<Tree> }\nlaw tree: forall t: Tree. true;\n",
    ]);
    assert_eq!(
        refusals(&recursive, LeanProfile::Exec),
        LeanUnsupported::RecursiveCollection("Tree".to_owned())
    );
}

/// `ty` as the type of the first tape of `Spec`, the specification of [`REFINEMENT`].
fn with_tape(ty: TypeExpr) -> CoreProgram {
    let core = core(&[
        CONN,
        "machine Impl { tapes { k: U64 } rule bump() { k: x => x } }
machine Spec { tapes { c: Pool<Conn>, k: U64 } rule bump() { k: x => x } }
refinement R : Impl => Spec { }
",
    ]);
    sliced(&core, &[])
        .try_reseal(|p| {
            let spec = p
                .machines
                .iter_mut()
                .find(|m| m.name == "Spec")
                .expect("Spec");
            spec.tapes[0].ty = ty;
        })
        .expect("reseal")
}

/// The checker refuses `Pool<Conn::Open>` and `Trace<Conn::Open>`, so these programs are edited.
#[test]
fn a_pool_or_trace_of_a_restricted_machine_is_one_of_the_machine() {
    let conn = || TypeExpr::Named("Conn".to_owned(), Vec::new());
    let pool = |m| TypeExpr::Pool(Box::new(m));
    let trace = |m| TypeExpr::Trace(Box::new(m));
    for m in [conn(), conn_open()] {
        assert_eq!(lean_type(&trace(m.clone())), "(List ConnStepRec)");
        assert_eq!(lean_type(&pool(m.clone())), lean_type(&pool(conn())));
        assert!(!lean_type(&pool(m.clone())).contains("KayoMap"));
        assert!(matches!(
            refusals(&with_tape(pool(m)), LeanProfile::Refine),
            LeanUnsupported::MachinePoolTape(_)
        ));
    }

    let first =
        "query last(t: Trace<Conn>, p: Pool<Conn>) -> U8 { List::fold(t, 0, |a, s| s.tapes.n) }\n";
    let core = core(&[CONN, first]);
    let edited = core
        .try_reseal(|p| {
            p.queries[0].params[0].ty = trace(conn_open());
            p.queries[0].params[1].ty = pool(conn_open());
        })
        .expect("reseal");
    let source = emit_lean_spec(&edited).expect("v1");
    assert_eq!(source, emit_lean_spec(&core).expect("v1"));
    assert!(source.contains("(t : (List ConnStepRec))"), "{source}");
}

const KEEP: &str = "machine Keep { tapes { c: Conn::Open, k: U64 }
    rule tick() { k: x => x } rule put(d: Conn::Open) { c: _ => d } }
law steps: forall [a, b] in Keep::steps. b.tapes.c is Conn::Open;
law runs: forall [a, .., b] in Keep::runs. a.tapes.c is Conn::Open;
";

const KEEP_PROOFS: &str = r"
theorem steps_holds : law_steps := by
  rintro hooks ⟨⟨⟨s, n⟩, k⟩, st⟩ c2 ev0 ev lbl h l fired
  cases fired with
  | auto a => cases a
  | input_tick_0 hit => cases s <;> cases h <;> cases hit <;> rfl
  | input_put_1 d hit => rcases d with ⟨s, m⟩; cases s <;> cases l <;> cases hit <;> rfl
theorem last_is_ok {α : Type} (a : α) (l : List α) : ∃ z, kayoListLast (a :: l) = .ok z := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons b l ih => exact ih b
theorem runs_holds : law_runs := by
  rintro hooks tr ⟨⟨⟨⟨⟨s, n⟩, k⟩, st, ev⟩, rest, rfl, _, _, h⟩, _⟩
  cases s <;> cases h
  rcases rest with _ | ⟨r, rest⟩
  · rfl
  · have ⟨z, e⟩ := last_is_ok (α := KeepStepRec) ⟨⟨⟨.Open, n⟩, k⟩, st, ev⟩ (r :: rest)
    simp only [__kayo_law_runs, e]; rfl
";

#[test]
fn a_law_over_steps_or_runs_starts_and_continues_in_the_admitted_states() {
    let core = core(&[CONN, KEEP]);
    let source = emit_lean_spec(&core).expect("v1");
    let label = "((match lbl with | .input_put_1 __wf1 => decide (__wf1.__state matches .Open ..) | _ => true) = true)";
    let steps = law(&source, "steps");
    assert!(
        steps.contains(&format!(
            "), (c1.tapes.c.__state matches .Open ..) → {label} → KeepStep hooks c1 lbl"
        )),
        "{steps}"
    );
    let runs = law(&source, "runs");
    assert!(
        runs.contains("r.event = Option.none ∧ (r.tapes.c.__state matches .Open ..))"),
        "{runs}"
    );
    assert!(
        runs.contains(&format!(
            "(fun c lbl out => {label} ∧ KeepStep hooks c lbl out) tr → "
        )),
        "{runs}"
    );
    if crate::lang::compare::lean_toolchain_available() {
        build_v1_with(&core, KEEP_PROOFS);
    }
}

const SWITCH_PROOFS: &str = r"
theorem switch_holds : Laws.law_switch := by
  rintro ⟨⟨s, n⟩, w⟩ h; cases s <;> first | rfl | cases h.1
theorem nested_holds : Laws.law_nested := by
  rintro ⟨⟨⟨s, n⟩, w⟩, x⟩ h; cases s <;> first | rfl | cases h.1.1
theorem payload_holds : Laws.law_payload := by
  rintro ⟨_ | ⟨⟨s, n⟩⟩, k⟩ h <;> try rfl
  cases s <;> first | rfl | simp at h
";

#[test]
fn a_state_set_in_a_machine_argument_reaches_tapes_and_state_payloads() {
    let core = core(&[
        CONN,
        SWITCH,
        "machine Impl { tapes { k: U64 } rule bump() { k: x => x } }
refinement R : Impl => Impl { }
",
    ]);
    let core = sliced(&core, &["switch", "nested", "payload"]);
    let pkg = V2Package::from_core(&core, "Fix").expect("lower");
    let payload = &pkg
        .laws
        .iter()
        .find(|l| l.name == "payload")
        .expect("law")
        .source;
    let guard = "((match q.__state with | .Has __wf1 => decide (__wf1.__state matches .Open ..) | _ => true) = true) → ";
    assert!(payload.contains(guard), "{payload}");
    if crate::lang::compare::lean_toolchain_available() {
        build_v2(&core, SWITCH_PROOFS);
    }
}

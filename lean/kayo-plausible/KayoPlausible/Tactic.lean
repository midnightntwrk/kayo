module

public import KayoPlausible.Relational
public meta import KayoPlausible.Relational
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.GuardMsgs
public meta import Lean.Compiler.Options

@[expose] public section
namespace KayoPlausible

inductive Verdict where
  | holds
  | fails
  | vacuous
  | unknown
  deriving BEq, DecidableEq, Repr

namespace Verdict

def ofCheck : Option Bool → Verdict
  | some true => holds
  | some false => fails
  | none => unknown

def toCheck : Verdict → Option Bool
  | holds => some true
  | fails => some false
  | vacuous | unknown => none

def and : Verdict → Verdict → Verdict
  | fails, _ | _, fails => fails
  | unknown, _ | _, unknown => unknown
  | vacuous, vacuous => vacuous
  | _, _ => holds

def or : Verdict → Verdict → Verdict
  | holds, _ | _, holds => holds
  | vacuous, _ | _, vacuous => vacuous
  | fails, fails => fails
  | _, _ => unknown

end Verdict

class Witnessed {P : Sort _} (p : P) where
  property : Property
  verdict : property.Input → Verdict
  values : property.Input → List String
  check_eq : ∀ x, property.check x = (verdict x).toCheck

def Witnessed.constant (v : Verdict) : Property := .constant v.toCheck

instance (priority := low) (p : Prop) [Decidable p] : Witnessed p where
  property := Witnessed.constant (.ofCheck (some (decide p)))
  verdict _ := .ofCheck (some (decide p))
  values _ := []
  check_eq _ := rfl

instance (pre post : Prop) [Decidable pre] [h : Witnessed post] : Witnessed (pre → post) :=
  if pre then ⟨h.property, h.verdict, h.values, h.check_eq⟩
  else ⟨Witnessed.constant .vacuous, fun _ => .vacuous, fun _ => [], fun _ => rfl⟩

def Property.bothVerdict {p q : Property} (combine : Verdict → Verdict → Verdict)
    (vp : p.Input → Verdict) (vq : q.Input → Verdict) (s : Option p.Input × Option q.Input) :
    Verdict :=
  combine ((s.1.map vp).getD .unknown) ((s.2.map vq).getD .unknown)

def Property.both (combine : Verdict → Verdict → Verdict) (p q : Property)
    (vp : p.Input → Verdict) (vq : q.Input → Verdict) : Property where
  Input := Option p.Input × Option q.Input
  generate := do
    let a ← p.generate
    let b ← q.generate
    pure (some (a, b))
  shrink s :=
    (match s.1 with
      | some a => (p.shrink a).map fun a' => (some a', s.2)
      | none => []) ++
    (match s.2 with
      | some b => (q.shrink b).map fun b' => (s.1, some b')
      | none => [])
  check s := (Property.bothVerdict combine vp vq s).toCheck
  render s :=
    String.intercalate ", "
      (((s.1.map p.render).toList ++ (s.2.map q.render).toList).filter (!·.isEmpty))

def Witnessed.bothValues {p q : Property} (vp : p.Input → List String)
    (vq : q.Input → List String) (s : Option p.Input × Option q.Input) : List String :=
  (s.1.map vp).getD [] ++ (s.2.map vq).getD []

instance (p q : Prop) [hp : Witnessed p] [hq : Witnessed q] : Witnessed (p ∧ q) where
  property := .both .and hp.property hq.property hp.verdict hq.verdict
  verdict := Property.bothVerdict .and hp.verdict hq.verdict
  values := Witnessed.bothValues hp.values hq.values
  check_eq _ := rfl

instance (p q : Prop) [hp : Witnessed p] [hq : Witnessed q] : Witnessed (p ∨ q) where
  property := .both .or hp.property hq.property hp.verdict hq.verdict
  verdict := Property.bothVerdict .or hp.verdict hq.verdict
  values := Witnessed.bothValues hp.values hq.values
  check_eq _ := rfl

instance {α : Type} [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Prop)
    [h : ∀ x, Witnessed (p x)] : Witnessed (∀ x, p x) where
  property := Property.quantify fun x => (h x).property
  verdict s := (h s.x).verdict s.inner
  values s := reprStr s.x :: (h s.x).values s.inner
  check_eq s := s.ok.trans ((h s.x).check_eq s.inner)

def Witnessed.discards {P : Sort _} (p : P) [h : Witnessed p] (cfg : Config) :
    Nat → Nat → Rng → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, vacuous, unknown => (vacuous, unknown)
  | fuel + 1, i, rng, passed, vacuous, unknown =>
    let draw := h.property.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng
    match draw.1.map h.verdict with
    | some .fails => (vacuous, unknown)
    | some .holds =>
      if passed + 1 = cfg.tests then (vacuous, unknown)
      else discards p cfg fuel (i + 1) draw.2 (passed + 1) vacuous unknown
    | some .vacuous =>
      if vacuous + unknown + 1 ≥ cfg.maxDiscards then (vacuous + 1, unknown)
      else discards p cfg fuel (i + 1) draw.2 passed (vacuous + 1) unknown
    | some .unknown | none =>
      if vacuous + unknown + 1 ≥ cfg.maxDiscards then (vacuous, unknown + 1)
      else discards p cfg fuel (i + 1) draw.2 passed vacuous (unknown + 1)

def Witnessed.report {P : Sort _} (p : P) [h : Witnessed p] (tests : Nat) : Lean.Syntax :=
  let cfg : Config := { tests }
  let atoms := match h.property.search cfg with
    | .passed xs => ["passed", toString xs.length]
    | .gaveUp n k =>
      let (vacuous, unknown) :=
        if tests = 0 then (0, 0)
        else Witnessed.discards p cfg (cfg.tests + cfg.maxDiscards) 0 ⟨cfg.seed⟩ 0 0 0
      ["gaveUp", toString n, toString k, toString vacuous, toString unknown]
    | .falsified x steps trial => "falsified" :: toString trial :: toString steps :: h.values x.val
  .node .none `null (atoms.map (.atom .none)).toArray

end KayoPlausible

open Lean Meta Elab Tactic

namespace KayoPlausible.Tactic

meta def run (target : Expr) (tests : Nat) : MetaM (List String) := do
  let inst ← try synthInstance (← mkAppM ``Witnessed #[target]) catch _ =>
    throwError "kayo_plausible cannot test the goal: each quantified type needs Arbitrary, \
      Shrinkable, and Repr instances, and each proposition needs a Decidable instance{indentExpr target}"
  let value ← mkAppOptM ``Witnessed.report #[none, target, inst, mkNatLit tests]
  let stx ← withoutModifyingEnv do
    let name ← mkAuxDeclName `_kayo_plausible
    modifyEnv (markMeta · name)
    withOptions (Elab.async.set · false) do
    withOptions (Compiler.compiler.postponeCompile.set · false) do
    withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
      addAndCompile <| .defnDecl {
        name, levelParams := [], type := mkConst ``Lean.Syntax, value
        hints := .opaque, safety := .safe }
    match (evalSyntaxConstant (← getEnv) (← getOptions) name).run with
    | .ok stx => pure stx
    | .error e => throwError "kayo_plausible could not evaluate the check: {e}"
  return stx.getArgs.toList.map (·.getAtomVal)

meta def witnessTerm (type : Expr) (text : String) : TermElabM (Option Expr) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return none
  try
    let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    return if e.hasMVar then none else some e
  catch _ => return none

meta def explain (target : Expr) (values : List String) : TermElabM MessageData := do
  let mut body := target
  let mut rest := values
  let mut premises := #[]
  let mut lines := #[]
  for _ in [:target.getNumHeadForalls] do
    let .forallE name type next _ := body | break
    if ← isProp type then
      if next.hasLooseBVars then break
      premises := premises.push type
      body := next
    else
      let text :: tail := rest | break
      let some e ← witnessTerm type text | break
      lines := lines.push m!"\n  {name} := {e}"
      body := next.instantiate1 e
      rest := tail
  for text in rest do
    lines := lines.push m!"\n  {text}"
  let failed ← premises.foldrM (fun p q => pure (mkForall `h .default p q)) body
  return lines.foldl (· ++ ·) m!"" ++ (if rest.isEmpty then m!"\nfalse instance:{indentExpr failed}" else m!"")

syntax (name := kayoPlausible) "kayo_plausible" (ppSpace num)? : tactic

@[tactic kayoPlausible]
meta def evalKayoPlausible : Tactic := fun stx => withMainContext do
  let tests := (stx[1].getOptional?.map (·.isNatLit?.getD 100)).getD 100
  let hyps := (← getLCtx).getFVars.filterM fun x => return !(← x.fvarId!.getDecl).isImplementationDetail
  let target ← instantiateMVars (← mkForallFVars (← hyps) (← getMainTarget))
  if target.hasMVar || target.hasLevelParam then
    throwError "kayo_plausible needs a goal without metavariables or universe parameters{indentExpr target}"
  match ← run target tests with
  | ["passed", n] =>
    unless n == toString tests do
      throwError "kayo_plausible gave up: {n} of {tests} trials passed"
  | ["gaveUp", n, k, vacuous, unknown] =>
    throwError "kayo_plausible gave up: {n} of {tests} trials passed and {k} trials were discarded \
      ({vacuous} vacuous, {unknown} unknown)"
  | "falsified" :: trial :: steps :: values =>
    throwError "kayo_plausible falsified the goal on trial {trial} after {steps} shrinks\
      {← explain target values}"
  | other => throwError "kayo_plausible read an unknown report {other}"

end KayoPlausible.Tactic

namespace KayoPlausible.TacticTest

set_option Elab.async false

/-- error: kayo_plausible gave up: 0 of 0 trials passed and 0 trials were discarded (0 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, x = x := by
  kayo_plausible 0

/--
error: kayo_plausible falsified the goal on trial 14 after 3 shrinks
  x := 255
  y := 1
false instance:
  1 ≠ 0 → 255 + 1 > 255
-/
#guard_msgs in
example : ∀ x : UInt8, ∀ y : Int, y ≠ 0 → x + 1 > x := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  n := 0
false instance:
  0 = 1
-/
#guard_msgs in
example (n : Nat) : n = 1 := by
  kayo_plausible

#guard_msgs in
example : ∀ x y : Nat, x + y = y + x := by
  kayo_plausible 500
  omega

/--
error: kayo_plausible cannot test the goal: each quantified type needs Arbitrary, Shrinkable, and Repr instances, and each proposition needs a Decidable instance
  ∀ (f : Nat → Nat), f 0 = 0
-/
#guard_msgs in
example : ∀ f : Nat → Nat, f 0 = 0 := by
  kayo_plausible

#guard_msgs in
example : ∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x ≤ 10) := by
  kayo_plausible
  omega

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x < 0 → True) ∧ (x < 0 → True) := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  x := 0
false instance:
  (0 > 5 → 0 > 0) ∧ (0 ≤ 5 → 0 > 10)
-/
#guard_msgs in
example : ∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x > 10) := by
  kayo_plausible

/-- error: kayo_plausible gave up: 45 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x == 0) → True := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x == 123456789) → True := by
  kayo_plausible

end KayoPlausible.TacticTest

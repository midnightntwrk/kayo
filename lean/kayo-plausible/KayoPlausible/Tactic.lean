module

public import KayoPlausible.Relational
public meta import KayoPlausible.Relational
public import KayoPrelude.RefineLayer
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.GuardMsgs
public meta import Lean.Compiler.Options

@[expose] public section
namespace KayoPlausible

open KayoPrelude

structure ExecSem (St Ev K : Type) where
  step : St → Option (List Ev × St)
  term : St → Option (List Ev × K × St) := fun _ => none

namespace ExecSem

variable {St Ev K : Type}

def plus [BEq Ev] (m : ExecSem St Ev K) (ok : St → Bool) : Nat → St → List Ev → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, es =>
    match m.step s with
    | none => some false
    | some (es1, s') =>
      match es1.isPrefixOf? es with
      | none => some false
      | some rest => if rest.isEmpty && ok s' then some true else m.plus ok fuel s' rest

def ends (m : ExecSem St Ev K) : Nat → St → Option (Option (List Ev × K × St))
  | 0, _ => none
  | fuel + 1, s =>
    match m.term s with
    | some e => some (some e)
    | none =>
      match m.step s with
      | none => some none
      | some (es0, s') => (m.ends fuel s').map (·.map fun (es, k, t) => (es0 ++ es, k, t))

def sameEnd [BEq Ev] [BEq K] {A B : Type} (b : ExecSem B Ev K)
    (relCall : K → A → B → Bool) (fuel : Nat) (e : List Ev × K × A) (t : B) : Option Bool :=
  match b.ends fuel t with
  | none => none
  | some none => some false
  | some (some (es, k, t')) => some (e.1 == es && e.2.1 == k && relCall k e.2.2 t')

theorem isPrefixOf?_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ t : List α}, l₁.isPrefixOf? l₂ = some t → l₂ = l₁ ++ t
  | [], _, _, h => by simpa [List.isPrefixOf?] using h
  | _ :: _, [], _, h => by simp [List.isPrefixOf?] at h
  | x :: l₁, y :: l₂, t, h => by
    simp only [List.isPrefixOf?] at h
    split at h
    · rename_i hxy
      rw [eq_of_beq hxy, isPrefixOf?_append h]
      rfl
    · cases h

structure Sound {E F : Iface} (S : Sem E F Ev) (m : ExecSem S.St Ev (End E F)) : Prop where
  step : ∀ {s es s'}, m.step s = some (es, s') → S.step s es s'
  term : ∀ {s es k s'}, m.term s = some (es, k, s') → S.Term s es k s'

section Sound

variable {E F : Iface} {S : Sem E F Ev} {m : ExecSem S.St Ev (End E F)}

theorem plus_sound [BEq Ev] [LawfulBEq Ev] (h : m.Sound S) (ok : S.St → Bool) :
    ∀ fuel s es, m.plus ok fuel s es = some true → ∃ s', S.Plus s es s' ∧ ok s' = true
  | 0, _, _, hp => by simp [plus] at hp
  | fuel + 1, s, es, hp => by
    simp only [plus] at hp
    split at hp
    · cases hp
    · rename_i es1 s' hs
      split at hp
      · cases hp
      · rename_i rest hpre
        have he := isPrefixOf?_append hpre
        split at hp
        · rename_i hok
          simp at hok
          refine ⟨s', ?_, hok.2⟩
          rw [he, hok.1, List.append_nil]
          exact .single (h.step hs)
        · obtain ⟨t, ht, hokt⟩ := plus_sound h ok fuel s' rest hp
          exact ⟨t, .cons (h.step hs) ht he, hokt⟩

theorem ends_sound (h : m.Sound S) :
    ∀ fuel s {es k s'}, m.ends fuel s = some (some (es, k, s')) → S.EndsWith s es k s'
  | 0, _, _, _, _, he => by simp [ends] at he
  | fuel + 1, s, es, k, s', he => by
    simp only [ends] at he
    split at he
    · rename_i e ht
      cases he
      exact .ofTerm (h.term ht)
    · split at he
      · cases he
      · rename_i es0 t hs
        match hr : m.ends fuel t, he with
        | none, he => simp at he
        | some none, he => simp at he
        | some (some (es1, k1, t1)), he =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .prepend (.single (h.step hs)) (ends_sound h fuel t hr)

theorem sameEnd_sound [BEq Ev] [LawfulBEq Ev] [BEq (End E F)] [LawfulBEq (End E F)] {A : Type}
    (h : m.Sound S) {relCall : End E F → A → S.St → Bool} {fuel : Nat}
    {e : List Ev × End E F × A} {t : S.St} (hs : sameEnd m relCall fuel e t = some true) :
    ∃ t', S.EndsWith t e.1 e.2.1 t' ∧ relCall e.2.1 e.2.2 t' = true := by
  unfold sameEnd at hs
  split at hs
  · cases hs
  · cases hs
  · rename_i es k t' hr
    simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, hc⟩ := hs
    exact ⟨t', ends_sound h fuel t hr, hc⟩

end Sound

end ExecSem

structure SimUpCheck (I S Ev K : Type) where
  impl : ExecSem I Ev K
  spec : ExecSem S Ev K
  rel : I → S → Bool
  relCall : K → I → S → Bool := fun _ _ _ => true
  measure : I → Nat := fun _ => 0

structure SimDownCheck (I S Ev K : Type) where
  impl : ExecSem I Ev K
  spec : ExecSem S Ev K
  rel : S → I → Bool
  relCall : K → S → I → Bool := fun _ _ _ => true

variable {I S Ev K : Type} [BEq Ev] [BEq K]

def SimUpCheck.step (c : SimUpCheck I S Ev K) (fuel : Nat) (s1 : I) (s2 : S) : Option Bool :=
  if !c.rel s1 s2 then none else
    match c.impl.step s1 with
    | none => none
    | some (es, s1') =>
      if es.isEmpty && c.measure s1' < c.measure s1 && c.rel s1' s2 then some true
      else c.spec.plus (c.rel s1') fuel s2 es

def SimUpCheck.ends (c : SimUpCheck I S Ev K) (fuel : Nat) (s1 : I) (s2 : S) : Option Bool :=
  if !c.rel s1 s2 then none else
    match c.impl.term s1 with
    | none => none
    | some e => ExecSem.sameEnd c.spec c.relCall fuel e s2

def SimDownCheck.ends (c : SimDownCheck I S Ev K) (fuel : Nat) (s2 : S) (s1 : I) : Option Bool :=
  if !c.rel s2 s1 then none else
    match c.spec.ends fuel s2 with
    | some (some e) => ExecSem.sameEnd c.impl c.relCall fuel e s1
    | _ => none

section Sound

variable {E F : Iface} {Ev : Type} [BEq Ev] [LawfulBEq Ev] {impl spec : Sem E F Ev}

theorem SimUpCheck.step_sound {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    (hs : c.impl.step s1 = some (es, s1')) (hc : c.step fuel s1 s2 = some true) :
    (∃ s2', spec.Plus s2 es s2' ∧ c.rel s1' s2' = true) ∨
      (es = [] ∧ c.measure s1' < c.measure s1 ∧ c.rel s1' s2 = true) := by
  unfold SimUpCheck.step at hc
  split at hc
  · cases hc
  · simp only [hs] at hc
    split at hc
    · rename_i hok
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hok
      exact .inr ⟨hok.1.1, hok.1.2, hok.2⟩
    · exact .inl (ExecSem.plus_sound h _ fuel s2 es hc)

theorem SimUpCheck.ends_sound [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    {k : End E F} (ht : c.impl.term s1 = some (es, k, s1')) (hc : c.ends fuel s1 s2 = some true) :
    ∃ s2', spec.EndsWith s2 es k s2' ∧ c.relCall k s1' s2' = true := by
  unfold SimUpCheck.ends at hc
  split at hc
  · cases hc
  · simp only [ht] at hc
    exact ExecSem.sameEnd_sound h hc

theorem SimDownCheck.ends_sound [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimDownCheck impl.St spec.St Ev (End E F)}
    (h : c.impl.Sound impl) {fuel : Nat} {s1 : impl.St} {s2 s2' : spec.St} {es : List Ev}
    {k : End E F} (he : c.spec.ends fuel s2 = some (some (es, k, s2')))
    (hc : c.ends fuel s2 s1 = some true) :
    ∃ s1', impl.EndsWith s1 es k s1' ∧ c.relCall k s2' s1' = true := by
  unfold SimDownCheck.ends at hc
  split at hc
  · cases hc
  · simp only [he] at hc
    exact ExecSem.sameEnd_sound h hc

end Sound

structure ExecCrashModel (St Disk Rec Ev : Type) where
  crash : St → Option Disk
  recoverStart : Disk → Option Rec
  recoverStep : Rec → Option (List Ev × Rec) := fun _ => none
  recoverCrash : Rec → Option Disk
  recoverDone : Rec → Option (List Ev × St)

def ExecCrashModel.atomic {St Disk Ev : Type} (crash : St → Option Disk)
    (recover : Disk → Option (List Ev × St)) : ExecCrashModel St Disk Disk Ev where
  crash := crash
  recoverStart := some
  recoverCrash := some
  recoverDone := recover

structure CrashSimCheck (I S Di Ds Ri Rs Ev : Type) where
  impl : ExecCrashModel I Di Ri Ev
  spec : ExecCrashModel S Ds Rs Ev
  rel : I → S → Bool
  relDisk : Di → Ds → Bool
  relRec : Ri → Rs → Bool
  measure : Ri → Nat := fun _ => 0

namespace CrashSimCheck

variable {Di Ds Ri Rs : Type}

def crash (c : CrashSimCheck I S Di Ds Ri Rs Ev) (s1 : I) (s2 : S) : Option Bool :=
  if !c.rel s1 s2 then none else
    match c.impl.crash s1 with
    | none => none
    | some d1 =>
      match c.spec.crash s2 with
      | none => some false
      | some d2 => some (c.relDisk d1 d2)

def run (c : CrashSimCheck I S Di Ds Ri Rs Ev) :
    Nat → List Nat → (Di × Ds) ⊕ (Ri × Rs) → Option Bool
  | 0, _, _ => none
  | fuel + 1, crashes, .inl (d1, d2) =>
    match c.impl.recoverStart d1 with
    | none => none
    | some r1 =>
      match c.spec.recoverStart d2 with
      | none => some false
      | some r2 => if c.relRec r1 r2 then c.run fuel crashes (.inr (r1, r2)) else some false
  | fuel + 1, 0 :: crashes, .inr (r1, r2) =>
    match c.impl.recoverCrash r1 with
    | none => none
    | some d1 =>
      match c.spec.recoverCrash r2 with
      | none => some false
      | some d2 => if c.relDisk d1 d2 then c.run fuel crashes (.inl (d1, d2)) else some false
  | fuel + 1, crashes, .inr (r1, r2) =>
    match c.impl.recoverDone r1 with
    | some (es, s1) =>
      match c.spec.recoverDone r2 with
      | none => some false
      | some (es2, s2) => some (es == es2 && c.rel s1 s2)
    | none =>
      match c.impl.recoverStep r1 with
      | none => none
      | some (es, r1') =>
        let rest := crashes.modifyHead (· - 1)
        if es.isEmpty && c.measure r1' < c.measure r1 && c.relRec r1' r2 then
          c.run fuel rest (.inr (r1', r2))
        else
          match c.spec.recoverStep r2 with
          | none => some false
          | some (es2, r2') =>
            if es == es2 && c.relRec r1' r2' then c.run fuel rest (.inr (r1', r2')) else some false

def recover (c : CrashSimCheck I S Di Ds Ri Rs Ev) (fuel : Nat) (crashes : List Nat)
    (d1 : Di) (d2 : Ds) : Option Bool :=
  if !c.relDisk d1 d2 then none else c.run fuel crashes (.inl (d1, d2))

end CrashSimCheck

def NotFalsified (r : Option Bool) : Prop := r ≠ some false

instance (r : Option Bool) : Decidable (NotFalsified r) :=
  inferInstanceAs (Decidable (r ≠ some false))

class Witnessed {P : Sort _} (p : P) where
  property : Property
  values : property.Input → List String

instance (r : Option Bool) : Witnessed (NotFalsified r) := ⟨.constant r, fun _ => []⟩

instance (priority := low) (p : Prop) [Decidable p] : Witnessed p :=
  ⟨.constant (some (decide p)), fun _ => []⟩

instance (pre post : Prop) [Decidable pre] [h : Witnessed post] : Witnessed (pre → post) :=
  if pre then ⟨h.property, h.values⟩ else ⟨.constant none, fun _ => []⟩

instance {α : Type} [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Prop)
    [h : ∀ x, Witnessed (p x)] : Witnessed (∀ x, p x) where
  property := Property.quantify fun x => (h x).property
  values s := reprStr s.x :: (h s.x).values s.inner

def Witnessed.report {P : Sort _} (p : P) [h : Witnessed p] (tests : Nat) : Lean.Syntax :=
  let atoms := match h.property.search { tests } with
    | .passed n => ["passed", toString n]
    | .gaveUp n => ["gaveUp", toString n]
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
  | ["passed", _] => pure ()
  | ["gaveUp", n] =>
    throwError "kayo_plausible gave up: no trial passed and {n} trials were discarded"
  | "falsified" :: trial :: steps :: values =>
    throwError "kayo_plausible falsified the goal on trial {trial} after {steps} shrinks\
      {← explain target values}"
  | other => throwError "kayo_plausible read an unknown report {other}"

end KayoPlausible.Tactic

namespace KayoPlausible.TacticTest

def countdown (skip : Nat) : ExecSem Nat Nat Bool where
  step n := if n = 0 then none else some ([n], if n = skip then n - 2 else n - 1)
  term n := if n = 0 then some ([], true, 0) else none

def up (skip : Nat) : SimUpCheck Nat Nat Nat Bool :=
  { impl := countdown skip, spec := countdown 0, rel := (· == ·) }

def down (skip : Nat) : SimDownCheck Nat Nat Nat Bool :=
  { impl := countdown skip, spec := countdown 0, rel := (· == ·) }

def replay (clearLog : Bool) :
    CrashSimCheck Nat Nat (Nat × Nat) Nat ((Nat × Nat) × Bool) Nat Nat where
  impl := {
    crash := fun s => some (s, 0)
    recoverStart := fun d => some (d, false)
    recoverStep := fun r =>
      if r.2 then none else some ([], ((r.1.1 + r.1.2, if clearLog then 0 else r.1.2), true))
    recoverCrash := fun r => some r.1
    recoverDone := fun r => if r.2 then some ([1], r.1.1) else none }
  spec := .atomic some fun d => some ([1], d)
  rel := (· == ·)
  relDisk := fun d1 d2 => d1.1 + d1.2 == d2
  relRec := fun r1 r2 => (if r1.2 then r1.1.1 else r1.1.1 + r1.1.2) == r2
  measure := fun r => if r.2 then 0 else 1

local elab "#within_ms " limit:num " in " cmd:command : command => do
  let start ← IO.monoMsNow
  Command.elabCommand cmd
  let elapsed := (← IO.monoMsNow) - start
  if elapsed > limit.getNat then throwError "took {elapsed} ms, limit {limit.getNat} ms"

set_option Elab.async false

/--
error: kayo_plausible falsified the goal on trial 6 after 0 shrinks
  s := 3
false instance:
  NotFalsified ((up 3).step 8 3 3)
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((up 3).step 8 s s) := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 6 after 0 shrinks
  s := 3
false instance:
  NotFalsified ((down 3).ends 200 3 3)
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((down 3).ends 200 s s) := by
  kayo_plausible

/-- error: kayo_plausible gave up: no trial passed and 1000 trials were discarded -/
#guard_msgs in
example : ∀ s : Nat, NotFalsified ((down 0).ends 0 s s) := by
  kayo_plausible

/-- error: kayo_plausible gave up: no trial passed and 0 trials were discarded -/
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
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((up 0).step 8 s s) := by
  kayo_plausible
  intro s
  cases s <;> simp [NotFalsified, SimUpCheck.step, up, countdown, ExecSem.plus, List.isPrefixOf?]

#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, s < 4 → NotFalsified ((down 0).ends 200 s s) := by
  kayo_plausible
  decide

/--
error: kayo_plausible falsified the goal on trial 2 after 1 shrinks
  d := (0, 1)
  crashes := [1]
false instance:
  NotFalsified ((replay false).recover 16 [1] (0, 1) ((0, 1).fst + (0, 1).snd))
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay false).recover 16 crashes d (d.1 + d.2)) := by
  kayo_plausible

#guard_msgs in
#within_ms 1000 in
example : ∀ k : Nat, k < 4 → NotFalsified ((replay true).recover 16 [k, k] (2, 3) 5) := by
  kayo_plausible
  decide

#guard_msgs in
example : ∀ x y : Nat, x + y = y + x := by
  kayo_plausible 500
  omega

end KayoPlausible.TacticTest

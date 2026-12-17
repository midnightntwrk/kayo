import KoreLean.Proofs.Generated.TokenModel

/-! A sufficient P3 test for static systems with hookless domains.
    The choice made to construct one model is local to the proof.
    In particular it is never passed to the operational matcher. -/

namespace KoreLean.TokenModel

open Builtin

def noSortHooks (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs = none)
    | .symbol d => !World.freeDecl d
    | _ => true

variable {sig : Signature} {V : Sentence → Prop} {x : Request}
  {ps : Registry.Table} {answer : Bool}

theorem noSortHooks_sound (pr : sig.Presents V) (ok : noSortHooks sig = true) :
    NoWorldHooks sig := by
  refine ⟨⟨fun n d found => ?_⟩, fun _ mem => Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp ok _ mem)⟩
  exact of_decide_eq_true (List.all_eq_true.mp ok _ ((pr.text _).mpr ((pr.sort n d).mp found).1))

/-- The free term algebra contains elements outside the constructor
    images. If coverage is required this particular test abstains. -/
def supports (ps : Registry.Table) (x : Request) : Bool :=
  let ctor := Registry.completion ps x.readings Point.constructorMeaning.key
  decide (noSortHooks x.signature = true ∧ unopposed x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧ P1.refusal x = none ∧
    (SingletonModel.noConstructors x.signature = true ∨
     (ctor ≠ "constructors-for-sort" ∧ ctor ≠ "constructors-unless-equated")))

theorem supported (ok : supports ps x = true) :
    P1.Answerable x ∧ unopposed x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧ NoWorldHooks x.signature ∧
    Free x.signature (Registry.completion ps x.readings) := by
  unfold supports at ok
  obtain ⟨hooks, clear, static, pass, enough⟩ := of_decide_eq_true ok
  have valid := (P1.refusal_none x).mp pass
  refine ⟨valid, clear, static, noSortHooks_sound (valid.1.requestPresents x) hooks, ?_⟩
  rintro f ⟨d, decl, marked⟩
  rcases enough with absent | free
  · have off := List.all_eq_true.mp absent d decl.1
    simp [marked] at off
  · exact free

theorem p3_iff (priority : Choice → Formula → Option Nat) (ok : supports ps x = true) :
    Registry.satisfiable ps x.readings = true ↔
      P3 (Backend.runtime.registryStandard ps priority) x := by
  constructor
  · intro sat
    obtain ⟨valid, clear, static, hooks, free⟩ := supported ok
    obtain ⟨ext, allow⟩ := Registry.completion_correct sat
    exact Frame.hasModel (realizes priority valid.1 clear static hooks free ext allow (fresh_ok _))
  · rintro ⟨_, c, _, assign, lawful⟩
    exact Registry.satisfiable_iff.mpr ⟨c, assign, lawful.readings⟩

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports ps x then some (Registry.satisfiable ps x.readings) else none

theorem model?_sound (priority : Choice → Formula → Option Nat)
    (observed : model? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (Backend.runtime.registryStandard ps priority) x) := by
  unfold model? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    exact ⟨(supported ok).1, p3_iff priority ok⟩
  next => contradiction

end KoreLean.TokenModel

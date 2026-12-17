import KoreLean.Proofs.Mixed.Runtime
import KoreLean.Proofs.Integer

namespace KoreLean.MixedModel

variable {sig : Signature} {c : Choice} {R : Steps} {ps : Registry.Table}
  {x : Request} {answer : Bool}

def base (other : Other) (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std,sig,c,algebra other sig (fun _ _ _ => False),fun _ => 50⟩

theorem textModel (a : Declarations sig) (other : Other)
    (priority : Choice → Formula → Option Nat) (unresolved : Formula → Nat)
    (steps : ∀ s x y, R s x y → carrier sig s x ∧ carrier sig s y)
    (holds : ∀ f ∈ sig.axioms, asserted f = true → CellErratum.kept sig f = true →
      EquationOrder.Holds sig c (EquationOrder.rank (priority c) unresolved c)
        (algebra other sig R) f) :
    ModelsText (Backend.runtime.registryStandard ps priority) sig c unresolved
      (algebra other sig R) where
  sorted := sorted steps
  attributes := attributes a c
  sentences := holds
  aliases := fun d l r mem => False.elim (a.noAlias d l r mem)
  injections := a.injections _
  units := a.units
  builtin := runtime a
  extra := True.intro

/-- Handwritten arithmetic on unmarked heads is permitted. To use
    this model for a theory with assertions, prove each retained
    formula on the actual completed transition structure. -/
theorem realizesWith (valid : P1.Answerable x) (a : Declarations x.signature) (other : Other)
    (priority : Choice → Formula → Option Nat)
    (static : GeneratedModel.staticRules x.signature = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c)
    (holds : ∀ f ∈ x.signature.axioms, asserted f = true → CellErratum.kept x.signature f = true →
      EquationOrder.Holds x.signature c (EquationOrder.rank (priority c) (fun _ => 50) c)
        (algebra other x.signature
          (base other (Backend.runtime.registryStandard ps priority) x.signature c).Transition) f) :
    let std := Backend.runtime.registryStandard ps priority
    (base other std x.signature c).maximal.Realizes std x := by
  let w := base other (Backend.runtime.registryStandard ps priority) x.signature c
  have rules := (GeneratedModel.static_iff (w := w)).mp static
  have empty : w.M.Sorted w.sig :=
    sorted (other := other) (sig := x.signature) (R := fun _ _ _ => False)
      (fun _ _ _ impossible => False.elim impossible)
  have steps := Frame.transition_sorted_of_source (w := w) (root := x.root) empty valid.1 (valid.1.requestPresents x)
  exact ⟨rfl,rfl,assign,Frame.maximal_lawful rules allow
    (textModel (ps := ps) (c := c) (R := w.Transition) a other priority w.unstated steps holds)⟩

def active (sig : Signature) : Bool :=
  IntegerModel.active sig && (IntegerModel.presentedSorts sig).any fun s =>
    Builtin.domainName? sig s == some Builtin.booleans.hook

def supports (x : Request) : Bool :=
  decide (active x.signature = true ∧ P1.refusal x = none ∧ declarationShape x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧
    (x.signature.axioms.all fun f => !asserted f) = true)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

theorem supported (ok : supports x = true) :
    P1.Answerable x ∧ Declarations x.signature ∧ GeneratedModel.staticRules x.signature = true ∧
      ∀ f ∈ x.signature.axioms, asserted f = false := by
  unfold supports at ok
  obtain ⟨_,pass,shape,static,clear⟩ := of_decide_eq_true ok
  have valid := (P1.refusal_none x).mp pass
  refine ⟨valid,⟨shape,_,valid.1.requestPresents x⟩,static,?_⟩
  intro f mem
  have absent := List.all_eq_true.mp clear f mem
  change (!asserted f) = true at absent
  rwa [Bool.not_eq_true'] at absent

theorem activeSorts (ok : supports x = true) :
    (∃ s, Builtin.domainName? x.signature s = some Builtin.integers.hook) ∧
    (∃ s, Builtin.domainName? x.signature s = some Builtin.booleans.hook) := by
  unfold supports at ok
  have found := (of_decide_eq_true ok).1
  unfold active IntegerModel.active at found
  obtain ⟨intMark,boolMark⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨s,_,intOK⟩ := List.any_eq_true.mp intMark
  obtain ⟨t,_,boolOK⟩ := List.any_eq_true.mp boolMark
  exact ⟨⟨s,eq_of_beq intOK⟩,⟨t,eq_of_beq boolOK⟩⟩

theorem disjoint (ok : supports x = true) :
    (¬ Primitive.Declarations .boolean x.signature) ∧
    (¬ Primitive.Declarations .integer x.signature) := by
  obtain ⟨⟨_,intOK⟩,⟨_,boolOK⟩⟩ := activeSorts ok
  exact ⟨fun bool => bool.absent intOK (by decide),fun int => int.absent boolOK (by decide)⟩

theorem realizes (priority : Choice → Formula → Option Nat) (ok : supports x = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c) :
    let std := Backend.runtime.registryStandard ps priority
    (base (fun _ _ => 0) std x.signature c).maximal.Realizes std x := by
  obtain ⟨valid,a,static,clear⟩ := supported ok
  refine realizesWith (x := x) valid a (fun _ _ => 0) priority static assign allow ?_
  intro f mem mark
  rw [clear f mem] at mark
  contradiction

theorem p3_iff (priority : Choice → Formula → Option Nat) (ok : supports x = true) :
    Registry.satisfiable ps x.readings = true ↔
      P3 (Backend.runtime.registryStandard ps priority) x := by
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c,assign,allow⟩
    exact Frame.hasModel (realizes priority ok assign allow)
  · rintro ⟨_,c,_,assign,lawful⟩
    exact ⟨c,assign,lawful.readings⟩

theorem model?_sound (priority : Choice → Formula → Option Nat)
    (observed : model? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (Backend.runtime.registryStandard ps priority) x) := by
  unfold model? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    exact ⟨(supported ok).1,p3_iff priority ok⟩
  next => contradiction

end KoreLean.MixedModel

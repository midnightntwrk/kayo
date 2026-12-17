import KoreLean.Proofs.Packet.Runtime
import KoreLean.Proofs.Independence

/-! Model existence for monomorphic constructor signatures over INT, BOOL
    and STRING. Static rewrite patterns allow arbitrary priority policies
    and cyclic graphs. The construction never needs a pool of states. -/
namespace KoreLean.PacketModel

variable {sig : Signature} {c : Choice} {R : Steps} {ps : Registry.Table}
  {x : Request} {answer : Bool}

def base (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std, sig, c, algebra sig (fun _ _ _ => False), fun _ => 50⟩

theorem textModel (a : Profile sig) (priority : Choice → Formula → Option Nat)
    (well : (algebra sig R).Sorted sig) :
    ModelsText (Backend.runtime.registryStandard ps priority) sig c (fun _ => 50)
      (algebra sig R) where
  sorted := well
  attributes := attributes (R := R) a c
  sentences := by
    intro f hf mark
    rw [unopposed_no_assertion a.clear hf] at mark
    contradiction
  aliases := fun d l r mem => False.elim (unopposed_no_alias a.clear d l r mem)
  injections := Builtin.injections_of_clear a.clear _
  units := Units.of_clear a.clear
  builtin := (scalars (R := R) a).runtime
  extra := True.intro

def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    shape x.signature = true ∧ seeds x.signature = true ∧
    GeneratedModel.staticRules x.signature = true)

/-- A failed profile or seed check makes no claim about model existence. -/
def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

theorem supported (ok : supports x = true) :
    P1.Answerable x ∧ Profile x.signature ∧ Seeded x.signature ∧
      GeneratedModel.staticRules x.signature = true := by
  unfold supports at ok
  obtain ⟨pass, clear, checked, seed, static⟩ := of_decide_eq_true ok
  have valid := (P1.refusal_none x).mp pass
  have pr := valid.1.requestPresents x
  exact ⟨valid, ⟨⟨_, pr⟩, clear, checked⟩, seeds_sound pr seed, static⟩

/-- The transition relation is computed semantically in the empty-step
    frame. Static rules and source typing justify maximal completion. -/
theorem realizes (priority : Choice → Formula → Option Nat) (ok : supports x = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c) :
    let std := Backend.runtime.registryStandard ps priority
    (base std x.signature c).maximal.Realizes std x := by
  obtain ⟨valid, a, seed, static⟩ := supported ok
  let w := base (Backend.runtime.registryStandard ps priority) x.signature c
  have empty : w.M.Sorted w.sig := sorted (R := fun _ _ _ => False) a seed
    (fun _ _ _ h => False.elim h)
  have steps := Frame.transition_sorted_of_source (w := w) (root := x.root) empty valid.1 (valid.1.requestPresents x)
  have doneSorted := sorted (R := w.Transition) a seed steps
  have rules := (GeneratedModel.static_iff (w := w)).mp static
  exact ⟨rfl, rfl, assign, Frame.maximal_lawful rules allow
    (textModel (ps := ps) (c := c) (R := w.Transition) a priority doneSorted)⟩

theorem p3_iff (priority : Choice → Formula → Option Nat) (ok : supports x = true) :
    Registry.satisfiable ps x.readings = true ↔
      P3 (Backend.runtime.registryStandard ps priority) x := by
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c, assign, allow⟩
    exact Frame.hasModel (realizes priority ok assign allow)
  · rintro ⟨_, c, _, assign, lawful⟩
    exact ⟨c, assign, lawful.readings⟩

theorem model?_sound (priority : Choice → Formula → Option Nat)
    (observed : model? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (Backend.runtime.registryStandard ps priority) x) := by
  unfold model? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    exact ⟨(supported ok).1, p3_iff priority ok⟩
  next => contradiction

theorem compiled (priority : Choice → Formula → Option Nat)
    (observed : model? ps x = some true) :
    ∃ w : Frame, w.Realizes (Backend.runtime.registryStandard ps priority) x ∧
      (Backend.runtime.compile x).spec x.signature w.choice w.M := by
  obtain ⟨valid, yes⟩ := model?_sound priority observed
  exact Backend.runtime_sound.compiled_model
    (Backend.supports_standard Backend.runtime (Registry.Admissible ps) (fun _ _ _ => True) priority)
    valid (yes.mp rfl)

end KoreLean.PacketModel

import KoreLean.Proofs.Generated.Seeds
import KoreLean.Proofs.Ground
import KoreLean.Proofs.Source
import KoreLean.Proofs.Generated.Readings

namespace KoreLean.Exec.Ground

open GeneratedModel

variable {x : Request} {s : KSort} {std : Standard} {c : Choice} {rows : Certificate}

/-- A client with custom hook graphs can check the actual generated
    candidate. There is no restriction on its constructor reading. -/
theorem Ready.has_generated_model (h : Ready x s) (valid : P1.Valid x.definition)
    (ctors : constructors x.signature = true) (seed : Seeded x.signature)
    (assign : ExtendsReadings c x.readings) (allowed : std.admissible c)
    (hooks : std.hooks x.signature c (base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (base std x.signature c).maximal.M) :
    P3 std x :=
  GeneratedModel.model valid h.clear ctors seed assign allowed
    (h.static (base std x.signature c) rfl) hooks extra

/-- With no extra axioms, the only remaining obstruction to P3 in this
    fragment is the compatibility of the readings. -/
theorem Ready.generated_iff (h : Ready x s) (valid : P1.Valid x.definition)
    (ctors : constructors x.signature = true) (seed : Seeded x.signature)
    (admitChoice : Choice → Prop) (priority : Choice → Formula → Nat) :
    P3 (Standard.withoutExtras admitChoice priority) x ↔
      ∃ choice, ExtendsReadings choice x.readings ∧ admitChoice choice := by
  constructor
  · rintro ⟨_, choice, _, assign, lawful⟩
    exact ⟨choice, assign, lawful.readings⟩
  · rintro ⟨choice, assign, allowed⟩
    exact h.has_generated_model (std := Standard.withoutExtras admitChoice priority)
      valid ctors seed assign allowed trivial trivial

/-- A successful graph with a model decides P4 for every checked target,
    including targets outside the graph. -/
structure DecidesReach (std : Standard) (x : Request) (s : KSort) (rows : Certificate) : Prop where
  model : P3 std x
  reach : ∀ q, tree x.signature s q = true → (records rows q = true ↔ P4 std x q)
  diamond : ∀ q, tree x.signature s q = true →
    ∀ v : Var, v.isSet = true → v.ty = s →
      (records rows q = true ↔
        ∀ w : Frame, w.Realizes std x → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
          Included (w.M.denotes η x.start) (w.M.denotes η (Pat.diamond v q)))

theorem Ready.decidesReach (h : Ready x s) (ok : check (step x) x.start rows = true)
    (witness : P3 std x) : DecidesReach std x s rows :=
  ⟨witness, fun _ target => h.records_iff_p4 ok witness target,
    fun _ target => h.records_iff_diamond ok witness target⟩

/-- The same surface-checked graph proves the finals and decides
    reachability. Neither a semantic step theorem nor a model certificate
    is required as input when these declaration checks succeed. -/
theorem generated_text {text root initial : String} {rs : Readings}
    (host : HostCompiler) (parsed : Parser.surfaceRequest text root initial rs = .ok (.accepted x))
    (ok : supports x s = true)
    (ctors : constructors x.signature = true) (seed : seeds x.signature = true)
    (admitChoice : Choice → Prop) (priority : Choice → Formula → Nat)
    (assign : ExtendsReadings c x.readings) (allowed : admitChoice c) :
    let theory := Standard.withoutExtras admitChoice priority
    budget? x = some (budget x) ∧ ∃ rows,
      runSourceWith host text root initial rs (budget x) = .ok (some (report rows)) ∧
      Certified theory host x rows ∧ DecidesReach theory x s rows := by
  let theory := Standard.withoutExtras admitChoice priority
  have valid := (Parser.surfaceRequest_accepted parsed).2.1
  have h := ready ok
  have witness : P3 theory x :=
    (h.generated_iff valid.1 ctors (seeds_sound (valid.1.requestPresents x) seed)
      admitChoice priority).mpr ⟨c, assign, allowed⟩
  obtain ⟨_, _, bound, rows, ran, _, cert⟩ := source_complete (host := host) theory parsed ok
  exact ⟨bound, rows, ran, cert, h.decidesReach cert.checked witness⟩

end KoreLean.Exec.Ground

namespace KoreLean.GeneratedModel

/-- This standard imposes exactly the registry alternatives on choices.
    No additional constraints on models, including any hook semantics. -/
def standard (ps : Registry.Table) (priority : Choice → Formula → Nat) : Standard :=
  Standard.withoutExtras (Registry.Admissible ps) priority

def staticRules (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.finalForm && (r.rhs.finalForm && (beforeEnsures r.post r.rhs).finalForm)

/-- These checks suffice even for nonground rules with static patterns. -/
def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    constructors x.signature = true ∧ seeds x.signature = true ∧ staticRules x.signature = true)

/-- A failed recognition gives no verdict. A negative verdict denotes
    failure of P3 itself and carries no claim about catalogue citations. -/
def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

variable {x : Request} {ps : Registry.Table} {w : Frame} {answer : Bool}

theorem static_iff : staticRules w.sig = true ↔ w.StaticRules := by
  simp only [staticRules, List.all_eq_true, Bool.and_eq_true, Frame.StaticRules]

theorem satisfiable_iff_p3 (priority : Choice → Formula → Nat)
    (ok : supports x = true) :
    Registry.satisfiable ps x.readings = true ↔ P3 (standard ps priority) x := by
  unfold supports at ok
  obtain ⟨pass, clear, ctors, seed, static⟩ := of_decide_eq_true ok
  have valid := ((P1.refusal_none x).mp pass).1
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c, assign, allow⟩
    exact model (x := x) (std := standard ps priority) valid clear ctors
      (seeds_sound (valid.requestPresents x) seed) assign allow
      ((static_iff (w := base (standard ps priority) x.signature c)).mp static)
      trivial trivial
  · rintro ⟨_, c, _, assign, lawful⟩
    exact ⟨c, assign, lawful.readings⟩

theorem model?_sound (priority : Choice → Formula → Nat) (observed : model? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (standard ps priority) x) := by
  unfold model? at observed
  split at observed
  next ok =>
    have eq := Option.some.inj observed
    rw [← eq]
    refine ⟨?_, satisfiable_iff_p3 priority ok⟩
    unfold supports at ok
    exact (P1.refusal_none x).mp (of_decide_eq_true ok).1
  next => contradiction

theorem model?_negative (priority : Choice → Formula → Nat) (observed : model? ps x = some false) :
    ¬ P3 (standard ps priority) x :=
  fun h => Bool.false_ne_true ((model?_sound priority observed).2.mpr h)

end KoreLean.GeneratedModel

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {ps : Registry.Table}

theorem Ready.supports_generated (h : Ready x s) (valid : P1.Answerable x)
    (ctors : GeneratedModel.constructors x.signature = true)
    (seed : GeneratedModel.seeds x.signature = true) : GeneratedModel.supports x = true := by
  -- StaticRules depends solely on the signature. The other frame fields are unused.
  let w := GeneratedModel.base (GeneratedModel.standard [] (fun _ _ => 50))
    x.signature (fun _ => "")
  have static : GeneratedModel.staticRules x.signature = true :=
    (GeneratedModel.static_iff (w := w)).mpr (h.static w rfl)
  unfold GeneratedModel.supports
  exact decide_eq_true_iff.mpr ⟨(P1.refusal_none x).mpr valid, h.clear, ctors, seed, static⟩

theorem Ready.model?_complete (h : Ready x s) (valid : P1.Answerable x)
    (ctors : GeneratedModel.constructors x.signature = true)
    (seed : GeneratedModel.seeds x.signature = true) (priority : Choice → Formula → Nat) :
    ∃ answer, GeneratedModel.model? ps x = some answer ∧
      (answer = true ↔ P3 (GeneratedModel.standard ps priority) x) := by
  have ok := h.supports_generated valid ctors seed
  exact ⟨Registry.satisfiable ps x.readings, by simp only [GeneratedModel.model?, ok, ite_true],
    GeneratedModel.satisfiable_iff_p3 priority ok⟩

theorem registry_text {text root initial : String} {rs : Readings}
    (host : HostCompiler) (parsed : Parser.surfaceRequest text root initial rs = .ok (.accepted x))
    (ok : supports x s = true)
    (ctors : GeneratedModel.constructors x.signature = true)
    (seed : GeneratedModel.seeds x.signature = true)
    (sat : Registry.satisfiable ps x.readings = true) (priority : Choice → Formula → Nat) :
    let theory := GeneratedModel.standard ps priority
    budget? x = some (budget x) ∧ ∃ rows,
      runSourceWith host text root initial rs (budget x) = .ok (some (report rows)) ∧
      Certified theory host x rows ∧ DecidesReach theory x s rows := by
  obtain ⟨assign, allowed⟩ := Registry.completion_correct sat
  exact generated_text host parsed ok ctors seed (Registry.Admissible ps) priority assign allowed

end KoreLean.Exec.Ground

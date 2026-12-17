import KoreLean.Proofs.Independence

/-! Construct a transition system over fixed carriers, operations and tokens.
    This witnesses existence only when the remaining sentences and standard
    also hold. They can themselves refer to the transition relation. -/

namespace KoreLean.Frame

def StaticRules (w : Frame) : Prop :=
  ∀ r ∈ w.sig.rules, r.lhs.finalForm = true ∧ r.rhs.finalForm = true ∧
    (beforeEnsures r.post r.rhs).finalForm = true

variable {w : Frame} {s : KSort} {r : Rule} {σ : SortEnv} {x y : w.M.Val}

namespace StaticRules

theorem match_iff (static : w.StaticRules) (R : Edges w.M) (ρ : Valuation w.M) :
    (w.withSteps R).MatchAt s r σ (ρ.rebase R) x ↔ w.MatchAt s r σ ρ x := by
  constructor
  · rintro ⟨hr, ground, ty, sorted, lhs⟩
    change (w.M.withSteps R).denote σ (ρ.rebase R) r.lhs x at lhs
    rw [Model.final_independent R σ ρ r.lhs (static r hr).1] at lhs
    exact ⟨hr, ground, ty, sorted, lhs⟩
  · rintro ⟨hr, ground, ty, sorted, lhs⟩
    refine ⟨hr, ground, ty, sorted, ?_⟩
    change (w.M.withSteps R).denote σ (ρ.rebase R) r.lhs x
    rw [Model.final_independent R σ ρ r.lhs (static r hr).1]
    exact lhs

theorem applies_iff (static : w.StaticRules) (R : Edges w.M) :
    (w.withSteps R).Applies s r x ↔ w.Applies s r x := by
  constructor
  · rintro ⟨θ, η, hm, guard⟩
    let ρ : Valuation w.M := ⟨η.elem, η.sets⟩
    have same := Model.final_independent R θ ρ (beforeEnsures r.post r.rhs) (static r hm.1).2.2
    refine ⟨θ, ρ, (static.match_iff R ρ).mp hm, ?_⟩
    cases guard with
    | inl h => exact .inl h
    | inr h =>
      right
      rw [← same]
      exact h
  · rintro ⟨θ, ρ, hm, guard⟩
    refine ⟨θ, ρ.rebase R, (static.match_iff R ρ).mpr hm, ?_⟩
    cases guard with
    | inl h => exact .inl h
    | inr h =>
      right
      change Inhabits ((w.M.withSteps R).denote θ (ρ.rebase R) (beforeEnsures r.post r.rhs))
      rw [Model.final_independent R θ ρ _ (static r hm.1).2.2]
      exact h

theorem enabled_iff (static : w.StaticRules) (R : Edges w.M) :
    (w.withSteps R).Enabled s r x ↔ w.Enabled s r x := by
  constructor
  · rintro ⟨applyRule, earlier⟩
    exact ⟨(static.applies_iff R).mp applyRule,
      fun t lt ht => earlier t lt ((static.applies_iff R).mpr ht)⟩
  · rintro ⟨applyRule, earlier⟩
    exact ⟨(static.applies_iff R).mpr applyRule,
      fun t lt ht => earlier t lt ((static.applies_iff R).mp ht)⟩

theorem transition_iff (static : w.StaticRules) (R : Edges w.M) :
    (w.withSteps R).Transition s x y ↔ w.Transition s x y := by
  constructor
  · rintro ⟨a, θ, η, he, hm, result⟩
    let ρ : Valuation w.M := ⟨η.elem, η.sets⟩
    refine ⟨a, θ, ρ, (static.enabled_iff R).mp he, (static.match_iff R ρ).mp hm, ?_⟩
    rw [← Model.final_independent R θ ρ _ (static a hm.1).2.1]
    exact result
  · rintro ⟨a, θ, ρ, he, hm, result⟩
    refine ⟨a, θ, ρ.rebase R, (static.enabled_iff R).mpr he, (static.match_iff R ρ).mpr hm, ?_⟩
    change (w.M.withSteps R).denote θ (ρ.rebase R) a.rhs y
    rw [Model.final_independent R θ ρ _ (static a hm.1).2.1]
    exact result

end StaticRules

/-- Take all permitted edges. This is one candidate model, even when
    other models may omit some of these edges. -/
def maximal (w : Frame) : Frame := w.withSteps w.Transition

theorem maximal_lawful (static : w.StaticRules) (choice : w.std.admissible w.choice)
    (text : ModelsText w.std w.sig w.choice w.unstated w.maximal.M) : w.maximal.Lawful := by
  refine ⟨choice, text, ?_, ?_⟩
  · rintro t a z θ η he hm ⟨u, hu⟩
    refine ⟨u, ?_, hu⟩
    exact (StaticRules.transition_iff (w := w) static (s := t) (x := z) (y := u) w.Transition).mp ⟨a, θ, η, he, hm, hu⟩
  · intro t z u step
    exact (StaticRules.transition_iff (w := w) static (s := t) (x := z) (y := u) w.Transition).mpr step

theorem maximal_model {std : Standard} {req : Request} (static : w.StaticRules)
    (standard : w.std = std) (signature : w.sig = req.signature)
    (extendsChoice : ExtendsReadings w.choice req.readings)
    (choice : w.std.admissible w.choice)
    (text : ModelsText w.std w.sig w.choice w.unstated w.maximal.M) : P3 std req :=
  hasModel (w := w.maximal) (std := std) (x := req)
    ⟨standard, signature, extendsChoice, maximal_lawful static choice text⟩

theorem subset_maximal (static : w.StaticRules) {R : Edges w.M}
    (h : (w.withSteps R).Lawful) (edge : R s x y) : w.maximal.M.step s x y :=
  (static.transition_iff R).mp (h.closure s x y edge)

/-- With unique results there is no freedom left in the step component
    at this sort, once the non-transition data and readings are fixed. -/
theorem eq_maximal (static : w.StaticRules) {R : Edges w.M}
    (h : (w.withSteps R).Lawful) (one : (w.withSteps R).UniqueResults s) :
    R s x y ↔ w.maximal.M.step s x y :=
  (step_iff h one x y).trans (static.transition_iff R)

end KoreLean.Frame

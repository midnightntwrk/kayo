import KoreLean.Obligations

/-! A certificate of non-definability can consist of two realizing frames
    which differ only in transitions. No enumeration of candidate lists
    or restriction on the size of the carriers is needed. -/

namespace KoreLean

abbrev Edges (M : Model) := KSort → M.Val → M.Val → Prop

def Model.withSteps (M : Model) (R : Edges M) : Model := { M with step := R }

def Valuation.rebase {M : Model} (ρ : Valuation M) (R : Edges M) :
    Valuation (M.withSteps R) := ⟨ρ.elem, ρ.sets⟩

namespace Model

variable {M : Model}

mutual
  theorem final_independent (R : Edges M) (σ : SortEnv) (ρ : Valuation M)
      (p : Pat) (hp : p.finalForm = true) :
      (M.withSteps R).denote σ (ρ.rebase R) p = M.denote σ ρ p := by
    cases p with
    | app h ps =>
      rw [Pat.finalForm] at hp
      simp only [denote, final_args_independent R σ ρ ps hp]
      <;> rfl
    | un op s p =>
      cases op with
      | next => simp [Pat.finalForm] at hp
      | neg =>
        rw [Pat.finalForm] at hp
        simp only [denote, final_independent R σ ρ p hp, unary]
        <;> rfl
    | bin op s p q =>
      cases op with
      | rewrites => simp [Pat.finalForm] at hp
      | conj | disj | imp | iff =>
        change (p.finalForm && q.finalForm) = true at hp
        rw [Bool.and_eq_true] at hp
        simp only [denote, final_independent R σ ρ p hp.1, final_independent R σ ρ q hp.2, binary]
        <;> rfl
    | bind op s x p =>
      rw [Pat.finalForm, Bool.and_eq_true] at hp
      have same : (fun v => (M.withSteps R).denote σ ((ρ.rebase R).put x v) p) =
          (fun v => M.denote σ (ρ.put x v) p) :=
        funext fun v => final_independent R σ (ρ.put x v) p hp.2
      cases op with
      | mu | nu => simp [Binder.fixed] at hp
      | ex | all =>
        have point := fun v => congrFun same v
        simp only [denote, quantify, point]
        <;> rfl
    | test op a s p =>
      rw [Pat.finalForm] at hp
      simp only [denote, final_independent R σ ρ p hp]
      <;> rfl
    | cmp op a s p q =>
      rw [Pat.finalForm, Bool.and_eq_true] at hp
      simp only [denote, final_independent R σ ρ p hp.1, final_independent R σ ρ q hp.2]
      <;> rfl
    | var _ | lit _ | top _ | bot _ | dv _ _ => rfl

  theorem final_args_independent (R : Edges M) (σ : SortEnv) (ρ : Valuation M)
      (ps : List Pat) (hp : Pat.finalArgs ps = true) :
      (M.withSteps R).denoteArgs σ (ρ.rebase R) ps = M.denoteArgs σ ρ ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [Pat.finalArgs, Bool.and_eq_true] at hp
      simp only [denoteArgs, final_independent R σ ρ p hp.1, final_args_independent R σ ρ ps hp.2]
      rfl
end

theorem outputs_independent (R : Edges M) (ρ : Valuation M) {x : Request}
    {fs : List Pat} (hw : Writable x fs) :
    SameRegion ((M.withSteps R).unionOf (ρ.rebase R) fs) (M.unionOf ρ fs) := by
  intro z
  constructor
  · rintro ⟨p, hp, hz⟩
    unfold denotes at hz
    rw [final_independent R KSort.var ρ p (hw p hp).1] at hz
    exact ⟨p, hp, hz⟩
  · rintro ⟨p, hp, hz⟩
    refine ⟨p, hp, ?_⟩
    unfold denotes
    rw [final_independent R KSort.var ρ p (hw p hp).1]
    exact hz

end Model

def Frame.withSteps (w : Frame) (R : Edges w.M) : Frame :=
  { w with M := w.M.withSteps R }

theorem Frame.hasModel {w : Frame} {std : Standard} {x : Request}
    (hw : w.Realizes std x) : P3 std x := by
  obtain ⟨rfl, hs, readings, lawful⟩ := hw
  refine ⟨w.M, w.choice, w.unstated, readings, ?_⟩
  rw [← hs]
  exact lawful

/-- The comparison point may be a final in either of the two frames. -/
theorem no_writable_answer {w : Frame} {std : Standard} {x : Request}
    (hw : w.Realizes std x) {R : Edges w.M} (hr : (w.withSteps R).Realizes std x)
    {s : KSort} (hs : x.signature.result? x.start = some s)
    {ρ : Valuation w.M} (hρ : ρ.Sorted w.sig KSort.var)
    (different : ¬ SameRegion (w.Fin s (w.M.denotes ρ x.start))
      ((w.withSteps R).Fin s ((w.M.withSteps R).denotes (ρ.rebase R) x.start))) :
    ¬ ∃ fs, Writable x fs ∧ P2 std x fs := by
  rintro ⟨fs, writable, exactFs⟩
  have a := exactFs w hw s hs ρ hρ
  have b := exactFs (w.withSteps R) hr s hs (ρ.rebase R) hρ
  have same := Model.outputs_independent R ρ writable
  exact different fun y => (a y).symm.trans ((same y).symm.trans (b y))

end KoreLean

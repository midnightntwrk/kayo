import KoreLean.Proofs.Monotone.Polarity

namespace KoreLean

namespace Fix

variable {α : Type} {F G : Region α → Region α}

/-- Pointwise inclusion suffices for comparison of the intersections of
    pre-fixed sets. No unfolding of the inner fixed point is required. -/
theorem least_mono (h : ∀ a, Included (F a) (G a)) :
    Included (least F) (least G) :=
  fun _ hz a closed => hz a (fun y hy => closed y (h a y hy))

theorem greatest_mono (h : ∀ a, Included (F a) (G a)) :
    Included (greatest F) (greatest G) := by
  rintro z ⟨a, post, hz⟩
  exact ⟨a, fun y hy => h a y (post y hy), hz⟩

end Fix

namespace Valuation

/-- Only the set component of x may vary. The order reverses in the
    antecedent of implication, in rewrite sources and under negation. -/
structure Ordered {M : Model} (x : Var) (up : Bool) (ρ η : Valuation M) : Prop where
  elem : ρ.elem = η.elem
  other : ∀ y, y ≠ x → ρ.sets y = η.sets y
  forward : up = true → Included (ρ.sets x) (η.sets x)
  backward : up = false → Included (η.sets x) (ρ.sets x)

namespace Ordered

variable {M : Model} {x : Var} {up : Bool} {ρ η : Valuation M}

theorem swap (h : Ordered x up ρ η) : Ordered x (!up) η ρ := by
  refine ⟨h.elem.symm, fun y ne => (h.other y ne).symm, ?_, ?_⟩
  · intro down
    exact h.backward (by simpa using down)
  · intro pos
    exact h.forward (by simpa using pos)

theorem put (h : Ordered x up ρ η) (y : Var) (v : M.Val) :
    Ordered x up (ρ.put y v) (η.put y v) := by
  refine ⟨?_, h.other, h.forward, h.backward⟩
  simp only [Valuation.put, h.elem]

theorem putSet (h : Ordered x up ρ η) (y : Var) (a : Region M.Val) :
    Ordered x up (ρ.putSet y a) (η.putSet y a) := by
  refine ⟨h.elem, ?_, ?_, ?_⟩
  · intro z ne
    simp only [Valuation.putSet, h.other z ne]
  · intro pos
    by_cases eq : x = y
    · simp [Valuation.putSet, eq, Included]
    · simpa [Valuation.putSet, eq] using h.forward pos
  · intro neg
    by_cases eq : x = y
    · simp [Valuation.putSet, eq, Included]
    · simpa [Valuation.putSet, eq] using h.backward neg

theorem shadow (h : Ordered x up ρ η) (a : Region M.Val) :
    ρ.putSet x a = η.putSet x a := by
  have same : (ρ.putSet x a).sets = (η.putSet x a).sets := by
    funext y
    by_cases eq : y = x
    · simp [Valuation.putSet, eq]
    · simp only [Valuation.putSet, h.other y eq]
  change Valuation.mk ρ.elem (ρ.putSet x a).sets = Valuation.mk η.elem (η.putSet x a).sets
  rw [h.elem, same]

theorem of_included (ρ : Valuation M) (x : Var) {a b : Region M.Val}
    (ab : Included a b) : Ordered x true (ρ.putSet x a) (ρ.putSet x b) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro y ne
    simp [Valuation.putSet, ne]
  · intro _
    simpa [Valuation.putSet] using ab
  · intro h
    contradiction

theorem var (h : Ordered x up ρ η) (σ : SortEnv) (y : Var)
    (ok : ((Pat.var y).polarity x).permits up = true) :
    Included (M.denote σ ρ (.var y)) (M.denote σ η (.var y)) := by
  cases setVar : y.isSet with
  | false => simp [Model.denote, setVar, h.elem, Included]
  | true =>
    by_cases same : y = x
    · subst y
      have pos : up = true := by
        cases up with
        | true => rfl
        | false => simp [Pat.polarity, Polarity.permits, setVar] at ok
      simpa [Model.denote, setVar] using h.forward pos
    · simp [Model.denote, setVar, h.other y same, Included]

end Ordered
end Valuation
end KoreLean

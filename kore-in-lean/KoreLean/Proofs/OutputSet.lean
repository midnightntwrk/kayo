import KoreLean.Agreement

namespace KoreLean

variable {fs gs : List Pat} {std : Standard} {x : Request}

theorem Model.same_union {M : Model} (η : Valuation M) (same : SameSet fs gs) :
    SameRegion (M.unionOf η fs) (M.unionOf η gs) := by
  intro y
  constructor
  · rintro ⟨p, hp, hy⟩
    exact ⟨p, (same p).mp hp, hy⟩
  · rintro ⟨p, hp, hy⟩
    exact ⟨p, (same p).mpr hp, hy⟩

theorem P2.of_same_set (answer : P2 std x fs) (same : SameSet gs fs) : P2 std x gs :=
  fun w hw s hs η hη y =>
    (Model.same_union η same y).trans (answer w hw s hs η hη y)

/-- Matching the independently justified list is sufficient. A different
    spelling can still be semantically correct and needs another proof. -/
theorem P2.of_check (answer : P2 std x fs) (ok : Agreement.setEq gs fs = true) :
    P2 std x gs := answer.of_same_set (Agreement.setEq_iff.mp ok)

end KoreLean

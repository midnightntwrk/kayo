import KoreLean.Semantics

namespace KoreLean

theorem Valuation.Sorted.put {M : Model} {sig : Signature} {σ : SortEnv}
    {ρ : Valuation M} (h : ρ.Sorted sig σ) {x : Var} {v : M.Val}
    (hv : M.carrier (x.ty.subst σ) v) : (ρ.put x v).Sorted sig σ := by
  intro y hy
  refine ⟨?_, (h y hy).2⟩
  by_cases eq : y = x
  · subst y
    simpa [Valuation.put] using hv
  · simpa [Valuation.put, eq] using (h y hy).1

namespace Model

variable {M : Model} {σ : SortEnv} {ρ : Valuation M} {z : M.Val}
  {h : Head} {p q : Pat}

theorem app_nullary :
    M.denote σ ρ (.app h []) z ↔ M.rel (h.subst σ) [] z := by
  simp only [denote, denoteArgs, exists_eq_left]

theorem app_unary :
    M.denote σ ρ (.app h [p]) z ↔
    ∃ a, M.denote σ ρ p a ∧ M.rel (h.subst σ) [a] z := by
  rw [denote]
  constructor
  · rintro ⟨xs, hxs, hr⟩
    rw [denoteArgs] at hxs
    obtain ⟨a, tail, rfl, ha, ht⟩ := hxs
    rw [denoteArgs] at ht
    subst tail
    exact ⟨a, ha, hr⟩
  · rintro ⟨a, ha, hr⟩
    exact ⟨[a], by rw [denoteArgs]; exact ⟨a, [], rfl, ha, rfl⟩, hr⟩

theorem app_binary :
    M.denote σ ρ (.app h [p,q]) z ↔
    ∃ a b, M.denote σ ρ p a ∧ M.denote σ ρ q b ∧ M.rel (h.subst σ) [a,b] z := by
  rw [denote]
  constructor
  · rintro ⟨xs, hxs, hr⟩
    rw [denoteArgs] at hxs
    obtain ⟨a, tail, rfl, ha, ht⟩ := hxs
    rw [denoteArgs] at ht
    obtain ⟨b, rest, rfl, hb, hn⟩ := ht
    rw [denoteArgs] at hn
    subst rest
    exact ⟨a, b, ha, hb, hr⟩
  · rintro ⟨a, b, ha, hb, hr⟩
    refine ⟨[a,b], ?_, hr⟩
    rw [denoteArgs]
    refine ⟨a, [b], rfl, ha, ?_⟩
    rw [denoteArgs]
    exact ⟨b, [], rfl, hb, rfl⟩

theorem elem_iff {x : Var} (hx : x.isSet = false) :
    M.denote σ ρ (.var x) z ↔ z = ρ.elem x := by
  simp [denote, hx]

end Model
end KoreLean

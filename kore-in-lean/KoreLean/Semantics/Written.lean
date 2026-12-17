import KoreLean.Semantics

/-! The raw, sorted matching-logic theory of the selected text. This module
    does not import rules, priorities, builtin hosts or the evaluator. -/

namespace KoreLean

structure Written (sig : Signature) (M : Model) : Prop where
  sorted : M.Sorted sig
  axioms : ∀ f ∈ sig.axioms, M.Satisfies sig f
  aliases : ∀ d l r, Sentence.aliasDecl d l r ∈ sig.sentences → M.Defines sig d l r

def WrittenTheory (d : Definition) (root : String) : Theory :=
  Written (Signature.ofModule d root)

namespace Model

variable {M : Model} {sig : Signature} {ps : List String} {attrs : Attrs}
  {s t : KSort} {p q : Pat}

/-- As written, a rewrite is a positive axiom, exactly implication to next. -/
theorem rewrite_as_next (σ : SortEnv) (ρ : Valuation M) :
    M.denote σ ρ (.bin .rewrites s p q) =
    M.denote σ ρ (.bin .imp s p (.un .next s q)) := by
  simp only [denote, binary, unary]

theorem satisfies_rewrite :
    M.Satisfies sig ⟨ps, .bin .rewrites s p q, attrs⟩ ↔
    ∀ σ, GroundEnv sig ps σ → ∀ ρ : Valuation M, ρ.Sorted sig σ →
    ∀ x, M.carrier (s.subst σ) x → M.denote σ ρ p x →
      ∃ y, M.step (s.subst σ) x y ∧ M.denote σ ρ q y := by
  constructor
  · intro h σ hσ ρ hρ x hx
    have inst := h s rfl σ hσ ρ hρ x hx
    change M.denote σ ρ (.bin .rewrites s p q) x at inst
    rw [denote, binary] at inst
    exact inst.2
  · intro h u hu σ hσ ρ hρ x hx
    have eq : s = u := Option.some.inj hu
    subst u
    change M.denote σ ρ (.bin .rewrites s p q) x
    rw [denote, binary]
    exact ⟨hx, h σ hσ ρ hρ x hx⟩

/-- Equality compares the entire denotations, including the empty set.
    Its result sort needs one witness to read back the predicate. -/
theorem equality_of_satisfies
    (h : M.Satisfies sig ⟨ps, .cmp .eq s t p q, attrs⟩)
    {σ : SortEnv} (hσ : GroundEnv sig ps σ)
    {ρ : Valuation M} (hρ : ρ.Sorted sig σ) (hne : Inhabits (M.carrier (t.subst σ))) :
    SameRegion (M.denote σ ρ p) (M.denote σ ρ q) := by
  obtain ⟨z, hz⟩ := hne
  have inst := h t rfl σ hσ ρ hρ z hz
  change M.denote σ ρ (.cmp .eq s t p q) z at inst
  rw [denote, compareRegion] at inst
  exact inst.2

end Model

theorem Written.consequence {sig : Signature} {f : Formula} (hf : f ∈ sig.axioms) :
    Entails (Written sig) (fun M => M.Satisfies sig f) :=
  fun _ h => h.axioms f hf

end KoreLean

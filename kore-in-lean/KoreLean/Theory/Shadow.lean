import KoreLean.Theory.EquationOrder
import KoreLean.Semantics.Applications

/-! One useful t12 case for constructing models. The competing equations
    share a premise and an input profile, but may disagree arbitrarily on
    their conclusions. The earlier equation still needs its own proof. -/

namespace KoreLean.EquationOrder

variable {sig : Signature} {M : Model} {c : Choice} {number : Formula → Int}
  {f g : Formula} {key : Lhs} {σ : SortEnv} {ρ : Valuation M} {z : M.Val}

/-- The same valuation is an admissible witness for the earlier
    obligation. The argument tuple matters even with identical guards.
    An empty argument pattern would prevent the two matches from meeting. -/
theorem suppressed_of_common (first : g ∈ sig.axioms)
    (left : Competes sig c g key) (right : Competes sig c f key)
    (params : g.params = f.params) (lt : number g < number f)
    (ground : GroundEnv sig f.params σ) (sorted : ρ.Sorted sig σ)
    (guard : M.denote σ ρ key.premise z) (args : ∃ vs, M.denoteArgs σ ρ key.args vs) :
    Suppressed sig c number M f σ ρ z := by
  obtain ⟨vs, hv⟩ := args
  have env : GroundEnv sig g.params σ := params.symm ▸ ground
  exact ⟨key, right, g, first, key, left, lt, σ, env, rfl, rfl, ρ, sorted,
    guard, vs, hv, hv⟩

theorem formal_tuple (σ : SortEnv) (ρ : Valuation M) (xs : List Var)
    (elements : ∀ x ∈ xs, x.isSet = false) :
    M.denoteArgs σ ρ (xs.map Pat.var) (xs.map ρ.elem) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, Model.denoteArgs]
    exact ⟨_, _, rfl, (Model.elem_iff (elements x (.head _))).mpr rfl,
      ih (fun y h => elements y (.tail _ h))⟩

/-- Completely shadowed equations need no proof of their RHS. This
    covers arbitrary arities, repeated formals and sort parameters. -/
theorem shadowed {ps : List String} {t : KSort} {p q : Pat}
    {attrs : Attrs} {h : Head} {xs : List Var}
    (first : g ∈ sig.axioms)
    (left : Competes sig c g ⟨t, p, h, xs.map Pat.var⟩)
    (right : Competes sig c ⟨ps, .bin .imp t p q, attrs⟩ ⟨t, p, h, xs.map Pat.var⟩)
    (params : g.params = ps)
    (lt : number g < number ⟨ps, .bin .imp t p q, attrs⟩)
    (elements : ∀ x ∈ xs, x.isSet = false) :
    Holds sig c number M ⟨ps, .bin .imp t p q, attrs⟩ := by
  apply holds_imp_iff.mpr
  rintro θ env η sorted y _ ⟨hit, clear⟩
  exact False.elim (clear (suppressed_of_common first left right params lt env sorted hit
    ⟨_, formal_tuple θ η xs elements⟩))

end KoreLean.EquationOrder

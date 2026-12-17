import KoreLean.Proofs.Substitution.Scope

namespace KoreLean

theorem Var.subst_ty (σ : SortEnv) (x : Var) : (x.subst σ).ty = x.ty.subst σ := rfl

namespace Model

variable {M : Model} {x y : Var}

theorem denote_var_put_other (τ : SortEnv) (ρ : Valuation M) (ne : y ≠ x) (v : M.Val) :
    M.denote τ (ρ.put x v) (.var y) = M.denote τ ρ (.var y) := by
  simp [denote, Valuation.put, ne]

theorem denote_var_putSet_other (τ : SortEnv) (ρ : Valuation M) (ne : y ≠ x)
    (a : Region M.Val) :
    M.denote τ (ρ.putSet x a) (.var y) = M.denote τ ρ (.var y) := by
  simp [denote, Valuation.putSet, ne]

end Model

namespace Valuation

variable {M : Model} {σ τ : SortEnv} {θ : Var → Option Pat} {ρ η : Valuation M}
    {xs : List Var} {x : Var}

/-- Pull a valuation on instantiated variables back to the original names and sorts.
    Variables identified by the instantiation share their value. -/
def pullback (ρ : Valuation M) (σ : SortEnv) : Valuation M :=
  ⟨fun x => ρ.elem (x.subst σ), fun x => ρ.sets (x.subst σ)⟩

theorem Sorted.pullback {sig : Signature} (h : ρ.Sorted sig τ) (σ : SortEnv) :
    (ρ.pullback σ).Sorted sig (SortEnv.thenSubst σ τ) := by
  intro x hx
  rw [← KSort.subst_comp] at hx ⊢
  exact h (x.subst σ) hx

/-- A replacement is interpreted in the target sort environment.
    Its meaning must survive further binder updates. Closed, correctly
    bound singleton terms give this property for element variables. -/
def ReplacesAt (ρ η : Valuation M) (σ τ : SortEnv) (θ : Var → Option Pat)
    (y : Var) : Prop :=
  match θ y with
  | none => M.denote τ ρ (.var (y.subst σ)) =
      M.denote (SortEnv.thenSubst σ τ) η (.var y)
  | some v => ∀ ξ, M.denote τ ξ v = M.denote (SortEnv.thenSubst σ τ) η (.var y)

def Replaces (ρ η : Valuation M) (σ τ : SortEnv) (θ : Var → Option Pat)
    (xs : List Var) : Prop :=
  ∀ y ∈ xs, ρ.ReplacesAt η σ τ θ y

theorem ReplacesAt.denote (h : ρ.ReplacesAt η σ τ θ x) :
    M.denote τ ρ ((Pat.var x).subst σ θ) =
      M.denote (SortEnv.thenSubst σ τ) η (.var x) := by
  rw [Pat.subst]
  unfold ReplacesAt at h
  cases eq : θ x with
  | none =>
    rw [eq] at h
    exact h
  | some p =>
    rw [eq] at h
    exact h ρ

theorem ReplacesAt.pullback (ρ : Valuation M) (σ τ : SortEnv) (x : Var) :
    ρ.ReplacesAt (ρ.pullback σ) σ τ (fun _ => none) x := by
  simp only [ReplacesAt, Model.denote, Valuation.pullback, Var.subst]
  rfl

theorem Replaces.under_elem
    (h : ρ.Replaces η σ τ θ (xs.filter (fun y => y != x)))
    (hx : x.isSet = false) (fresh : ∀ y ∈ xs, y = x ∨ y.subst σ ≠ x.subst σ)
    (v : M.Val) :
    (ρ.put (x.subst σ) v).Replaces (η.put x v) σ τ (Pat.shadow x θ) xs := by
  intro y hy
  by_cases eq : y = x
  · subst y
    simp [ReplacesAt, Pat.shadow, Model.denote, Var.subst, hx, put]
  · have old := h y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr eq⟩)
    have ne := (fresh y hy).resolve_left eq
    have mask : Pat.shadow x θ y = θ y := by simp [Pat.shadow, Ne.symm eq]
    unfold ReplacesAt at old ⊢
    rw [mask, Model.denote_var_put_other _ η eq v,
      Model.denote_var_put_other _ ρ ne v]
    exact old

theorem Replaces.under_set
    (h : ρ.Replaces η σ τ θ (xs.filter (fun y => y != x)))
    (hx : x.isSet = true) (fresh : ∀ y ∈ xs, y = x ∨ y.subst σ ≠ x.subst σ)
    (a : Region M.Val) :
    (ρ.putSet (x.subst σ) a).Replaces (η.putSet x a) σ τ (Pat.shadow x θ) xs := by
  intro y hy
  by_cases eq : y = x
  · subst y
    simp [ReplacesAt, Pat.shadow, Model.denote, Var.subst, hx, putSet]
  · have old := h y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr eq⟩)
    have ne := (fresh y hy).resolve_left eq
    have mask : Pat.shadow x θ y = θ y := by simp [Pat.shadow, Ne.symm eq]
    unfold ReplacesAt at old ⊢
    rw [mask, Model.denote_var_putSet_other _ η eq a,
      Model.denote_var_putSet_other _ ρ ne a]
    exact old

end Valuation
end KoreLean

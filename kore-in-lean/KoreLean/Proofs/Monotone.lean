import KoreLean.Proofs.Monotone.Denotation

/-! Fixed point rules for KORE patterns. The polarity test is a sufficient
condition for unfolding. The binder clips both its input set and its result
to the variable's carrier, even for raw patterns without a sorting proof. -/

namespace KoreLean

theorem Pat.positive_of_fixed {b : Binder} {s : KSort} {x : Var} {p : Pat}
    (fixed : b.fixed = true) (checked : (Pat.bind b s x p).positiveFixedPoints = true) :
    p.positive x = true := by
  rw [Pat.positiveFixedPoints, Pat.every, Pat.fold, Bool.and_eq_true] at checked
  simpa [Pat.positiveBinder, fixed] using checked.1

namespace Model

variable {M : Model} {x : Var} {p : Pat}

theorem monotone_of_positive (σ : SortEnv) (ρ : Valuation M)
    (ok : p.positive x = true) :
    Fix.Monotone (fun a => M.denote σ (ρ.putSet x a) p) := by
  intro a b ab
  exact included_of_polarity σ x true (ρ.putSet x a) (ρ.putSet x b) p
    (Valuation.Ordered.of_included ρ x ab) ok

theorem antitone_of_negative (σ : SortEnv) (ρ : Valuation M)
    (ok : p.negative x = true) {a b : Region M.Val} (ab : Included a b) :
    Included (M.denote σ (ρ.putSet x b) p) (M.denote σ (ρ.putSet x a) p) :=
  included_of_polarity σ x false (ρ.putSet x b) (ρ.putSet x a) p
    (Valuation.Ordered.of_included ρ x ab).swap ok

/-- Exactly the operator used by Model.quantify for μ and ν. -/
def fixedBody (M : Model) (σ : SortEnv) (ρ : Valuation M) (x : Var) (p : Pat)
    (a : Region M.Val) : Region M.Val :=
  let domain := M.carrier (x.ty.subst σ)
  fun z => domain z ∧ M.denote σ (ρ.putSet x (fun v => domain v ∧ a v)) p z

theorem fixedBody_monotone (σ : SortEnv) (ρ : Valuation M) (ok : p.positive x = true) :
    Fix.Monotone (M.fixedBody σ ρ x p) := by
  rintro a b ab z ⟨hz, body⟩
  let domain := M.carrier (x.ty.subst σ)
  have inc : Included (fun v => domain v ∧ a v) (fun v => domain v ∧ b v) :=
    fun v h => ⟨h.1, ab v h.2⟩
  exact ⟨hz, monotone_of_positive σ ρ ok _ _ inc z body⟩

theorem denote_mu (σ : SortEnv) (ρ : Valuation M) (s : KSort) (x : Var) (p : Pat) :
    M.denote σ ρ (.bind .mu s x p) = Fix.least (M.fixedBody σ ρ x p) := by
  rw [denote]
  rfl

theorem denote_nu (σ : SortEnv) (ρ : Valuation M) (s : KSort) (x : Var) (p : Pat) :
    M.denote σ ρ (.bind .nu s x p) = Fix.greatest (M.fixedBody σ ρ x p) := by
  rw [denote]
  rfl

variable {σ : SortEnv} {ρ : Valuation M} {a : Region M.Val}

theorem mu_induction (s : KSort) (closed : Included (M.fixedBody σ ρ x p a) a) :
    Included (M.denote σ ρ (.bind .mu s x p)) a := by
  rw [denote_mu]
  exact fun _ h => h a closed

theorem nu_coinduction (s : KSort) (post : Included a (M.fixedBody σ ρ x p a)) :
    Included a (M.denote σ ρ (.bind .nu s x p)) := by
  rw [denote_nu]
  exact fun _ h => ⟨a, post, h⟩

private theorem unfold_body (fixed : SameRegion a (M.fixedBody σ ρ x p a)) :
    a = (fun z => M.carrier (x.ty.subst σ) z ∧ M.denote σ (ρ.putSet x a) p z) := by
  have clip : (fun v => M.carrier (x.ty.subst σ) v ∧ a v) = a := by
    funext v
    exact propext ⟨And.right, fun hv => ⟨((fixed v).mp hv).1, hv⟩⟩
  have same : a = M.fixedBody σ ρ x p a := funext fun z => propext (fixed z)
  exact same.trans (by simp only [fixedBody, clip])

theorem mu_unfold (σ : SortEnv) (ρ : Valuation M) (s : KSort) (ok : p.positive x = true) :
    M.denote σ ρ (.bind .mu s x p) =
      (fun z => M.carrier (x.ty.subst σ) z ∧
        M.denote σ (ρ.putSet x (M.denote σ ρ (.bind .mu s x p))) p z) := by
  rw [denote_mu]
  exact unfold_body (Fix.least_fixed (fixedBody_monotone σ ρ ok))

theorem nu_unfold (σ : SortEnv) (ρ : Valuation M) (s : KSort) (ok : p.positive x = true) :
    M.denote σ ρ (.bind .nu s x p) =
      (fun z => M.carrier (x.ty.subst σ) z ∧
        M.denote σ (ρ.putSet x (M.denote σ ρ (.bind .nu s x p))) p z) := by
  rw [denote_nu]
  exact unfold_body (Fix.greatest_fixed (fixedBody_monotone σ ρ ok))

end Model
end KoreLean

import KoreLean.Proofs.SortIdentity

/-! Sort instantiation acts on syntax by a simultaneous substitution.
Composition here is syntactic. Semantic transport across binders needs the
additional freshness fact proved in Substitution.Scope. -/

namespace KoreLean

def SortEnv.thenSubst (σ τ : SortEnv) : SortEnv := fun n => (σ n).subst τ

theorem SortEnv.thenSubst_id (σ : SortEnv) : SortEnv.thenSubst σ KSort.var = σ :=
  funext fun n => KSort.subst_id (σ n)

namespace KSort

mutual
  theorem subst_comp (σ τ : SortEnv) (s : KSort) :
      (s.subst σ).subst τ = s.subst (SortEnv.thenSubst σ τ) := by
    cases s with
    | var _ => rfl
    | app n ss => rw [subst, subst, substList_comp σ τ ss, subst]

  theorem substList_comp (σ τ : SortEnv) (ss : List KSort) :
      substList τ (substList σ ss) = substList (SortEnv.thenSubst σ τ) ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      rw [substList, substList, subst_comp σ τ s, substList_comp σ τ ss, substList]
end

end KSort

theorem Head.subst_comp (σ τ : SortEnv) (h : Head) :
    (h.subst σ).subst τ = h.subst (SortEnv.thenSubst σ τ) := by
  simp only [Head.subst, KSort.substList_comp]

theorem Var.subst_id (x : Var) : x.subst KSort.var = x := by
  cases x
  simp only [Var.subst, KSort.subst_id]

theorem Var.subst_comp (σ τ : SortEnv) (x : Var) :
    (x.subst σ).subst τ = x.subst (SortEnv.thenSubst σ τ) := by
  simp only [Var.subst, KSort.subst_comp]

namespace Pat

def shadow (x : Var) (θ : Var → Option Pat) : Var → Option Pat :=
  fun y => if x == y then none else θ y

theorem shadow_nil (x : Var) : shadow x (fun _ => none) = fun _ => none := by
  funext y
  simp [shadow]

theorem subst_bind (σ : SortEnv) (θ : Var → Option Pat) (b : Binder) (s : KSort)
    (x : Var) (p : Pat) :
    (bind b s x p).subst σ θ =
      bind b (s.subst σ) (x.subst σ) (p.subst σ (shadow x θ)) := by
  rw [subst]
  rfl

theorem instantiate_bind (σ : SortEnv) (b : Binder) (s : KSort) (x : Var) (p : Pat) :
    (bind b s x p).instantiate σ =
      bind b (s.subst σ) (x.subst σ) (p.instantiate σ) := by
  simp only [instantiate, subst_bind, shadow_nil]

theorem substList_eq_map (σ : SortEnv) (θ : Var → Option Pat) (ps : List Pat) :
    substList σ θ ps = ps.map (subst σ θ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [substList, List.map_cons, ih]

theorem instantiate_app (σ : SortEnv) (h : Head) (ps : List Pat) :
    (app h ps).instantiate σ = app (h.subst σ) (ps.map (fun p => p.instantiate σ)) := by
  simp only [instantiate, subst, substList_eq_map]

mutual
  theorem instantiate_id (p : Pat) : p.instantiate KSort.var = p := by
    cases p with
    | var x => simp [instantiate, subst, Var.subst_id]
    | lit _ => rfl
    | app h ps => rw [instantiate, subst, Head.subst_id, instantiateArgs_id ps]
    | bind b s x p =>
      rw [instantiate_bind, Var.subst_id, KSort.subst_id, instantiate_id p]
    | un _ _ p | test _ _ _ p =>
      have ih := instantiate_id p
      simp only [instantiate] at ih ⊢
      simp only [subst, KSort.subst_id, ih]
    | bin _ _ p q | cmp _ _ _ p q =>
      have left := instantiate_id p
      have right := instantiate_id q
      simp only [instantiate] at left right ⊢
      simp only [subst, KSort.subst_id, left, right]
    | top _ | bot _ | dv _ _ => simp only [instantiate, subst, KSort.subst_id]

  theorem instantiateArgs_id (ps : List Pat) :
      substList KSort.var (fun _ => none) ps = ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have ih := instantiate_id p
      unfold instantiate at ih
      rw [substList, ih, instantiateArgs_id ps]
end

mutual
  theorem instantiate_comp (σ τ : SortEnv) (p : Pat) :
      (p.instantiate σ).instantiate τ = p.instantiate (SortEnv.thenSubst σ τ) := by
    cases p with
    | var x => simp [instantiate, subst, Var.subst_comp]
    | lit _ => rfl
    | app h ps =>
      simp only [instantiate, subst, Head.subst_comp, instantiateArgs_comp σ τ ps]
    | bind b s x p =>
      rw [instantiate_bind, instantiate_bind, instantiate_bind, KSort.subst_comp,
        Var.subst_comp, instantiate_comp σ τ p]
    | un _ _ p | test _ _ _ p =>
      have ih := instantiate_comp σ τ p
      simp only [instantiate] at ih ⊢
      simp only [subst, KSort.subst_comp, ih]
    | bin _ _ p q | cmp _ _ _ p q =>
      have left := instantiate_comp σ τ p
      have right := instantiate_comp σ τ q
      simp only [instantiate] at left right ⊢
      simp only [subst, KSort.subst_comp, left, right]
    | top _ | bot _ | dv _ _ => simp only [instantiate, subst, KSort.subst_comp]

  theorem instantiateArgs_comp (σ τ : SortEnv) (ps : List Pat) :
      substList τ (fun _ => none) (substList σ (fun _ => none) ps) =
        substList (SortEnv.thenSubst σ τ) (fun _ => none) ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have ih := instantiate_comp σ τ p
      unfold instantiate at ih
      simp only [substList, ih, instantiateArgs_comp σ τ ps]
end

end Pat
end KoreLean

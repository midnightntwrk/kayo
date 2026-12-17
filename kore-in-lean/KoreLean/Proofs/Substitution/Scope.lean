import KoreLean.Proofs.FreeVars
import KoreLean.Proofs.Substitution.Sort

/-! A binder must remain distinct from the other variables free in its
body. The scope check enforces this for every sort instantiation, including
non-injective ones. Free variables may coalesce, in which case the valuation
on the instantiated syntax assigns them a common value. -/

namespace KoreLean

namespace Pat

def freshBinder (σ : SortEnv) : Pat → Bool
  | .bind _ _ x p => p.freeVars.all fun y => y == x || y.subst σ != x.subst σ
  | _ => true

def NoCapture (σ : SortEnv) (p : Pat) : Prop := p.every (freshBinder σ) = true

theorem NoCapture.bind_iff (σ : SortEnv) (b : Binder) (s : KSort) (x : Var) (p : Pat) :
    NoCapture σ (.bind b s x p) ↔
      (∀ y ∈ p.freeVars, y = x ∨ y.subst σ ≠ x.subst σ) ∧ NoCapture σ p := by
  simp only [NoCapture, every, fold, freshBinder, Bool.and_eq_true, List.all_cons,
    id_eq, List.all_nil, Bool.and_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]

theorem NoCapture.id {p : Pat} (kind : p.binderKinds = true) : NoCapture KSort.var p := by
  refine every_implies (f := binderKind) (g := freshBinder KSort.var) ?_ p kind
  intro q _
  cases q with
  | bind b s x body =>
    rw [freshBinder, List.all_eq_true]
    intro y _
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Var.subst_id, Var.subst_id]
    exact Classical.em (y = x)
  | _ => rfl

end Pat

namespace P1

/- Name the local algebra from bindingOK to permit induction with
   arbitrary enclosing binders. The root theorem uses definitional equality. -/
private def checkScope (params : List String) (q : Pat)
    (cs : List (List Var → Bool)) (env : List Var) : Bool :=
  q.localSorts.all (paramsOK params) &&
    match q with
    | .var x =>
      match env.find? (Var.sameName x) with
      | some y => y.ty == x.ty
      | none => true
    | .bind _ _ x _ => cs.all fun c => c (x :: env)
    | _ => cs.all fun c => c env

private def Resolved (env xs : List Var) : Prop :=
  ∀ y ∈ xs, ∀ x, env.find? (Var.sameName y) = some x → y = x

private theorem Resolved.bind {env xs : List Var} {x : Var}
    (h : Resolved (x :: env) xs) :
    Resolved env (xs.filter fun y => y != x) := by
  intro y hy z hz
  obtain ⟨mem, ne⟩ := List.mem_filter.mp hy
  by_cases same : Var.sameName y x = true
  · exact False.elim (bne_iff_ne.mp ne (h y mem x (List.find?_cons_of_pos same)))
  · exact h y mem z ((List.find?_cons_of_neg same).trans hz)

private theorem Resolved.fresh {env xs : List Var} {x : Var}
    (h : Resolved (x :: env) xs) (σ : SortEnv) :
    ∀ y ∈ xs, y = x ∨ y.subst σ ≠ x.subst σ := by
  intro y hy
  by_cases eq : y.subst σ = x.subst σ
  · have same : Var.sameName y x = true := by
      rw [Var.sameName, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      have name := congrArg Var.name eq
      have kind := congrArg Var.isSet eq
      exact ⟨name, kind⟩
    exact Or.inl (h y hy x (List.find?_cons_of_pos same))
  · exact Or.inr eq

private theorem scopeArgs (params : List String) (env : List Var) (ps : List Pat) :
    ((Pat.foldList (checkScope params) ps).all fun c => c env) = true ↔
      ∀ p ∈ ps, Pat.fold (checkScope params) p env = true := by
  induction ps with
  | nil => simp [Pat.foldList]
  | cons p ps ih =>
    simp only [Pat.foldList, List.all_cons, Bool.and_eq_true, List.forall_mem_cons, ih]

mutual
  private theorem scope (σ : SortEnv) (params : List String) (env : List Var)
      (p : Pat) (ok : p.fold (checkScope params) env = true) :
      p.NoCapture σ ∧ Resolved env p.freeVars := by
    cases p with
    | var v =>
      refine ⟨rfl, ?_⟩
      intro y hy x hx
      have eq : y = v := by simpa [Pat.freeVars, Pat.fold] using hy
      subst y
      have same := List.find?_some hx
      simp only [Var.sameName, Bool.and_eq_true, beq_iff_eq] at same
      simp only [Pat.fold, checkScope, hx, Bool.and_eq_true, beq_iff_eq] at ok
      cases x
      cases v
      simp only [Var.mk.injEq]
      exact ⟨same.1, ok.2.symm, same.2⟩
    | app h ps =>
      simp only [Pat.fold, checkScope, Bool.and_eq_true] at ok
      have ih := scopeList σ params env ps ((scopeArgs params env ps).mp ok.2)
      refine ⟨(Pat.every_app_iff (Pat.freshBinder σ) h ps).mpr
        ⟨rfl, fun q hq => (ih q hq).1⟩, ?_⟩
      rw [Pat.freeVars_app]
      intro y hy
      obtain ⟨vs, hvs, hmem⟩ := List.mem_flatten.mp hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvs
      exact (ih q hq).2 y hmem
    | un _ _ p | test _ _ _ p =>
      simp only [Pat.fold, checkScope, Bool.and_eq_true, List.all_cons, List.all_nil,
        Bool.and_true] at ok
      have ih := scope σ params env p ok.2
      constructor
      · simp only [Pat.NoCapture, Pat.every, Pat.fold, Pat.freshBinder, List.all_cons,
          List.all_nil, id_eq, Bool.and_true, Bool.true_and]
        exact ih.1
      · simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        exact ih.2
    | bind op s x p =>
      simp only [Pat.fold, checkScope, Bool.and_eq_true, List.all_cons, List.all_nil,
        Bool.and_true] at ok
      have ih := scope σ params (x :: env) p ok.2
      rw [Pat.NoCapture.bind_iff, Pat.freeVars_bind]
      exact ⟨⟨ih.2.fresh σ, ih.1⟩, ih.2.bind⟩
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [Pat.fold, checkScope, Bool.and_eq_true, List.all_cons, List.all_nil,
        Bool.and_true] at ok
      have left := scope σ params env p ok.2.1
      have right := scope σ params env q ok.2.2
      constructor
      · simp only [Pat.NoCapture, Pat.every, Pat.fold, Pat.freshBinder, List.all_cons,
          List.all_nil, id_eq, Bool.and_true, Bool.true_and, Bool.and_eq_true]
        exact ⟨left.1, right.1⟩
      · simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        intro y hy
        exact (List.mem_append.mp hy).elim (left.2 y) (right.2 y)
    | lit _ | top _ | bot _ | dv _ _ =>
      refine ⟨rfl, ?_⟩
      intro y hy
      simp [Pat.freeVars, Pat.fold] at hy

  private theorem scopeList (σ : SortEnv) (params : List String) (env : List Var)
      (ps : List Pat) (ok : ∀ p ∈ ps, p.fold (checkScope params) env = true) :
      ∀ p ∈ ps, p.NoCapture σ ∧ Resolved env p.freeVars := by
    cases ps with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons p ps =>
      have hdOk := scope σ params env p (ok p (.head _))
      have rest := scopeList σ params env ps (fun q hq => ok q (.tail _ hq))
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact hdOk
      · exact rest q mem
end

theorem noCapture_of_bindingOK {params : List String} {p : Pat}
    (ok : bindingOK params p = true) (σ : SortEnv) : p.NoCapture σ :=
  (scope σ params [] p ok).1

theorem noCapture_of_patternOK {sig : Signature} {params : List String} {p : Pat}
    (ok : patternOK sig params p = true) (σ : SortEnv) : p.NoCapture σ := by
  simp only [patternOK, Bool.and_eq_true] at ok
  exact noCapture_of_bindingOK ok.1.1 σ

end P1
end KoreLean

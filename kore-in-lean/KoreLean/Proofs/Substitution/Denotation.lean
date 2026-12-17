import KoreLean.Proofs.Substitution.Valuation

namespace KoreLean.Model

variable {M : Model}

mutual
  /-- Simultaneously instantiate sorts and substitute terms. The valuation
      relation is needed only on the free variables of the original pattern.
      Inserted patterns are already in the target syntax. -/
  theorem denote_subst (σ τ : SortEnv) (θ : Var → Option Pat) (ρ η : Valuation M) (p : Pat)
      (kind : p.binderKinds = true) (fresh : p.NoCapture σ)
      (values : ρ.Replaces η σ τ θ p.freeVars) :
      M.denote τ ρ (p.subst σ θ) = M.denote (SortEnv.thenSubst σ τ) η p := by
    cases p with
    | var x =>
      exact (values x (by simp [Pat.freeVars, Pat.fold])).denote
    | lit _ | bot _ => rfl
    | top _ | dv _ _ => simp only [Pat.subst, denote, KSort.subst_comp]
    | app h ps =>
      have kinds := ((Pat.every_app_iff Pat.binderKind h ps).mp kind).2
      have safe := ((Pat.every_app_iff (Pat.freshBinder σ) h ps).mp fresh).2
      rw [Pat.freeVars_app] at values
      have args : ∀ q ∈ ps, ρ.Replaces η σ τ θ q.freeVars := by
        intro q hq x hx
        exact values x (List.mem_flatten.mpr
          ⟨q.freeVars, List.mem_map.mpr ⟨q, hq, rfl⟩, hx⟩)
      have ih := denote_substArgs σ τ θ ρ η ps kinds safe args
      simp only [Pat.subst, denote, Head.subst_comp, ih]
    | un _ _ p | test _ _ _ p =>
      simp only [Pat.binderKinds, Pat.NoCapture, Pat.every, Pat.fold, Pat.binderKind,
        Pat.freshBinder, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.true_and] at kind fresh
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      have ih := denote_subst σ τ θ ρ η p kind fresh values
      simp only [Pat.subst, denote, KSort.subst_comp, ih]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [Pat.binderKinds, Pat.NoCapture, Pat.every, Pat.fold, Pat.binderKind,
        Pat.freshBinder, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.true_and, Bool.and_eq_true] at kind fresh
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      change ρ.Replaces η σ τ θ (p.freeVars ++ q.freeVars) at values
      have left := denote_subst σ τ θ ρ η p kind.1 fresh.1
        (fun x hx => values x (List.mem_append_left _ hx))
      have right := denote_subst σ τ θ ρ η q kind.2 fresh.2
        (fun x hx => values x (List.mem_append_right _ hx))
      simp only [Pat.subst, denote, KSort.subst_comp, left, right]
    | bind op s x p =>
      obtain ⟨hx, hp⟩ := (Pat.binderKinds_bind op s x p).mp kind
      obtain ⟨distinct, safe⟩ := (Pat.NoCapture.bind_iff σ op s x p).mp fresh
      rw [Pat.freeVars_bind] at values
      rw [Pat.subst_bind]
      cases op with
      | ex | all =>
        have atValue := fun v : M.Val =>
          denote_subst σ τ (Pat.shadow x θ) (ρ.put (x.subst σ) v) (η.put x v) p
            hp safe (values.under_elem hx distinct v)
        simp only [denote, quantify, Var.subst_ty, KSort.subst_comp, atValue]
      | mu | nu =>
        have atSet := fun a : Region M.Val =>
          denote_subst σ τ (Pat.shadow x θ) (ρ.putSet (x.subst σ) a) (η.putSet x a) p
            hp safe (values.under_set hx distinct a)
        simp only [denote, quantify, Var.subst_ty, KSort.subst_comp, atSet]

  theorem denote_substArgs (σ τ : SortEnv) (θ : Var → Option Pat)
      (ρ η : Valuation M) (ps : List Pat)
      (kind : ∀ p ∈ ps, p.binderKinds = true) (fresh : ∀ p ∈ ps, p.NoCapture σ)
      (values : ∀ p ∈ ps, ρ.Replaces η σ τ θ p.freeVars) :
      M.denoteArgs τ ρ (Pat.substList σ θ ps) =
        M.denoteArgs (SortEnv.thenSubst σ τ) η ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have hdOk := denote_subst σ τ θ ρ η p
        (kind p (.head _)) (fresh p (.head _)) (values p (.head _))
      have rest := denote_substArgs σ τ θ ρ η ps (fun q hq => kind q (.tail _ hq))
        (fun q hq => fresh q (.tail _ hq)) (fun q hq => values q (.tail _ hq))
      simp only [Pat.substList, denoteArgs, hdOk, rest]
end

theorem denote_instantiate (σ τ : SortEnv) (ρ : Valuation M) {p : Pat}
    (kind : p.binderKinds = true) (fresh : p.NoCapture σ) :
    M.denote τ ρ (p.instantiate σ) =
      M.denote (SortEnv.thenSubst σ τ) (ρ.pullback σ) p :=
  denote_subst σ τ (fun _ => none) ρ (ρ.pullback σ) p kind fresh
    (fun x _ => Valuation.ReplacesAt.pullback ρ σ τ x)

/-- P1 discharges both binder conditions, including the potential
    collision of variables after replacing a sort parameter. -/
theorem denotes_instantiate {sig : Signature} {params : List String} {p : Pat}
    (ok : P1.patternOK sig params p = true) (σ : SortEnv) (ρ : Valuation M) :
    M.denotes ρ (p.instantiate σ) = M.denote σ (ρ.pullback σ) p := by
  rw [denotes, denote_instantiate σ KSort.var ρ (P1.binderKinds_of_patternOK ok)
    (P1.noCapture_of_patternOK ok σ), SortEnv.thenSubst_id]

/-- A schematic axiom valid in a model stays valid at the syntax instance
    used by an evaluator. Only the original source is checked. -/
theorem Satisfies.instantiate {sig : Signature} {f : Formula} {s : KSort}
    (sat : M.Satisfies sig f) (ok : P1.patternOK sig f.params f.body = true)
    (ty : sig.result? f.body = some s) {σ : SortEnv} (ground : GroundEnv sig f.params σ)
    {ρ : Valuation M} (sorted : ρ.Sorted sig KSort.var) :
    Included (M.carrier (s.subst σ)) (M.denotes ρ (f.body.instantiate σ)) := by
  rw [denotes_instantiate ok]
  have pulled := sorted.pullback σ
  rw [SortEnv.thenSubst_id] at pulled
  exact sat s ty σ ground _ pulled

end KoreLean.Model

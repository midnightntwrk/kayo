import KoreLean.Proofs.FreeVars

namespace KoreLean

variable {M : Model} {sig : Signature}

theorem Valuation.Sorted.identity {η : Valuation M} {σ : SortEnv}
    (sorted : η.Sorted sig σ) : η.Sorted sig KSort.var := by
  intro x hx
  rw [KSort.subst_id] at hx ⊢
  have fixed := KSort.subst_ground σ x.ty (sig.sortOK_ground _ hx)
  have value := sorted x (by rw [fixed]; exact hx)
  rwa [fixed] at value

namespace Model

private theorem quantify_mono (σ : SortEnv) (η : Valuation M) (op : Binder)
    (s : KSort) (x : Var) (body : Valuation M → Region M.Val)
    (same : x.ty.subst σ = x.ty) :
    M.quantify σ η op s x body = M.quantify KSort.var η op s x body := by
  unfold quantify
  rw [same, KSort.subst_id]

mutual
  theorem denote_mono_eq (σ : SortEnv) (η : Valuation M) (p : Pat)
      (checked : p.every (P1.nodeOK sig []) = true) :
      M.denote σ η p = M.denote KSort.var η p := by
    cases p with
    | var _ | bot _ | lit _ => rfl
    | top s | dv s _ =>
      have same := P1.checked_subst σ checked (s := s) (.head _)
      simp only [denote, same, KSort.subst_id]
    | app h ps =>
      obtain ⟨_, children⟩ := (Pat.every_app_iff _ h ps).mp checked
      have same := Head.subst_ground σ h
        (sig.sortArgs_ground h.sorts (fun _ mem => P1.checked_local checked mem))
      simp only [denote, same, Head.subst_id, denoteArgs_mono σ η ps children]
    | un op s p =>
      have same := P1.checked_subst σ checked (s := s) (.head _)
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at checked
      simp only [denote, same, KSort.subst_id, denote_mono_eq σ η p checked.2]
    | bin op s p q =>
      have same := P1.checked_subst σ checked (s := s) (.head _)
      obtain ⟨_, _, left, right⟩ := P1.checked_bin checked
      simp only [denote, same, KSort.subst_id, denote_mono_eq σ η p left,
        denote_mono_eq σ η q right]
    | bind op s x p =>
      have same := P1.checked_subst σ checked (s := s) (.head _)
      have bound := P1.checked_subst σ checked (s := x.ty) (.tail _ (.head _))
      obtain ⟨_, _, child⟩ := P1.checked_bind checked
      have body : (fun ν : Valuation M => M.denote σ ν p) =
          (fun ν => M.denote KSort.var ν p) :=
        funext fun ν => denote_mono_eq σ ν p child
      rw [denote, denote, same, KSort.subst_id, body]
      exact quantify_mono σ η op s x _ bound
    | test op a s p =>
      have arg := P1.checked_subst σ checked (s := a) (.head _)
      have same := P1.checked_subst σ checked (s := s) (.tail _ (.head _))
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at checked
      simp only [denote, arg, same, KSort.subst_id, denote_mono_eq σ η p checked.2]
    | cmp op a s p q =>
      have same := P1.checked_subst σ checked (s := s) (.tail _ (.head _))
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at checked
      simp only [denote, same, KSort.subst_id, denote_mono_eq σ η p checked.2.1,
        denote_mono_eq σ η q checked.2.2]

  theorem denoteArgs_mono (σ : SortEnv) (η : Valuation M) (ps : List Pat)
      (checked : ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true) :
      M.denoteArgs σ η ps = M.denoteArgs KSort.var η ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have head := denote_mono_eq σ η p (checked p (.head _))
      have tail := denoteArgs_mono σ η ps (fun q h => checked q (.tail _ h))
      simp only [denoteArgs, head, tail]
end

/-- If the node checks need no sort parameters, even fixed-point domains
    are independent of the caller's sort environment. This is an equality
    of regions for each valuation. No model law is needed. -/
theorem denote_mono (σ : SortEnv) (η : Valuation M) {p : Pat}
    (checked : p.every (P1.nodeOK sig []) = true) :
    M.denote σ η p = M.denotes η p :=
  denote_mono_eq σ η p checked

end Model
end KoreLean

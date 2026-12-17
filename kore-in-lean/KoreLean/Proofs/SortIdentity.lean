import KoreLean.Signature

namespace KoreLean

namespace KSort

private theorem all_foldList (v : String → Bool) (f : String → List Bool → Bool)
    (ss : List KSort) :
    (foldList v f ss).all id = true ↔ ∀ s ∈ ss, fold v f s = true := by
  induction ss with
  | nil => simp [foldList]
  | cons s ss ih =>
    simp only [foldList, List.all_cons, id, Bool.and_eq_true, List.forall_mem_cons, ih]

theorem ground_app (n : String) (ss : List KSort) :
    (app n ss).ground = true ↔ ∀ s ∈ ss, s.ground = true := by
  unfold ground
  rw [fold, all_foldList]

mutual
  theorem subst_ground (σ : SortEnv) (s : KSort) (h : s.ground = true) :
      s.subst σ = s := by
    cases s with
    | var _ => simp [ground, fold] at h
    | app n ss => rw [subst, substList_ground σ ss ((ground_app n ss).mp h)]

  theorem substList_ground (σ : SortEnv) (ss : List KSort)
      (h : ∀ s ∈ ss, s.ground = true) : substList σ ss = ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      rw [substList, subst_ground σ s (h _ (.head _)),
        substList_ground σ ss (fun t ht => h t (.tail _ ht))]
end

end KSort

namespace Signature

mutual
  /-- The sort check with no parameters excludes sort variables at every depth. -/
  theorem sortOK_ground (sig : Signature) (s : KSort) (h : sig.sortOK [] s = true) :
      s.ground = true := by
    cases s with
    | var _ => simp [sortOK, KSort.fold] at h
    | app n ss =>
      unfold sortOK at h
      rw [KSort.fold] at h
      split at h
      · contradiction
      · rw [Bool.and_eq_true, KSort.all_foldList] at h
        apply (KSort.ground_app n ss).mpr
        exact sortArgs_ground sig ss h.2

  theorem sortArgs_ground (sig : Signature) (ss : List KSort)
      (h : ∀ s ∈ ss, sig.sortOK [] s = true) : ∀ s ∈ ss, s.ground = true := by
    cases ss with
    | nil => simp
    | cons s ss =>
      rw [List.forall_mem_cons]
      exact ⟨sortOK_ground sig s (h _ (.head _)),
        sortArgs_ground sig ss (fun t ht => h t (.tail _ ht))⟩
end

end Signature

theorem Head.subst_id (h : Head) : h.subst KSort.var = h := by
  cases h
  simp only [Head.subst, KSort.substList_id]

theorem Head.subst_ground (σ : SortEnv) (h : Head) (hs : ∀ s ∈ h.sorts, s.ground = true) :
    h.subst σ = h := by
  unfold Head.subst
  rw [KSort.substList_ground σ h.sorts hs]

end KoreLean

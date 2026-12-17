import KoreLean.Proofs.SortIdentity

/-! First-order projection of a configuration sort onto a rule schema.
    Collect candidate bindings by position. A separate full equality
    check rejects head, arity and repeated-parameter mismatches. -/

namespace KoreLean.Schemas

mutual
  def names : KSort → List String
    | .var n => [n]
    | .app _ ss => namesList ss

  def namesList : List KSort → List String
    | [] => []
    | s :: ss => names s ++ namesList ss
end

abbrev Assignment := List (String × KSort)

mutual
  def collect : KSort → KSort → Assignment
    | .var n, t => [(n, t)]
    | .app _ ss, .app _ ts => collectList ss ts
    | .app .., .var _ => []

  def collectList : List KSort → List KSort → Assignment
    | s :: ss, t :: ts => collect s t ++ collectList ss ts
    | _, _ => []
end

def project (u t : KSort) : SortEnv :=
  fun n => ((collect u t).lookup n).getD (.var n)

mutual
  theorem collect_subst (σ : SortEnv) (u : KSort) :
      collect u (u.subst σ) = (names u).map (fun n => (n, σ n)) := by
    cases u with
    | var _ => rfl
    | app n ss => rw [KSort.subst, collect, names, collectList_subst σ ss]

  theorem collectList_subst (σ : SortEnv) (us : List KSort) :
      collectList us (KSort.substList σ us) = (namesList us).map (fun n => (n, σ n)) := by
    cases us with
    | nil => rfl
    | cons u us =>
      rw [KSort.substList, collectList, namesList, List.map_append,
        collect_subst σ u, collectList_subst σ us]
end

private theorem lookup (σ : SortEnv) (ns : List String) (n : String) :
    (ns.map (fun x => (x, σ x))).lookup n = if n ∈ ns then some (σ n) else none := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    by_cases eq : n = a
    · subst a; simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr eq, eq, ih]

/-- A genuine matching assignment determines every parameter that
    occurs in the configuration sort, including repeated occurrences. -/
theorem project_subst (σ : SortEnv) (u : KSort) (n : String) :
    project u (u.subst σ) n = if n ∈ names u then σ n else .var n := by
  rw [project, collect_subst, lookup]
  by_cases h : n ∈ names u <;> simp [h]

theorem recover {σ : SortEnv} {u t : KSort} (eq : u.subst σ = t)
    {n : String} (mem : n ∈ names u) : project u t n = σ n := by
  rw [← eq, project_subst, ite_eq_left mem]

theorem determined {σ τ : SortEnv} {u t : KSort}
    (hs : u.subst σ = t) (ht : u.subst τ = t)
    {n : String} (mem : n ∈ names u) : σ n = τ n :=
  (recover hs mem).symm.trans (recover ht mem)

mutual
  theorem subst_names (σ τ : SortEnv) (u : KSort)
      (same : ∀ n ∈ names u, σ n = τ n) : u.subst σ = u.subst τ := by
    cases u with
    | var n => exact same n (.head _)
    | app n ss =>
      rw [KSort.subst, KSort.subst, substList_names σ τ ss same]

  theorem substList_names (σ τ : SortEnv) (us : List KSort)
      (same : ∀ n ∈ namesList us, σ n = τ n) :
      KSort.substList σ us = KSort.substList τ us := by
    cases us with
    | nil => rfl
    | cons u us =>
      rw [namesList] at same
      rw [KSort.substList, KSort.substList,
        subst_names σ τ u (fun n h => same n (List.mem_append_left _ h)),
        substList_names σ τ us (fun n h => same n (List.mem_append_right _ h))]
end

theorem rebuild {σ : SortEnv} {u t : KSort} (eq : u.subst σ = t) :
    u.subst (project u t) = t :=
  (subst_names _ σ u (fun _ h => recover eq h)).trans eq

/- The projected environment forgets unrelated names. If a sort
    becomes ground after projection, every relevant name survived. -/
mutual
  theorem subst_restrict {σ τ : SortEnv}
      (sub : ∀ n, τ n = σ n ∨ τ n = .var n) (u : KSort)
      (ground : (u.subst τ).ground = true) : u.subst σ = u.subst τ := by
    cases u with
    | var n =>
      rcases sub n with eq | unset
      · exact eq.symm
      · simp [KSort.subst, unset, KSort.ground, KSort.fold] at ground
    | app n ss =>
      rw [KSort.subst, KSort.ground_app] at ground
      rw [KSort.subst, KSort.subst, substList_restrict sub ss ground]

  theorem substList_restrict {σ τ : SortEnv}
      (sub : ∀ n, τ n = σ n ∨ τ n = .var n) (us : List KSort)
      (ground : ∀ u ∈ KSort.substList τ us, u.ground = true) :
      KSort.substList σ us = KSort.substList τ us := by
    cases us with
    | nil => rfl
    | cons u us =>
      rw [KSort.substList] at ground
      rw [KSort.substList, KSort.substList, subst_restrict sub u (ground _ (.head _)),
        substList_restrict sub us (fun _ h => ground _ (.tail _ h))]
end

theorem restricts {σ : SortEnv} {u t : KSort} (eq : u.subst σ = t) (n : String) :
    project u t n = σ n ∨ project u t n = .var n := by
  rw [← eq, project_subst]
  split <;> simp

end KoreLean.Schemas

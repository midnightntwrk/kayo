import KoreLean.Proofs.Scope

namespace KoreLean.P1.Spec

abbrev Context := Sentence → Prop

/-- Separate the variable and constructor rules to express each of the
    three sort judgments used by the catalogue. -/
inductive SortTree (variableOK : String → Prop) (headOK : String → Nat → Prop) :
    KSort → Prop where
  | var {n} : variableOK n → SortTree variableOK headOK (.var n)
  | app {n} {ss : List KSort} : headOK n ss.length →
      (∀ s ∈ ss, SortTree variableOK headOK s) → SortTree variableOK headOK (.app n ss)

def Parameters (params : List String) : KSort → Prop :=
  SortTree (· ∈ params) (fun _ _ => True)

def SortNames (V : Context) : KSort → Prop :=
  SortTree (fun _ => True) (fun n _ => ∃ d, V (.sortDecl d) ∧ d.name = n)

def WellSorted (V : Context) (params : List String) : KSort → Prop :=
  SortTree (· ∈ params) (fun n k => ∃ d, V (.sortDecl d) ∧ d.name = n ∧ d.params.length = k)

def Symbol (V : Context) (n : String) (d : SymbolDecl) : Prop :=
  (V (.symbol d) ∨ ∃ l r, V (.aliasDecl d l r)) ∧ d.name = n

private theorem foldList_map (v : String → Bool) (f : String → List Bool → Bool)
    (ss : List KSort) : KSort.foldList v f ss = ss.map (KSort.fold v f) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [KSort.foldList, List.map_cons, ih]

section
variable {v : String → Bool} {f : String → List Bool → Bool}
  {V : String → Prop} {F : String → Nat → Prop}

mutual
  private theorem tree_iff (hv : ∀ n, v n = true ↔ V n)
      (hf : ∀ n bs, f n bs = true ↔ F n bs.length ∧ bs.all id = true) (s : KSort) :
      KSort.fold v f s = true ↔ SortTree V F s := by
    cases s with
    | var n =>
      rw [KSort.fold, hv]
      exact ⟨.var, fun h => by cases h with | var hn => exact hn⟩
    | app n ss =>
      rw [KSort.fold, hf, foldList_map, List.length_map, List.all_eq_true, List.forall_mem_map]
      change (F n ss.length ∧ ∀ t ∈ ss, KSort.fold v f t = true) ↔ _
      rw [trees_iff hv hf ss]
      constructor
      · exact fun h => .app h.1 h.2
      · intro h
        cases h with
        | app head children => exact ⟨head, children⟩

  private theorem trees_iff (hv : ∀ n, v n = true ↔ V n)
      (hf : ∀ n bs, f n bs = true ↔ F n bs.length ∧ bs.all id = true) (ss : List KSort) :
      (∀ t ∈ ss, KSort.fold v f t = true) ↔ ∀ t ∈ ss, SortTree V F t := by
    cases ss with
    | nil => simp
    | cons t ts =>
      rw [List.forall_mem_cons, List.forall_mem_cons, tree_iff hv hf t, trees_iff hv hf ts]
end

end

theorem paramsOK_iff (params : List String) (s : KSort) :
    paramsOK params s = true ↔ Parameters params s := by
  unfold paramsOK Parameters
  refine tree_iff ?_ ?_ s
  · intro n; exact List.contains_iff_mem
  · intro n bs; simp

variable {V : Context} {sig : Signature}

theorem sortExists_iff (pr : sig.Presents V) (n : String) :
    sig.sorts.contains n = true ↔ ∃ d, V (.sortDecl d) ∧ d.name = n := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact exists_congr (pr.sort n)

theorem symbolExists_iff (pr : sig.Presents V) (n : String) :
    sig.symbols.contains n = true ↔ ∃ d, Symbol V n d := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact exists_congr (pr.symbol n)

def checksNames (sig : Signature) : KSort → Bool :=
  KSort.fold (fun _ => true) (fun n xs => sig.sorts.contains n && xs.all id)

theorem checksNames_iff (pr : sig.Presents V) (s : KSort) :
    checksNames sig s = true ↔ SortNames V s := by
  unfold checksNames SortNames
  refine tree_iff ?_ ?_ s
  · intro n
    simp
  · intro n bs
    rw [Bool.and_eq_true, sortExists_iff pr]

theorem sortOK_iff (pr : sig.Presents V) (params : List String) (s : KSort) :
    sig.sortOK params s = true ↔ WellSorted V params s := by
  unfold Signature.sortOK WellSorted
  refine tree_iff ?_ ?_ s
  · intro n
    exact List.contains_iff_mem
  · intro n bs
    cases lookup : sig.sorts[n]? with
    | none =>
      constructor
      · intro h; contradiction
      · rintro ⟨⟨d, hs, name, _⟩, _⟩
        have h := (pr.sort n d).mpr ⟨hs, name⟩
        rw [lookup] at h
        contradiction
    | some d =>
      change (d.params.length == bs.length && bs.all id) = true ↔ _
      rw [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨arity, children⟩
        have source := (pr.sort n d).mp lookup
        exact ⟨⟨d, source.1, source.2, arity⟩, children⟩
      · rintro ⟨⟨e, hs, name, arity⟩, children⟩
        have eq := Option.some.inj (lookup.symm.trans ((pr.sort n e).mpr ⟨hs, name⟩))
        subst e
        exact ⟨arity, children⟩

end KoreLean.P1.Spec

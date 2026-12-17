import KoreLean.Validity

namespace KoreLean.P1

private def addNames (s : Std.HashSet String) (xs : List String) :=
  xs.foldl (fun acc n => acc.insert n) s

private theorem size_bound (s : Std.HashSet String) (xs : List String) :
    (addNames s xs).size ≤ s.size + xs.length := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (addNames (s.insert x) xs).size ≤ s.size + (xs.length + 1)
    rw [Nat.add_succ, ← Nat.succ_add]
    exact Nat.le_trans (ih _) (Nat.add_le_add_right Std.HashSet.size_insert_le _)

private theorem size_exact (s : Std.HashSet String) (xs : List String) :
    (addNames s xs).size = s.size + xs.length ↔
      xs.Nodup ∧ ∀ x ∈ xs, x ∉ s := by
  induction xs generalizing s with
  | nil => simp [addNames]
  | cons x xs ih =>
    change (addNames (s.insert x) xs).size = s.size + (xs.length + 1) ↔ _
    rw [List.nodup_cons, List.forall_mem_cons]
    constructor
    · intro eq
      have fresh : x ∉ s := by
        intro hx
        have bound := size_bound (s.insert x) xs
        rw [eq, Std.HashSet.size_insert, ite_eq_left hx, Nat.add_succ] at bound
        exact Nat.not_succ_le_self _ bound
      have rest := (ih (s.insert x)).mp (by
        rw [Std.HashSet.size_insert, ite_eq_right fresh, Nat.succ_add]; exact eq)
      refine ⟨⟨?_, rest.1⟩, fresh, ?_⟩
      · exact fun hx => rest.2 x hx Std.HashSet.mem_insert_self
      · exact fun y hy h => rest.2 y hy (Std.HashSet.mem_insert.mpr (.inr h))
    · rintro ⟨⟨away, nd⟩, new, rest⟩
      have fresh : ∀ y ∈ xs, y ∉ s.insert x := by
        intro y hy h
        cases Std.HashSet.mem_insert.mp h with
        | inl same => exact away ((eq_of_beq same).symm ▸ hy)
        | inr old => exact rest y hy old
      rw [(ih (s.insert x)).mpr ⟨nd, fresh⟩, Std.HashSet.size_insert, ite_eq_right new, Nat.succ_add, Nat.add_succ]

theorem unique_iff (xs : List String) : unique xs = true ↔ xs.Nodup := by
  change ((addNames ∅ xs).size == xs.length) = true ↔ _
  rw [beq_iff_eq]
  simpa using size_exact ∅ xs

/-- Module names are global. Sort, symbol and alias declarations share a
    second global namespace. Sort parameters are local to each sentence. -/
structure Distinct (d : Definition) : Prop where
  modules : (d.modules.map KModule.name).Nodup
  declarations : ((d.modules.flatMap KModule.sentences).filterMap Sentence.name?).Nodup
  parameters : ∀ m ∈ d.modules, ∀ s ∈ m.sentences, s.params.Nodup

theorem uniqueNames_iff (d : Definition) : uniqueNames d = true ↔ Distinct d := by
  simp only [uniqueNames, Bool.and_eq_true, List.all_eq_true, List.forall_mem_flatMap, unique_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.modules, h.declarations⟩, h.parameters⟩⟩

end KoreLean.P1

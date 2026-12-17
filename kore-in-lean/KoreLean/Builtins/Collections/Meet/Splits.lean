import KoreLean.Builtins.Collections.Meet.Solve

namespace KoreLean.Builtin.Collections.Meet

variable {α β : Type}

theorem parts_perm {xs a b : List α} (h : (a, b) ∈ parts xs) : (a ++ b).Perm xs := by
  induction xs generalizing a b with
  | nil =>
    simp only [parts, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact .refl _
  | cons x xs ih =>
    rw [parts, List.mem_flatMap] at h
    obtain ⟨pair, hp, hit⟩ := h
    have old := ih (a := pair.1) (b := pair.2) hp
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .cons x old
    · exact List.perm_middle.trans (.cons x old)

theorem parts_filter (f : α → Bool) (xs : List α) :
    (xs.filter f, xs.filter (fun x => !f x)) ∈ parts xs := by
  induction xs with
  | nil => simp [parts]
  | cons x xs ih =>
    rw [parts, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    cases test : f x <;> simp [test]

theorem cuts_append {xs a b : List α} (h : (a, b) ∈ cuts xs) : a ++ b = xs := by
  unfold cuts at h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact List.take_append_drop i xs

theorem cuts_mem (a b : List α) : (a, b) ∈ cuts (a ++ b) := by
  unfold cuts
  refine List.mem_map.mpr ⟨a.length, ?_, ?_⟩
  · rw [List.mem_range, List.length_append]
    omega
  · simp

theorem splits_perm {k : Kind} {xs a b : List α} (h : (a, b) ∈ splits k xs) :
    (a ++ b).Perm xs ∧ (k = .list → a ++ b = xs) := by
  unfold splits at h
  split at h
  next list => exact ⟨(cuts_append h) ▸ .refl _, fun _ => cuts_append h⟩
  next other => exact ⟨parts_perm h, fun list => False.elim (other list)⟩

private theorem filter_left {xs ys : List β} [DecidableEq β] (distinct : (xs ++ ys).Nodup) :
    (xs ++ ys).filter (fun e => decide (e ∈ xs)) = xs := by
  rw [List.filter_append]
  have first : xs.filter (fun e => decide (e ∈ xs)) = xs :=
    List.filter_eq_self.mpr fun e he => decide_eq_true he
  have second : ys.filter (fun e => decide (e ∈ xs)) = [] :=
    List.filter_eq_nil_iff.mpr fun e he yes =>
      (List.nodup_append.mp distinct).2.2 e (of_decide_eq_true yes) e he rfl
  rw [first, second, List.append_nil]

private theorem filter_right {xs ys : List β} [DecidableEq β] (distinct : (xs ++ ys).Nodup) :
    (xs ++ ys).filter (fun e => !decide (e ∈ xs)) = ys := by
  rw [List.filter_append]
  have first : xs.filter (fun e => !decide (e ∈ xs)) = [] :=
    List.filter_eq_nil_iff.mpr fun e he no => by simp [he] at no
  have second : ys.filter (fun e => !decide (e ∈ xs)) = ys :=
    List.filter_eq_self.mpr fun e he => by
      have out : e ∉ xs := fun hx => (List.nodup_append.mp distinct).2.2 e hx e he rfl
      simp [out]
  rw [first, second, List.nil_append]

/-- Every way to write the presented collection as a concatenation is
    one of the enumerated splits, up to the order inside each side. -/
theorem splits_cover (k : Kind) (v : α → β) (rows : List α) (xs ys : List β)
    (perm : (xs ++ ys).Perm (rows.map v)) (same : k = .list → xs ++ ys = rows.map v)
    (distinct : k ≠ .list → (rows.map v).Nodup) :
    ∃ pair ∈ splits k rows, (pair.1.map v).Perm xs ∧ (pair.2.map v).Perm ys ∧
      (k = .list → pair.1.map v = xs ∧ pair.2.map v = ys) := by
  classical
  unfold splits
  split
  next list =>
    have eq := same list
    refine ⟨(rows.take xs.length, rows.drop xs.length), ?_, ?_⟩
    · unfold cuts
      refine List.mem_map.mpr ⟨xs.length, ?_, rfl⟩
      have len := congrArg List.length eq
      rw [List.length_append, List.length_map] at len
      rw [List.mem_range]
      omega
    · have left : (rows.take xs.length).map v = xs := by
        rw [List.map_take, ← eq, List.take_left']
        rfl
      have right : (rows.drop xs.length).map v = ys := by
        rw [List.map_drop, ← eq, List.drop_left']
        rfl
      exact ⟨left.symm ▸ .refl _, right.symm ▸ .refl _, fun _ => ⟨left, right⟩⟩
  next other =>
    have nodup : (xs ++ ys).Nodup := perm.nodup_iff.mpr (distinct other)
    let f : α → Bool := fun e => decide (v e ∈ xs)
    refine ⟨_, parts_filter f rows, ?_, ?_, fun list => False.elim (other list)⟩
    · have eq : (rows.filter f).map v = (rows.map v).filter (fun e => decide (e ∈ xs)) := by
        rw [List.filter_map]
        rfl
      rw [eq]
      have moved := (perm.filter (fun e => decide (e ∈ xs))).symm
      rw [filter_left nodup] at moved
      exact moved
    · have eq : (rows.filter (fun e => !f e)).map v =
          (rows.map v).filter (fun e => !decide (e ∈ xs)) := by
        rw [List.filter_map]
        rfl
      rw [eq]
      have moved := (perm.filter (fun e => !decide (e ∈ xs))).symm
      rw [filter_right nodup] at moved
      exact moved

end KoreLean.Builtin.Collections.Meet

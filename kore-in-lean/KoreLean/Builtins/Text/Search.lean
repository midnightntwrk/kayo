import KoreLean.Builtins.Text.Tokens

namespace KoreLean.Builtin.Text

/-- The empty needle occurs at the end as well (t185, t245).
    Positions count scalar values, including non-ASCII ones (t713). -/
def Occurs (xs needle : List Char) (i : Nat) : Prop :=
  i ≤ xs.length ∧ List.IsPrefix needle (xs.drop i)

def First (xs needle : List Char) : Option Nat → Prop
  | none => ∀ i, ¬ Occurs xs needle i
  | some k => Occurs xs needle k ∧ ∀ i, i < k → ¬ Occurs xs needle i

def scan (needle : List Char) : List Char → Option Nat
  | [] => if needle = [] then some 0 else none
  | c :: xs =>
    if needle.isPrefixOf (c :: xs) then some 0
    else (scan needle xs).map Nat.succ

theorem occurs_zero {xs t : List Char} :
    Occurs xs t 0 ↔ List.IsPrefix t xs := by simp [Occurs]

theorem occurs_succ {xs t : List Char} {c : Char} {i : Nat} :
    Occurs (c :: xs) t (i+1) ↔ Occurs xs t i := by simp [Occurs]

theorem scan_sound (xs t : List Char) : First xs t (scan t xs) := by
  induction xs with
  | nil =>
    rw [scan]
    split
    next empty => simp [First,Occurs,empty]
    next nonempty =>
      intro i h
      obtain ⟨tail, eq⟩ := h.2
      have nil : t ++ tail = [] := eq.trans List.drop_nil
      exact nonempty (List.append_eq_nil_iff.mp nil).1
  | cons c xs ih =>
    rw [scan]
    split
    next hit =>
      exact ⟨occurs_zero.mpr (List.isPrefixOf_iff_prefix.mp hit), fun i lt =>
        False.elim (Nat.not_lt_zero i lt)⟩
    next miss =>
      have zero : ¬ Occurs (c :: xs) t 0 :=
        fun h => miss (List.isPrefixOf_iff_prefix.mpr (occurs_zero.mp h))
      cases answer : scan t xs with
      | none =>
        rw [answer] at ih
        intro i
        cases i with
        | zero => exact zero
        | succ i => exact fun h => ih i (occurs_succ.mp h)
      | some k =>
        rw [answer] at ih
        refine ⟨occurs_succ.mpr ih.1, ?_⟩
        intro i earlier
        cases i with
        | zero => exact zero
        | succ i => exact fun h => ih.2 i (Nat.lt_of_succ_lt_succ earlier) (occurs_succ.mp h)

/-- t172 and t184. A negative start admits every position. A start
    strictly past the end admits none, even with an empty needle. -/
def Find (s t : String) (i result : Int) : Prop :=
  if i.toNat ≤ s.toList.length then
    let xs := s.toList.drop i.toNat
    (result = -1 ∧ ∀ j, ¬ Occurs xs t.toList j) ∨
    (∃ j, First xs t.toList (some j) ∧ result = Int.ofNat (i.toNat + j))
  else result = -1

def find (s t : String) (i : Int) : Int :=
  if i.toNat ≤ s.toList.length then
    match scan t.toList (s.toList.drop i.toNat) with
    | none => -1
    | some j => Int.ofNat (i.toNat + j)
  else -1

theorem find_sound (s t : String) (i : Int) : Find s t i (find s t i) := by
  unfold Find find
  by_cases inside : i.toNat ≤ s.toList.length
  · simp only [ite_eq_left inside]
    have first := scan_sound (s.toList.drop i.toNat) t.toList
    cases result : scan t.toList (s.toList.drop i.toNat) with
    | none =>
      rw [result] at first
      exact Or.inl ⟨rfl,first⟩
    | some j =>
      rw [result] at first
      exact Or.inr ⟨j,first,rfl⟩
  · simp only [ite_eq_right inside]

end KoreLean.Builtin.Text

import KoreLean.Validity

namespace KoreLean.P1

/-- Imports form a prefix. Each import resolves against previously declared modules. -/
inductive Block (seen : List String) : Bool → List Sentence → Prop where
  | nil {past} : Block seen past []
  | use {n a ss} : n ∈ seen → Block seen false ss →
      Block seen false (.imports n a :: ss)
  | body {s : Sentence} {ss past} : (∀ n a, s ≠ .imports n a) → Block seen true ss →
      Block seen past (s :: ss)

inductive InOrder : List String → List KModule → Prop where
  | nil {seen} : InOrder seen []
  | cons {seen} {m : KModule} {ms} : Block seen false m.sentences → InOrder (m.name :: seen) ms →
      InOrder seen (m :: ms)

theorem ordered_iff (seen : List String) (past : Bool) (ss : List Sentence) :
    ordered seen past ss = true ↔ Block seen past ss := by
  constructor
  · induction ss generalizing past with
    | nil => exact fun _ => .nil
    | cons s ss ih =>
      intro h
      cases s with
      | imports n a =>
        rw [ordered, Bool.and_eq_true, Bool.and_eq_true] at h
        have first : past = false := by simpa using h.1.1
        subst past
        exact .use (List.contains_iff_mem.mp h.1.2) (ih false h.2)
      | _ => exact .body (by intro n a eq; cases eq) (ih true h)
  · intro h
    induction h with
    | nil => rfl
    | use found _ ih => simp [ordered, found, ih]
    | @body s ss past no _ ih =>
      cases s with
      | imports n a => exact False.elim (no n a rfl)
      | _ => exact ih

theorem importsOK_iff (seen : List String) (ms : List KModule) :
    importsOK seen ms = true ↔ InOrder seen ms := by
  constructor
  · induction ms generalizing seen with
    | nil => exact fun _ => .nil
    | cons m ms ih =>
      intro h
      rw [importsOK, Bool.and_eq_true, ordered_iff] at h
      exact .cons h.1 (ih _ h.2)
  · intro h
    induction h with
    | nil => rfl
    | cons block _ ih =>
      rw [importsOK, Bool.and_eq_true, ordered_iff]
      exact ⟨block, ih⟩

theorem Block.earlier {seen : List String} {past : Bool} {ss : List Sentence}
    (h : Block seen past ss) {n : String} {a : Attrs} (mem : Sentence.imports n a ∈ ss) :
    n ∈ seen := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil mem)
  | use found _ ih =>
    cases List.mem_cons.mp mem with
    | inl eq => cases eq; exact found
    | inr rest => exact ih rest
  | body no _ ih =>
    cases List.mem_cons.mp mem with
    | inl eq => exact False.elim (no n a eq.symm)
    | inr rest => exact ih rest

end KoreLean.P1

import KoreLean.Proofs.Answers

/-! A finite pool closed under successful expansion bounds the number of
    visits, including duplicates and back edges. Hash collisions are harmless
    because the visited bucket retains all previous entries. -/

namespace KoreLean.Exec

theorem edgeCount_erase (step : Stepper) {p : Pat} {ps : List Pat} (hp : p ∈ ps) :
    edgeCount step ps = fanout step p + edgeCount step (ps.erase p) := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q qs ih =>
    by_cases same : q = p
    · subst q
      rw [List.erase_cons_head, edgeCount]
    · have ne : ¬ (q == p) = true := fun h => same (eq_of_beq h)
      have tail : p ∈ qs := (List.mem_cons.mp hp).resolve_left (Ne.symm same)
      rw [List.erase_cons_tail ne, edgeCount, edgeCount, ih tail]
      exact Nat.add_left_comm _ _ _

namespace FiniteSearch

/-- Every pool member is either still counted in the budget or already
    visited. The alternatives can overlap when the pool has duplicates. -/
structure Bound (pool : List Pat) (w : Work) (left : List Pat) : Prop where
  pending : ∀ p ∈ w.todo, p ∈ pool
  history : ∀ r ∈ w.log, r.source ∈ pool
  accounted : ∀ p ∈ pool, p ∈ left ∨ p ∈ w.seen.getD (fingerprint p) []

variable {pool left : List Pat} {w : Work} {p : Pat} {ps : List Pat}

theorem Bound.skip (inv : Bound pool w left) (todo : w.todo = p :: ps) :
    Bound pool {w with todo := ps} left :=
  ⟨fun q hq => inv.pending q (by rw [todo]; exact .tail _ hq), inv.history, inv.accounted⟩

theorem Bound.record (inv : Bound pool w left) (todo : w.todo = p :: ps)
    {e : Expansion} (inside : ∀ q ∈ e.successors, q ∈ pool) :
    Bound pool (w.record p ps e) (left.erase p) := by
  constructor
  · intro q hq
    change q ∈ e.successors ++ ps at hq
    cases List.mem_append.mp hq with
    | inl h => exact inside q h
    | inr h => exact inv.pending q (by rw [todo]; exact .tail _ h)
  · intro r hr
    change r ∈ Row.mk p e :: w.log at hr
    cases List.mem_cons.mp hr with
    | inl h =>
      subst r
      exact inv.pending p (by rw [todo]; exact .head _)
    | inr h => exact inv.history r h
  · intro q hq
    by_cases eq : q = p
    · subst q
      right
      simp only [Work.record, Std.HashMap.getD_insert_self]
      exact .head _
    · cases inv.accounted q hq with
      | inl h => exact .inl ((List.mem_erase_of_ne eq).mpr h)
      | inr h =>
        right
        simp only [Work.record, Std.HashMap.getD_insert]
        by_cases same : (fingerprint p == fingerprint q) = true
        · rw [ite_eq_left same, eq_of_beq same]
          exact .tail _ h
        · rw [ite_eq_right same]
          exact h

/-- Each visit consumes one pending item. A fresh visit also replaces
    the edge count of that source by exactly the new pending items. -/
theorem run {step : Stepper}
    (closed : ∀ p ∈ pool, ∃ e, step p = .ok e ∧ ∀ q ∈ e.successors, q ∈ pool)
    (n : Nat) :
    ∀ (w : Work) (left : List Pat), Bound pool w left →
      n = edgeCount step left + w.todo.length + 1 →
      ∃ rows, search step w n = some (.ok rows) ∧ ∀ r ∈ rows, r.source ∈ pool := by
  induction n with
  | zero =>
    intro w left _ budget
    exact False.elim (Nat.zero_ne_add_one _ budget)
  | succ n ih =>
    intro w left inv budget
    cases todo : w.todo with
    | nil =>
      refine ⟨w.log.reverse, ?_, ?_⟩
      · simp [search, advance, todo]
      · exact fun r hr => inv.history r (List.mem_reverse.mp hr)
    | cons p ps =>
      rw [todo, List.length_cons] at budget
      have less : n = edgeCount step left + ps.length + 1 := Nat.succ.inj budget
      by_cases hit : (w.seen.getD (fingerprint p) []).contains p = true
      · have tick : advance step w = .progress {w with todo := ps} := by
          simp only [advance, todo, ite_eq_left hit]
        rw [search, tick]
        exact ih _ left (inv.skip todo) less
      · have hp : p ∈ pool := inv.pending p (by rw [todo]; exact .head _)
        obtain ⟨e, ran, inside⟩ := closed p hp
        have unpaid : p ∈ left := (inv.accounted p hp).resolve_right
          (fun mem => hit (List.contains_iff_mem.mpr mem))
        have size : fanout step p = e.successors.length := by rw [fanout, ran]
        have remaining : n = edgeCount step (left.erase p) + (w.record p ps e).todo.length + 1 := by
          change n = edgeCount step (left.erase p) + (e.successors ++ ps).length + 1
          rw [List.length_append, less, edgeCount_erase step unpaid, size,
            Nat.add_comm e.successors.length (edgeCount step (left.erase p)),
            Nat.add_assoc (edgeCount step (left.erase p)) e.successors.length ps.length]
        have tick : advance step w = .progress (w.record p ps e) := by
          simp only [advance, todo, ite_eq_right hit, ran]
        rw [search, tick]
        exact ih _ _ (inv.record todo inside) remaining

end FiniteSearch

variable {step : Stepper} {root : Pat} {pool : List Pat}

/-- One initial visit, one visit for every emitted edge, and one empty
    worklist check suffice. Unreachable or duplicate pool entries only
    overestimate the required budget. -/
theorem finite_search (start : root ∈ pool)
    (closed : ∀ p ∈ pool, ∃ e, step p = .ok e ∧ ∀ q ∈ e.successors, q ∈ pool) :
    ∃ rows, explore step root (edgeCount step pool + 2) = some (.ok rows) ∧
      ∀ r ∈ rows, r.source ∈ pool := by
  have init : FiniteSearch.Bound pool {todo := [root]} pool := by
    constructor
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact start
    · intro r hr
      exact False.elim (List.not_mem_nil hr)
    · exact fun _ h => .inl h
  exact FiniteSearch.run closed (edgeCount step pool + 2) _ pool init rfl

theorem finite_execution (start : root ∈ pool)
    (closed : ∀ p ∈ pool, ∃ e, step p = .ok e ∧ ∀ q ∈ e.successors, q ∈ pool) :
    ∃ rows, Execution step {todo := [root]} (.ok rows) ∧
      ∀ r ∈ rows, r.source ∈ pool := by
  obtain ⟨rows, ran, sources⟩ := finite_search start closed
  exact ⟨rows, search_iff.mp ⟨edgeCount step pool + 2, ran⟩, sources⟩

end KoreLean.Exec

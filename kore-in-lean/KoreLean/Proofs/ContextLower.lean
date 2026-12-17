import KoreLean.Interpreter.Facts

namespace KoreLean.Exec.Context

variable {α : Type} [BEq α] [LawfulBEq α]

namespace Lower

private def visit (seen : List α) (e : α × α) :=
  if seen.contains e.2 && !seen.contains e.1 then e.1 :: seen else seen

private def scan (es : List (α × α)) (seen : List α) := es.foldl visit seen

private def run (es ticks : List (α × α)) (seen : List α) :=
  ticks.foldl (fun acc _ => scan es acc) seen

private structure Good (es : List (α × α)) (s : α) (seen : List α) : Prop where
  unique : seen.Nodup
  root : s ∈ seen
  reach : ∀ a ∈ seen, Path (fun x y => (x,y) ∈ es) a s

variable {es : List (α × α)} {s : α} {seen : List α}

private theorem Good.visit (ok : Good es s seen) {e : α × α} (edge : e ∈ es) :
    Good es s (visit seen e) := by
  unfold Lower.visit
  split
  · rename_i add
    obtain ⟨dest, fresh⟩ := Bool.and_eq_true_iff.mp add
    have notSeen : e.1 ∉ seen := by
      intro h
      rw [List.contains_iff_mem.mpr h] at fresh
      contradiction
    refine ⟨List.nodup_cons.mpr ⟨notSeen, ok.unique⟩, .tail _ ok.root, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with eq | mem
    · subst a
      exact .cons edge (ok.reach e.2 (List.contains_iff_mem.mp dest))
    · exact ok.reach a mem
  · exact ok

private theorem Good.scan (ok : Good es s seen) {todo : List (α × α)} (sub : ∀ e ∈ todo, e ∈ es) :
    Good es s (scan todo seen) := by
  induction todo generalizing seen with
  | nil => exact ok
  | cons e todo ih =>
    exact ih (seen := Lower.visit seen e) (ok.visit (sub e (.head _))) (fun a h => sub a (.tail e h))

private theorem Good.run (ok : Good es s seen) (ticks : List (α × α)) :
    Good es s (run es ticks seen) := by
  induction ticks generalizing seen with
  | nil => exact ok
  | cons _ _ ih => exact ih (seen := Lower.scan es seen) (ok.scan (todo := es) (fun _ h => h))

private theorem Good.bound {α : Type} {es : List (α × α)} {s : α} {seen : List α}
    (ok : Good es s seen) : seen.length ≤ es.length + 1 := by
  have sub : seen ⊆ s :: es.map Prod.fst := by
    intro a ha
    cases ok.reach a ha with
    | refl => exact .head _
    | cons edge _ => exact .tail _ (List.mem_map.mpr ⟨_, edge, rfl⟩)
  simpa only [List.length_cons, List.length_map] using ok.unique.length_le_of_subset sub

private def Closed (es : List (α × α)) (seen : List α) :=
  ∀ e ∈ es, e.2 ∈ seen → e.1 ∈ seen

/-- A pass either leaves a closed set untouched or adds at least one name. -/
private theorem progress (es : List (α × α)) (seen : List α) :
    (scan es seen = seen ∧ Closed es seen) ∨ seen.length < (scan es seen).length := by
  induction es generalizing seen with
  | nil => exact .inl ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons e es ih =>
    change (scan es (visit seen e) = seen ∧ _) ∨ seen.length < (scan es (visit seen e)).length
    unfold visit
    split
    · right
      rcases ih (e.1 :: seen) with ⟨same, _⟩ | more
      · rw [same]; exact Nat.lt_succ_self _
      · exact Nat.lt_trans (Nat.lt_succ_self _) more
    · rename_i skipped
      rcases ih seen with ⟨same, rest⟩ | more
      · refine .inl ⟨same, ?_⟩
        intro a ha target
        rcases List.mem_cons.mp ha with eq | mem
        · subst a
          by_cases present : e.1 ∈ seen
          · exact present
          · have disabled := List.contains_iff_mem.mpr target
            have absent : seen.contains e.1 = false :=
              Bool.eq_false_iff.mpr (fun h => present (List.contains_iff_mem.mp h))
            exact False.elim (skipped (by rw [disabled, absent] <;> rfl))
        · exact rest a mem target
      · exact .inr more

private theorem fixed_run {α : Type} [BEq α] {es : List (α × α)} {seen : List α}
    (fixed : scan es seen = seen) (ticks : List (α × α)) :
    run es ticks seen = seen := by
  induction ticks with
  | nil => rfl
  | cons _ ticks ih =>
    change run es ticks (scan es seen) = seen
    rw [fixed, ih]

private theorem saturate_eq (es ticks : List (α × α)) (seen : List α) :
    saturate (scan es) seen ticks = run es ticks seen := by
  induction ticks generalizing seen with
  | nil => rfl
  | cons e ticks ih =>
    rw [saturate]
    dsimp only
    split
    next h => exact (fixed_run (beq_iff_eq.mp h) (e :: ticks)).symm
    next => exact ih _

private theorem growing (es ticks : List (α × α)) (seen : List α)
    (more : scan es (run es ticks seen) ≠ run es ticks seen) :
    seen.length + ticks.length ≤ (run es ticks seen).length := by
  induction ticks generalizing seen with
  | nil => exact Nat.le_refl _
  | cons e ticks ih =>
    have first : seen.length < (scan es seen).length := by
      rcases progress es seen with ⟨fixed, _⟩ | grew
      · rw [fixed_run fixed (e :: ticks)] at more
        exact False.elim (more fixed)
      · exact grew
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm seen.length ticks.length 1]
    exact Nat.le_trans (Nat.add_le_add_right first _) (ih (scan es seen) more)

private theorem result (es : List (α × α)) (s : α) :
    Good es s (lower es s) ∧ Closed es (lower es s) := by
  have eq : lower es s = run es es [s] := saturate_eq es es [s]
  rw [eq]
  let initial : Good es s [s] :=
    ⟨by simp, .head _, fun a h => by rw [List.mem_singleton.mp h]; exact .refl _⟩
  have ok : Good es s (run es es [s]) := initial.run es
  refine ⟨ok, ?_⟩
  rcases progress es (run es es [s]) with ⟨_, closed⟩ | more
  · exact closed
  · have different : scan es (run es es [s]) ≠ run es es [s] := by
      intro same
      rw [same] at more
      exact Nat.lt_irrefl _ more
    have big : es.length + 1 ≤ (run es es [s]).length := by
      rw [Nat.add_comm]
      exact growing es es [s] different
    have bound := (ok.scan (todo := es) (fun _ h => h)).bound
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans bound big) more)

private theorem enters {α : Type} {es : List (α × α)} {seen : List α} {a b : α}
    (closed : Closed es seen)
    (path : Path (fun x y => (x,y) ∈ es) a b) (last : b ∈ seen) : a ∈ seen := by
  induction path with
  | refl => exact last
  | cons edge _ ih => exact closed _ edge (ih last)

end Lower

/-- Reverse saturation is exact even for duplicate edges and cycles.
    The target is the sole potential element outside the source list. -/
theorem mem_lower_iff {edges : List (α × α)} {s t : α} :
    t ∈ lower edges s ↔ Path (fun x y => (x,y) ∈ edges) t s := by
  obtain ⟨good, closed⟩ := Lower.result edges s
  exact ⟨good.reach t, fun path => Lower.enters closed path good.root⟩

theorem lower_nodup (edges : List (α × α)) (s : α) : (lower edges s).Nodup :=
  (Lower.result edges s).1.unique

end KoreLean.Exec.Context

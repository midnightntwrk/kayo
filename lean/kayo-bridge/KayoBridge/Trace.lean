import KayoBridge.Machine
import KayoBridge.Model

namespace KayoBridge.Trace
open KoreLean KoreLean.Bridge

variable {n : Nat}

def next (i : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if h : i.val < n then some ⟨i.val + 1, by omega⟩ else none

def chart (root : String) (n : Nat) : Chart (Fin (n + 1)) where
  root := root
  states := List.finRange (n + 1)
  complete := List.mem_finRange
  label := fun i => ("LblTrace" ++ root) ++ i.val.repr
  distinct := fun {_ _} h => Fin.ext (Nat.repr_injective ((String.append_right_inj ("LblTrace" ++ root)).mp h))
  start := 0
  next := next

variable {root : String} {i j : Fin (n + 1)}

theorem edge (h : (chart root n).view.step i j) :
    ∃ k : Fin n, i = k.castSucc ∧ j = k.succ := by
  change next i = some j at h
  unfold next at h
  split at h
  · next lt => exact ⟨⟨i, lt⟩, rfl, (Option.some.inj h).symm⟩
  · contradiction

theorem preserved {α : Type} {R : α → α → Prop} {I : α → Prop}
    (read : Fin (n + 1) → α) (steps : ∀ k : Fin n, R (read k.castSucc) (read k.succ))
    (pres : KayoSpec.Preserved R I) :
    KayoSpec.Preserved (chart root n).view.step (I ∘ read) := by
  intro a b h
  obtain ⟨k, rfl, rfl⟩ := edge h
  exact pres (steps k)

theorem duration (root : String) (n t : Nat) :
    Duration Model.standard (chart root n).request t ↔ t = n := by
  let m := chart root n
  let rank := fun k : Fin (n + 1) => n - k.val
  have unit : ∀ a b, m.view.step a b → rank a = rank b + 1 := by
    intro a b h
    obtain ⟨k, rfl, rfl⟩ := edge h
    simp only [rank, Fin.val_castSucc, Fin.val_succ]
    omega
  have advance (a : Fin (n + 1)) (lt : a.val < n) : ∃ b, m.view.step a b :=
    ⟨⟨a.val + 1, by omega⟩, show next a = _ from dite_eq_left lt⟩
  have stop : ∀ a, KayoSpec.Terminal m.view.step a → rank a = 0 := by
    intro a h
    by_cases lt : a.val < n
    · obtain ⟨b, e⟩ := advance a lt
      exact False.elim (h e)
    · exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt lt)
  have progress : KayoSpec.Progress m.view.step (fun _ => True) (KayoSpec.Terminal m.view.step) := by
    intro a _
    by_cases lt : a.val < n
    · exact .inr (advance a lt)
    · left
      intro b h
      obtain ⟨k, rfl, _⟩ := edge h
      exact lt k.isLt
  exact transfer_termination_duration m.checked.client m.checked.hasStart rank unit stop
    (finish_of_progress (rank := rank) (by intro a b h; rw [unit a b h]; exact Nat.lt_succ_self _) progress
      (fun _ _ _ _ => trivial) trivial) t

end KayoBridge.Trace

module

public section
namespace KayoPrelude.Tests.HiddenSubject

def hiddenLen {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: ys => hiddenLen ys + 1

@[expose] def exposedLen {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: ys => exposedLen ys + 1

theorem hiddenLen_pair {α : Type} (a b : α) : hiddenLen [a, b] = 2 := by simp [hiddenLen]

end KayoPrelude.Tests.HiddenSubject

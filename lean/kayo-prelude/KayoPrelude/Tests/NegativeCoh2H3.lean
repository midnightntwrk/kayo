module

public import KayoPrelude.Tests.HiddenSubject

namespace KayoPrelude.Tests.NegativeCoh2H3

open KayoPrelude.Tests.HiddenSubject

example : exposedLen [1, 2] = 2 := by decide +kernel

example : hiddenLen [1, 2] = 2 := hiddenLen_pair 1 2

/--
error: Tactic `decide` failed to reduce
  @decide (hiddenLen [1, 2] = 2) (instDecidableEqNat (hiddenLen [1, 2]) 2)
to `true` or `false`.

Reduction got stuck at
  (hiddenLen [1, 2]).beq 2
-/
#guard_msgs in
example : hiddenLen [1, 2] = 2 := by decide +kernel

/--
error: Tactic `decide` failed to reduce
  @decide (hiddenLen [1, 2] = 2) (instDecidableEqNat (hiddenLen [1, 2]) 2)
to `true` or `false`.

After unfolding the instances `instDecidableEqNat` and `Nat.decEq`, reduction got stuck at
  (hiddenLen [1, 2]).beq 2
-/
#guard_msgs in
example : hiddenLen [1, 2] = 2 := by decide

/--
error: Type mismatch
  rfl
has type
  ?m.12 = ?m.12
but is expected to have type
  hiddenLen [1, 2] = 2

Note: The following definitions were not unfolded because their definition is not exposed:
  hiddenLen ↦ 6
-/
#guard_msgs in
example : hiddenLen [1, 2] = 2 := rfl

end KayoPrelude.Tests.NegativeCoh2H3

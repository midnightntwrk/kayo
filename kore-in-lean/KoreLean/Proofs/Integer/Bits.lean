import KoreLean.Builtins.Arithmetic

namespace KoreLean.Builtin.Arithmetic

private theorem signs_differ (x y : Nat)
    (same : ∀ k, bit (.ofNat x) k = bit (.negSucc y) k) : False := by
  have bound : x + y < 2 ^ (x + y) := Nat.lt_two_pow_self
  have left := Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_right x y) bound)
  have right := Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_left y x) bound)
  have diff := same (x + y)
  rw [bit,bit,left,right] at diff
  exact Bool.false_ne_true diff

/-- Equality of all two's-complement bits determines the unbounded
    integer. Comparing any fixed finite prefix would be insufficient. -/
theorem bit_ext {x y : Int} (same : ∀ k, bit x k = bit y k) : x = y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_testBit_eq same)
    | negSucc n => exact False.elim (signs_differ m n same)
  | negSucc m =>
    cases y with
    | ofNat n => exact False.elim (signs_differ n m (fun k => (same k).symm))
    | negSucc n =>
      exact congrArg Int.negSucc (Nat.eq_of_testBit_eq (fun k => Bool.not_inj (same k)))

theorem Bits.unique {op : Bits} {c : Choice} {u : pair.Args} {result : Option Int}
    (graph : op.rule.graph c u result) : result = some (op.eval u.1 u.2.1) := by
  obtain ⟨v,out,bits⟩ := graph
  have same : v = op.eval u.1 u.2.1 :=
    bit_ext fun k => (bits k).trans (op.correct _ _ k).symm
  exact out.trans (congrArg some same)

theorem invert_unique {c : Choice} {u : unary.Args} {result : Option Int}
    (graph : invert.graph c u result) : result = some (~~~(u.1 : Int)) := by
  obtain ⟨v,out,bits⟩ := graph
  have same : v = ~~~(u.1 : Int) :=
    bit_ext fun k => (bits k).trans (invert_correct _ k).symm
  exact out.trans (congrArg some same)

end KoreLean.Builtin.Arithmetic

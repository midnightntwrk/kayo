import KoreLean.Builtins.MInt.Tokens

namespace KoreLean.Builtin.MInt

variable {w : Nat}

/-- t561. Square at most once per significant exponent bit, reducing
    after each multiplication. The proof uses the ordinary natural
    power, which can have exponentially many bits. -/
def squarePower (x : BitVec w) : Nat → Nat → BitVec w
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1 else
    let y := squarePower x fuel (n / 2)
    if n % 2 = 0 then y * y else y * y * x

theorem squarePower_eq (x : BitVec w) (fuel n : Nat) (bound : n < 2 ^ fuel) :
    squarePower x fuel n = x ^ n := by
  induction fuel generalizing n with
  | zero =>
    have eq : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    subst n
    rfl
  | succ fuel ih =>
    rw [squarePower]
    split
    next zero => subst n; rfl
    next =>
      rw [Nat.pow_succ] at bound
      have half := ih (n / 2) ((Nat.div_lt_iff_lt_mul (show 0 < 2 by decide)).mpr bound)
      have decomp := Nat.div_add_mod n 2
      rw [Nat.two_mul] at decomp
      rw [half]
      split
      next even =>
        rw [even, Nat.add_zero] at decomp
        rw [← BitVec.pow_add, decomp]
      next odd =>
        change x ^ (n / 2) * x ^ (n / 2) * x = x ^ n
        rw [(Nat.mod_two_eq_zero_or_one n).resolve_left odd] at decomp
        rw [← BitVec.pow_add, ← BitVec.pow_succ, decomp]

theorem squarePower_mod (x y : BitVec w) :
    (squarePower x w y.toNat).toNat = x.toNat ^ y.toNat % 2 ^ w := by
  rw [squarePower_eq x w y.toNat y.isLt]
  suffices ∀ n : Nat, (x ^ n).toNat = x.toNat ^ n % 2 ^ w from this _
  intro n
  induction n with
  | zero =>
    rw [BitVec.pow_zero, Nat.pow_zero]
    exact BitVec.toNat_ofNat 1 w
  | succ n ih =>
    rw [BitVec.pow_succ, BitVec.toNat_mul, ih, Nat.mod_mul_mod, Nat.pow_succ]

end KoreLean.Builtin.MInt

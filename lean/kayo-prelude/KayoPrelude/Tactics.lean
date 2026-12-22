module

public import KayoPrelude.Refine

public section
namespace KayoPrelude

namespace BV0

theorem two_pow_pos (w : Nat) : 0 < 2 ^ w := Nat.two_pow_pos w

theorem mod_lt (n w : Nat) : n % 2 ^ w < 2 ^ w := Nat.mod_lt n (Nat.two_pow_pos w)

theorem toNat_lt {w : Nat} (x : BitVec w) : x.toNat < 2 ^ w := x.isLt

theorem toNat_mod {w : Nat} (x : BitVec w) : x.toNat % 2 ^ w = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

theorem eq_of_toNat {w : Nat} {x y : BitVec w} (h : x.toNat = y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq h

theorem toNat_ofNat (w n : Nat) : (BitVec.ofNat w n).toNat = n % 2 ^ w := BitVec.toNat_ofNat n w

theorem toNat_add {w : Nat} (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

theorem toNat_mul {w : Nat} (x y : BitVec w) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w :=
  BitVec.toNat_mul x y

end BV0

namespace BV1

theorem add_comm {w : Nat} (x y : BitVec w) : x + y = y + x := BitVec.add_comm x y

theorem add_assoc {w : Nat} (x y z : BitVec w) : x + y + z = x + (y + z) :=
  BitVec.add_assoc x y z

theorem add_zero {w : Nat} (x : BitVec w) : x + 0#w = x := BitVec.add_zero x

theorem zero_add {w : Nat} (x : BitVec w) : 0#w + x = x := BitVec.zero_add x

theorem mul_comm {w : Nat} (x y : BitVec w) : x * y = y * x := BitVec.mul_comm x y

theorem mul_assoc {w : Nat} (x y z : BitVec w) : x * y * z = x * (y * z) :=
  BitVec.mul_assoc x y z

theorem mul_one {w : Nat} (x : BitVec w) : x * 1#w = x := BitVec.mul_one x

theorem one_mul {w : Nat} (x : BitVec w) : 1#w * x = x := BitVec.one_mul x

theorem mul_zero {w : Nat} (x : BitVec w) : x * 0#w = 0#w := BitVec.mul_zero

theorem zero_mul {w : Nat} (x : BitVec w) : 0#w * x = 0#w := BitVec.zero_mul

theorem mul_add {w : Nat} (x y z : BitVec w) : x * (y + z) = x * y + x * z := BitVec.mul_add

theorem add_mul {w : Nat} (x y z : BitVec w) : (x + y) * z = x * z + y * z := BitVec.add_mul

theorem sub_self {w : Nat} (x : BitVec w) : x - x = 0#w := BitVec.sub_self x

theorem add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := BitVec.add_sub_cancel x y

end BV1

namespace BV2

theorem le_iff {w : Nat} (x y : BitVec w) : x ≤ y ↔ x.toNat ≤ y.toNat := BitVec.le_def

theorem lt_iff {w : Nat} (x y : BitVec w) : x < y ↔ x.toNat < y.toNat := BitVec.lt_def

theorem toNat_add_of_lt {w : Nat} {x y : BitVec w} (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem toNat_mul_of_lt {w : Nat} {x y : BitVec w} (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le {w : Nat} {x y : BitVec w} (h : y ≤ x) :
    (x - y).toNat = x.toNat - y.toNat := BitVec.toNat_sub_of_le h

theorem add_le_of_no_overflow {w : Nat} {x y : BitVec w} (h : x.toNat + y.toNat < 2 ^ w) :
    x ≤ x + y := by
  rw [BitVec.le_def, toNat_add_of_lt h]
  exact Nat.le_add_right _ _

end BV2

namespace Tactics

scoped macro "kayo_bv0" : tactic =>
  `(tactic| first
    | omega
    | exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | exact BitVec.isLt _
    | (simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.lt_def,
        BitVec.le_def] at *
       first | omega | exact Nat.mod_lt _ (Nat.two_pow_pos _)))

scoped macro "kayo_bv1" : tactic =>
  `(tactic| first
    | rfl
    | ac_rfl
    | grind)

scoped macro "kayo_bv2" : tactic =>
  `(tactic| first
    | kayo_bv1
    | kayo_bv0
    | bv_omega
    | (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.add_mod,
         Nat.mul_mod, Nat.mod_mod]))

scoped macro "kayo_refine" : tactic =>
  `(tactic| first
    | assumption
    | exact Refines.refl (by assumption)
    | exact Refines.trans (by assumption) (by assumption)
    | exact Refines.absorbUB (by assumption) _
    | exact Refines.absorbUB_mono (by assumption) (by assumption)
    | exact Refines.ofSim (by assumption) (by assumption) (by assumption)
    | exact Refines.ofSim (by assumption) (fun _ h => h) (by assumption))

end Tactics

end KayoPrelude

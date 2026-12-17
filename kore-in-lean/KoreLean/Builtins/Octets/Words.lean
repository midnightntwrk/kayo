import KoreLean.Builtins.Bytes
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.Pow

namespace KoreLean.Builtin.Octets

inductive Order where
  | little | big

inductive Sign where
  | unsigned | signed

def Order.arrange (order : Order) (xs : List UInt8) : List UInt8 :=
  match order with
  | .little => xs
  | .big => xs.reverse

theorem Order.involutive (order : Order) (xs : List UInt8) :
    order.arrange (order.arrange xs) = xs := by
  cases order <;> simp [arrange]

/-- Value of the radix-256 polynomial with least significant digit first. -/
def unsigned : List UInt8 → Int
  | [] => 0
  | b :: bs => Int.ofNat b.toNat + 256 * unsigned bs

/-- Euclidean division extracts two's complement digits for all signs. -/
def low : Nat → Int → List UInt8
  | 0, _ => []
  | n+1, x => UInt8.ofNat (x % 256).toNat :: low n (x / 256)

theorem low_length (n : Nat) (x : Int) : (low n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [low,List.length_cons,ih]

theorem digit (x : Int) :
    Int.ofNat (UInt8.ofNat (x % 256).toNat).toNat = x % 256 := by
  have lo := Int.emod_nonneg x (show (256 : Int) ≠ 0 by decide)
  have hi := Int.emod_lt_of_pos x (show (0 : Int) < 256 by decide)
  have fit : (x % 256).toNat < 256 := (Int.toNat_lt (n := 256) lo).mpr hi
  rw [UInt8.toNat_ofNat_of_lt' fit]
  exact Int.toNat_of_nonneg lo

theorem residue (x m : Int) :
    x % 256 + 256 * ((x / 256) % m) = x % (256 * m) := by
  rw [Int.emod_def (x / 256) m, Int.mul_sub, ← Int.add_sub_assoc,
    Int.emod_add_mul_ediv, ← Int.mul_assoc,
    Int.ediv_ediv_of_nonneg (show (0 : Int) ≤ 256 by decide), Int.emod_def]

theorem unsigned_low (n : Nat) (x : Int) :
    unsigned (low n x) = x % (256 : Int)^n := by
  induction n generalizing x with
  | zero => rw [low,unsigned,Int.pow_zero,Int.emod_one]
  | succ n ih =>
    rw [low,unsigned,digit,ih,residue,Int.pow_succ']

theorem low_unsigned (xs : List UInt8) : low xs.length (unsigned xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have lo : (0 : Int) ≤ Int.ofNat b.toNat := Int.natCast_nonneg _
    have hi : Int.ofNat b.toNat < 256 := (Int.ofNat_lt (m := 256)).mpr b.toNat_lt
    rw [List.length_cons,unsigned,low,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi,
      Int.add_mul_ediv_left _ _ (show (256 : Int) ≠ 0 by decide),
      Int.ediv_eq_zero_of_lt lo hi,Int.zero_add,ih]
    exact congrArg (fun z => z :: bs) (UInt8.ofNat_toNat (x := b))

/-- t180 characterized by length and residue. The inverse above
    ensures these two observations determine the byte sequence. -/
def Writes (o : Order) (n : Nat) (x : Int) (bs : ByteArray) : Prop :=
  let ys := o.arrange (Bytes.contents bs)
  ys.length = n ∧ unsigned ys = x % (256 : Int)^n

def toBytes (o : Order) (n : Nat) (x : Int) := (o.arrange (low n x)).toByteArray

theorem writes (o : Order) (n : Nat) (x : Int) : Writes o n x (toBytes o n x) := by
  simp only [Writes,toBytes,Bytes.contents,List.toList_data_toByteArray,Order.involutive]
  exact ⟨low_length n x,unsigned_low n x⟩

theorem Writes.unique {o : Order} {n : Nat} {x : Int} {a b : ByteArray}
    (ha : Writes o n x a) (hb : Writes o n x b) : a = b := by
  have left := low_unsigned (o.arrange (Bytes.contents a))
  have right := low_unsigned (o.arrange (Bytes.contents b))
  rw [ha.1,ha.2] at left
  rw [hb.1,hb.2] at right
  have eq := congrArg o.arrange (left.symm.trans right)
  rw [Order.involutive,Order.involutive] at eq
  exact ByteArray.ext (Array.toList_inj.mp eq)

/-- t721. Interpret the unsigned sum in the centered interval for
    signed reads. The high bit is set exactly at half the modulus. -/
def interpret : Sign → Nat → Int → Int
  | .unsigned, _, x => x
  | .signed, n, x => if (256 : Int)^n ≤ 2*x then x - (256 : Int)^n else x

def toInt (o : Order) (s : Sign) (bs : ByteArray) : Int :=
  let xs := o.arrange (Bytes.contents bs)
  interpret s xs.length (unsigned xs)

theorem toInt_toBytes (o : Order) (s : Sign) (n : Nat) (x : Int) :
    toInt o s (toBytes o n x) = interpret s n (x % (256 : Int)^n) := by
  have h := writes o n x
  simp only [toInt,h.1,h.2]

end KoreLean.Builtin.Octets

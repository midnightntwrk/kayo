import KoreLean.Builtins.MInt.Power
import Init.Data.Int.Bitwise.Lemmas

namespace KoreLean.Builtin.MInt

inductive Binary where
  | add | sub | mul | pow | band | bor | bxor | shl | lshr | ashr
  | smax | smin | umax | umin | udiv | urem | sdiv | srem

namespace Binary

def key : Binary → String
  | .add => "MINT.add"
  | .sub => "MINT.sub"
  | .mul => "MINT.mul"
  | .pow => "MINT.pow"
  | .band => "MINT.and"
  | .bor => "MINT.or"
  | .bxor => "MINT.xor"
  | .shl => "MINT.shl"
  | .lshr => "MINT.lshr"
  | .ashr => "MINT.ashr"
  | .smax => "MINT.smax"
  | .smin => "MINT.smin"
  | .umax => "MINT.umax"
  | .umin => "MINT.umin"
  | .udiv => "MINT.udiv"
  | .urem => "MINT.urem"
  | .sdiv => "MINT.sdiv"
  | .srem => "MINT.srem"

def tags : List Binary := [.add,.sub,.mul,.pow,.band,.bor,.bxor,.shl,.lshr,.ashr,
  .smax,.smin,.umax,.umin,.udiv,.urem,.sdiv,.srem]

def divides : Binary → Bool
  | .udiv | .urem | .sdiv | .srem => true
  | _ => false

def modulus : Binary → Bool
  | .urem | .srem => true
  | _ => false

variable {w : Nat}

/-- The four division graphs are used only at nonzero divisors. Signed
    division truncates toward zero (t828). Shift amounts saturate at the
    width (t499, t500), so no shift allocates 2^w bits. -/
def graph (op : Binary) (x y z : BitVec w) : Prop :=
  match op with
  | .add => z.toNat = (x.toNat + y.toNat) % 2^w
  | .sub => z.toNat = (x.toNat + (2^w - y.toNat)) % 2^w
  | .mul => z.toNat = (x.toNat * y.toNat) % 2^w
  | .pow => z.toNat = x.toNat ^ y.toNat % 2^w
  | .band => z.toNat = x.toNat &&& y.toNat
  | .bor => z.toNat = x.toNat ||| y.toNat
  | .bxor => z.toNat = x.toNat ^^^ y.toNat
  | .shl => z.toNat = (x.toNat * 2 ^ min w y.toNat) % 2^w
  | .lshr => z.toNat = x.toNat / 2 ^ min w y.toNat
  | .ashr => z.toInt = x.toInt / (2 ^ min w y.toNat : Nat)
  | .smax => z = if x.toInt < y.toInt then y else x
  | .smin => z = if x.toInt < y.toInt then x else y
  | .umax => z = if x.toNat < y.toNat then y else x
  | .umin => z = if x.toNat < y.toNat then x else y
  | .udiv => z.toNat = x.toNat / y.toNat
  | .urem => z.toNat = x.toNat % y.toNat
  | .sdiv => z.toNat = (x.toInt.tdiv y.toInt % (2^w : Nat)).toNat
  | .srem => z.toNat = (x.toInt.tmod y.toInt % (2^w : Nat)).toNat

def eval (op : Binary) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .pow => squarePower x w y.toNat
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .shl => x <<< min w y.toNat
  | .lshr => x >>> min w y.toNat
  | .ashr => x.sshiftRight (min w y.toNat)
  | .smax => if x.toInt < y.toInt then y else x
  | .smin => if x.toInt < y.toInt then x else y
  | .umax => if x.toNat < y.toNat then y else x
  | .umin => if x.toNat < y.toNat then x else y
  | .udiv => x / y
  | .urem => x % y
  | .sdiv => BitVec.ofInt w (x.toInt.tdiv y.toInt)
  | .srem => BitVec.ofInt w (x.toInt.tmod y.toInt)

theorem graph_iff (op : Binary) (x y z : BitVec w) :
    op.graph x y z ↔ op.eval x y = z := by
  rw [eq_comm]
  cases op with
  | smax | smin | umax | umin => exact Iff.rfl
  | ashr =>
    rw [graph, eval, ← BitVec.toInt_inj, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  | _ =>
    rw [← BitVec.toNat_inj]
    simp only [graph, eval, BitVec.toNat_add, BitVec.toNat_sub', BitVec.toNat_mul,
      squarePower_mod, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_ofInt]

end Binary

end KoreLean.Builtin.MInt

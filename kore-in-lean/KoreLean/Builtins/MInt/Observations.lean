import KoreLean.Builtins.MInt.Arithmetic

namespace KoreLean.Builtin.MInt

variable {w : Nat}

/-- t496, t521. -/
inductive Observe where
  | width | signed | unsigned

def Observe.key : Observe → String
  | .width => "MINT.bitwidth"
  | .signed => "MINT.svalue"
  | .unsigned => "MINT.uvalue"

def Observe.tags : List Observe := [.width,.signed,.unsigned]

def Observe.measure (op : Observe) (x : BitVec w) : Int :=
  match op with
  | .width => Int.ofNat w
  | .signed => x.toInt
  | .unsigned => Int.ofNat x.toNat

/-- t497, t499. -/
inductive Unary where
  | negate | complement

def Unary.key : Unary → String
  | .negate => "MINT.neg"
  | .complement => "MINT.not"

def Unary.tags : List Unary := [.negate,.complement]

def Unary.graph (op : Unary) (x y : BitVec w) : Prop :=
  match op with
  | .negate => y.toNat = (2^w - x.toNat) % 2^w
  | .complement => y.toNat = 2^w - 1 - x.toNat

def Unary.eval (op : Unary) (x : BitVec w) : BitVec w :=
  match op with
  | .negate => -x
  | .complement => ~~~x

theorem Unary.graph_iff (op : Unary) (x y : BitVec w) : op.graph x y ↔ op.eval x = y := by
  rw [eq_comm, ← BitVec.toNat_inj]
  cases op <;> simp only [graph, eval, BitVec.toNat_neg, BitVec.toNat_not]

/-- t498. Signed and unsigned ordering are distinct on the same carrier. -/
inductive Compare where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge

def Compare.key : Compare → String
  | .eq => "MINT.eq"
  | .ne => "MINT.ne"
  | .ult => "MINT.ult"
  | .ule => "MINT.ule"
  | .ugt => "MINT.ugt"
  | .uge => "MINT.uge"
  | .slt => "MINT.slt"
  | .sle => "MINT.sle"
  | .sgt => "MINT.sgt"
  | .sge => "MINT.sge"

def Compare.tags : List Compare := [.eq,.ne,.ult,.ule,.ugt,.uge,.slt,.sle,.sgt,.sge]

def Compare.holds (op : Compare) (x y : BitVec w) : Prop :=
  match op with
  | .eq => x = y
  | .ne => x ≠ y
  | .ult => x.toNat < y.toNat
  | .ule => x.toNat ≤ y.toNat
  | .ugt => x.toNat > y.toNat
  | .uge => x.toNat ≥ y.toNat
  | .slt => x.toInt < y.toInt
  | .sle => x.toInt ≤ y.toInt
  | .sgt => x.toInt > y.toInt
  | .sge => x.toInt ≥ y.toInt

instance (op : Compare) (x y : BitVec w) : Decidable (op.holds x y) := by
  cases op <;> unfold Compare.holds <;> infer_instance

end KoreLean.Builtin.MInt

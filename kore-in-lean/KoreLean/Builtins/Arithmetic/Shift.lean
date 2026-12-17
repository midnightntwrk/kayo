import KoreLean.Builtins.Arithmetic.Bits
import Init.Data.BitVec.Lemmas

namespace KoreLean.Builtin.Arithmetic

inductive Direction where
  | left | right

def Direction.key : Direction → String
  | .left => "INT.shl"
  | .right => "INT.shr"

/-- t200. The division in the right shift rounds down even if x < 0. -/
def Direction.spec : Direction → Int → Nat → Int
  | .left, x, i => x * (2^i : Nat)
  | .right, x, i => x / (2^i : Nat)

def Direction.eval : Direction → Int → Nat → Int
  | .left, x, i => x <<< i
  | .right, x, i => x >>> i

theorem Direction.correct (op : Direction) (x : Int) (i : Nat) :
    op.eval x i = op.spec x i := by
  cases op with
  | left => exact Int.shiftLeft_eq' x i
  | right => exact Int.shiftRight_eq_div_pow x i

def Direction.rule (op : Direction) : Text.Rule pair integers :=
  ⟨op.key, fun _ a out =>
    (0 ≤ a.2.1 ∧ out = some (op.spec a.1 a.2.1.toNat)) ∨ (¬ 0 ≤ a.2.1 ∧ out = none)⟩

/-- Zero shifts to zero at every distance, with no power constructed. -/
theorem Direction.zero (op : Direction) (i : Nat) : op.spec 0 i = 0 := by
  cases op with
  | left => exact Int.zero_mul _
  | right => exact Int.zero_ediv _

def Direction.answer (budget : Nat) (op : Direction) (rs : Readings) (a : pair.Args) :
    op.rule.Answer rs a :=
  if ok : 0 ≤ a.2.1 then
    if zero : a.1 = 0 then
      some ⟨some 0, fun _ _ => .inl ⟨ok,congrArg some (zero ▸ (op.zero _).symm)⟩⟩
    else if a.2.1.toNat ≤ budget && (match op with
        | .left => a.1.natAbs.log2 + a.2.1.toNat < budget
        | .right => true) then
      some ⟨some (op.eval a.1 a.2.1.toNat), fun _ _ =>
        .inl ⟨ok,congrArg some (op.correct _ _)⟩⟩
    else none
  else some ⟨none, fun _ _ => .inr ⟨ok,rfl⟩⟩

def logRule : Text.Rule unary integers :=
  ⟨"INT.log2", fun _ a out =>
    (0 < a.1 ∧ ∃ k : Nat, 2 ^ k ≤ a.1.toNat ∧ a.1.toNat < 2 ^ (k+1) ∧
      out = some (Int.ofNat k)) ∨ (¬ 0 < a.1 ∧ out = none)⟩

def logAnswer (rs : Readings) (a : unary.Args) : logRule.Answer rs a :=
  let x : Int := a.1
  if pos : 0 < x then
    have ne : x.toNat ≠ 0 := by
      intro zero
      have eq := Int.toNat_of_nonneg (Int.le_of_lt pos)
      rw [zero] at eq
      exact (Int.ne_of_gt pos) eq.symm
    some ⟨some (Int.ofNat x.toNat.log2), fun _ _ =>
      .inl ⟨pos,x.toNat.log2,Nat.log2_self_le ne,Nat.lt_log2_self,rfl⟩⟩
  else some ⟨none, fun _ _ => .inr ⟨pos,rfl⟩⟩

inductive Slice where
  | signed | unsigned

def Slice.key : Slice → String
  | .signed => "INT.signExtendBitRange"
  | .unsigned => "INT.bitRange"

def Slice.minimum : Slice → Int
  | .signed => 1
  | .unsigned => 0

/-- t201. Signed extraction uses the centered residue in
    [-2^(w-1),2^(w-1)) for a positive width. Width zero is allowed
    only in the unsigned operation, where its result is zero. -/
def Slice.spec : Slice → Int → Nat → Nat → Int
  | .signed, x, i, w => (x / (2^i : Nat)).bmod (2^w)
  | .unsigned, x, i, w => (x / (2^i : Nat)) % (2^w : Nat)

def Slice.eval : Slice → Int → Nat → Nat → Int
  | .signed, x, i, w => (BitVec.ofInt w (x >>> i)).toInt
  | .unsigned, x, i, w => (x >>> i) % (2^w : Nat)

theorem Slice.correct (op : Slice) (x : Int) (i w : Nat) :
    op.eval x i w = op.spec x i w := by
  cases op with
  | signed => rw [eval, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow, spec]
  | unsigned => rw [eval, Int.shiftRight_eq_div_pow, spec]

abbrev Slice.valid (op : Slice) (i w : Int) := 0 ≤ i ∧ op.minimum ≤ w

def Slice.rule (op : Slice) : Text.Rule triple integers :=
  ⟨op.key, fun _ a out =>
    (op.valid a.2.1 a.2.2.1 ∧ out = some (op.spec a.1 a.2.1.toNat a.2.2.1.toNat)) ∨
    (¬ op.valid a.2.1 a.2.2.1 ∧ out = none)⟩

def Slice.answer (budget : Nat) (op : Slice) (rs : Readings) (a : triple.Args) :
    op.rule.Answer rs a :=
  let i : Int := a.2.1
  let w : Int := a.2.2.1
  if ok : op.valid i w then
    if i.toNat ≤ budget ∧ w.toNat ≤ budget then
      some ⟨some (op.eval a.1 i.toNat w.toNat), fun _ _ =>
        .inl ⟨ok,congrArg some (op.correct _ _ _)⟩⟩
    else none
  else some ⟨none, fun _ _ => .inr ⟨ok,rfl⟩⟩

end KoreLean.Builtin.Arithmetic

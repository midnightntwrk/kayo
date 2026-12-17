import KoreLean.Builtins.Text.Rule
import Init.Data.Int.Bitwise.Lemmas
import Init.Data.Nat.Bitwise.Lemmas

namespace KoreLean.Builtin.Arithmetic

open Literal (Profile)

abbrev unary : Profile := .cons integers .nil
abbrev pair : Profile := .cons integers unary
abbrev triple : Profile := .cons integers pair
abbrev twoBools : Profile := .cons booleans (.cons booleans .nil)

/-- t452. Bit k of -n-1 is the complement of bit k of n, including
    arbitrarily high sign-extension bits. -/
def bit : Int → Nat → Bool
  | .ofNat n, k => n.testBit k
  | .negSucc n, k => !n.testBit k

inductive Bits where
  | band | bor | bxor

def Bits.key : Bits → String
  | .band => "INT.and"
  | .bor => "INT.or"
  | .bxor => "INT.xor"

def Bits.combine : Bits → Bool → Bool → Bool
  | .band, a, b => a && b
  | .bor, a, b => a || b
  | .bxor, a, b => a ^^ b

def clearBits (x y : Nat) : Nat := x ^^^ (x &&& y)

def Bits.eval : Bits → Int → Int → Int
  | .band, .ofNat x, .ofNat y => .ofNat (x &&& y)
  | .band, .ofNat x, .negSucc y => .ofNat (clearBits x y)
  | .band, .negSucc x, .ofNat y => .ofNat (clearBits y x)
  | .band, .negSucc x, .negSucc y => .negSucc (x ||| y)
  | .bor, .ofNat x, .ofNat y => .ofNat (x ||| y)
  | .bor, .ofNat x, .negSucc y => .negSucc (clearBits y x)
  | .bor, .negSucc x, .ofNat y => .negSucc (clearBits x y)
  | .bor, .negSucc x, .negSucc y => .negSucc (x &&& y)
  | .bxor, .ofNat x, .ofNat y => .ofNat (x ^^^ y)
  | .bxor, .ofNat x, .negSucc y => .negSucc (x ^^^ y)
  | .bxor, .negSucc x, .ofNat y => .negSucc (x ^^^ y)
  | .bxor, .negSucc x, .negSucc y => .ofNat (x ^^^ y)

theorem Bits.correct (op : Bits) (x y : Int) (k : Nat) :
    bit (op.eval x y) k = op.combine (bit x k) (bit y k) := by
  cases x <;> cases y <;> rename_i a b <;> cases op <;>
    simp only [eval, clearBits, bit, combine, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit k <;> cases b.testBit k <;> rfl

def Bits.rule (op : Bits) : Text.Rule pair integers :=
  ⟨op.key,fun _ a out =>
    ∃ v, out = some v ∧ ∀ k, bit v k = op.combine (bit a.1 k) (bit a.2.1 k)⟩

def Bits.answer (op : Bits) (rs : Readings) (a : pair.Args) : op.rule.Answer rs a :=
  some ⟨some (op.eval a.1 a.2.1), fun _ _ => ⟨_, rfl, op.correct _ _⟩⟩

def invert : Text.Rule unary integers :=
  ⟨"INT.not", fun _ a out => ∃ v, out = some v ∧ ∀ k, bit v k = !bit a.1 k⟩

theorem invert_correct (x : Int) (k : Nat) : bit (~~~x) k = !bit x k := by
  cases x with
  | ofNat => rfl
  | negSucc n =>
    change n.testBit k = !(!n.testBit k)
    rw [Bool.not_not]

def notAnswer (rs : Readings) (a : unary.Args) : invert.Answer rs a :=
  some ⟨some (~~~(a.1 : Int)),fun _ _ => ⟨_,rfl,invert_correct _⟩⟩

end KoreLean.Builtin.Arithmetic

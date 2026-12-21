import IrSpec.CoreAst
import IrSpec.EvalCoreDecls

namespace KayoBridge.EqModel.Production
open KayoSpec
open KayoSpec.IrSpec

inductive Width where
  | u8 | u16 | u32 | u64 | i64 | u256 | int
  deriving DecidableEq, Repr

def Width.name : Width → String
  | .u8 => "U8"
  | .u16 => "U16"
  | .u32 => "U32"
  | .u64 => "U64"
  | .i64 => "I64"
  | .u256 => "U256"
  | .int => "Int"

def Width.code : Width → Nat
  | .u8 => 0
  | .u16 => 1
  | .u32 => 2
  | .u64 => 3
  | .i64 => 4
  | .u256 => 5
  | .int => 6

def Width.bounds : Width → Option (Int × Int)
  | .u8 => some (0, 255)
  | .u16 => some (0, 65535)
  | .u32 => some (0, 4294967295)
  | .u64 => some (0, 18446744073709551615)
  | .i64 => some (-9223372036854775808, 9223372036854775807)
  | .u256 => some (0, 2^256 - 1)
  | .int => none

def Width.Valid (w : Width) (n : Int) : Prop :=
  match w.bounds with
  | none => True
  | some (lo, hi) => lo ≤ n ∧ n ≤ hi

def signedValue : Signed → Int
  | .Positive n => n
  | .Negative n => -n

def magnitude : Signed → Int
  | .Positive n | .Negative n => n

def literal (w : Width) (n : Signed) : CoreExpr :=
  .Typed (.Atom w.name) (.Num n)

def add (w : Width) (a b : CoreExpr) : CoreExpr :=
  .Typed (.Atom w.name) (.Binary "Add" w.name a b)

inductive Result where
  | value : Int → Result
  | fault : String → Result
  deriving DecidableEq, Repr

def checked (w : Width) (n : Int) : Result :=
  match w.bounds with
  | none => .value n
  | some (lo, hi) =>
    if n < lo then .fault "int-underflow"
    else if hi < n then .fault "int-overflow"
    else .value n

def combine (w : Width) : Result → Result → Result
  | .fault c, _ => .fault c
  | .value _, .fault c => .fault c
  | .value a, .value b => checked w (a + b)

def sourceResult (w : Width) : Result → Except Exit CoreVal
  | .value n => .ok (.Num w.name n)
  | .fault c => .error (.Fault c)

inductive Closed : Width → CoreExpr → Prop where
  | num (w : Width) (n : Signed) (mag : 0 ≤ magnitude n) (valid : w.Valid (signedValue n)) :
      Closed w (literal w n)
  | bin {w : Width} {a b : CoreExpr} (left : Closed w a) (right : Closed w b) :
      Closed w (add w a b)

inductive Evaluates : Width → CoreExpr → Result → Nat → Prop where
  | num (w : Width) (n : Signed) (mag : 0 ≤ magnitude n) (valid : w.Valid (signedValue n)) :
      Evaluates w (literal w n) (.value (signedValue n)) 1
  | bin {w : Width} {a b : CoreExpr} {x y : Result} {da db : Nat}
      (left : Evaluates w a x da) (right : Evaluates w b y db) :
      Evaluates w (add w a b) (combine w x y) (max da db + 1)

theorem closed_total {w : Width} {e : CoreExpr} (h : Closed w e) :
    ∃ r d, Evaluates w e r d := by
  induction h with
  | num n hm hv => exact ⟨_, _, .num w n hm hv⟩
  | bin _ _ l r =>
    obtain ⟨_, _, hl⟩ := l
    obtain ⟨_, _, hr⟩ := r
    exact ⟨_, _, .bin hl hr⟩

theorem evaluates_deterministic {w : Width} {e : CoreExpr}
    {r s : Result} {d k : Nat} (h : Evaluates w e r d) (g : Evaluates w e s k) :
    r = s ∧ d = k := by
  induction h generalizing s k with
  | num => cases g; exact ⟨rfl, rfl⟩
  | bin _ _ l r =>
    cases g with
    | bin hl hr =>
      obtain ⟨rfl, rfl⟩ := l hl
      obtain ⟨rfl, rfl⟩ := r hr
      exact ⟨rfl, rfl⟩

def Result.Valid (w : Width) : Result → Prop
  | .fault _ => True
  | .value n => w.Valid n

theorem checked_valid (w : Width) (n : Int) : Result.Valid w (checked w n) := by
  unfold checked
  split
  · simp [Result.Valid, Width.Valid, *]
  · split
    · trivial
    split
    · trivial
    · simp [Result.Valid, Width.Valid, *] <;> omega

theorem Evaluates.valid {w : Width} {e : CoreExpr} {r : Result} {d : Nat}
    (h : Evaluates w e r d) : Result.Valid w r := by
  cases h with
  | num _ _ hv => exact hv
  | @bin _ _ x y =>
    cases x <;> cases y <;> first | exact checked_valid _ _ | trivial

theorem add_u8_success (a b : Int) (ha : Width.Valid .u8 a) (hb : Width.Valid .u8 b)
    (h : a + b ≤ 255) : checked .u8 (a + b) = .value (a + b) := by
  simp [Width.Valid, Width.bounds] at ha hb
  simp [checked, Width.bounds, show ¬a + b < 0 by omega, h]

theorem add_u8_overflow (a b : Int) (h : 255 < a + b) :
    checked .u8 (a + b) = .fault "int-overflow" := by
  simp [checked, Width.bounds, h, show ¬ a + b < 0 by omega]

theorem add_i64_underflow (a b : Int) (h : a + b < -9223372036854775808) :
    checked .i64 (a + b) = .fault "int-underflow" := by
  simp [checked, Width.bounds, h]

theorem add_u256_overflow (a b : Int) (h : 2^256 ≤ a + b) :
    checked .u256 (a + b) = .fault "int-overflow" := by
  simp [checked, Width.bounds, show ¬ a + b < 0 by omega]
  omega

theorem add_unbounded (a b : Int) : checked .int (a + b) = .value (a + b) := rfl

end KayoBridge.EqModel.Production

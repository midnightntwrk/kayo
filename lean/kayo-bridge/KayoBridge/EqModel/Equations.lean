import KayoBridge.Encode
import KayoBridge.EqModel.Fragment

namespace KayoBridge.EqModel.Production
open KoreLean
open KayoSpec.IrSpec

def sortInt : KSort := .app "SortInt" []
def sortBool : KSort := .app "SortBool" []
def ivar (s : String) : Pat := .var ⟨"Var" ++ s, sortInt, false⟩
def vvar (s : String) : Pat := .var ⟨"Var" ++ s, sortVal, false⟩
def hook₂ (name : String) (p q : Pat) := ctor name [p, q]
def badd := hook₂ "LblBAdd"
def vIntPat := hook₂ "LblVInt"

def numberPat (w : Width) (n : Pat) : Pat :=
  if w = .u256 then ctor "LblVU256" [n] else vIntPat (intDV w.code) n

def encodeNumber (w : Width) (n : Int) := numberPat w (intDV n)

theorem encode_u256 (n : Int) (h : 0 ≤ n) :
    encodeNumber .u256 n = valU256 n.toNat := by
  unfold valU256
  rw [Int.toNat_of_nonneg h]
  rfl

def refused (c : String) := ctor "LblRefused" [strDV c]
def encodeFault (c : String) := ctor "LblAbr" [refused c]

def encodeResult (w : Width) : Result → Pat
  | .value n => encodeNumber w n
  | .fault c => encodeFault c

inductive Position where
  | ordinary | contextualRight

inductive LiteralKind where
  | small | big

def encodedLiteral (pos : Position) (kind : LiteralKind) (w : Width) (n : Int) : Pat :=
  match pos, kind with
  | .contextualRight, .small => valInt 6 n
  | _, _ => encodeNumber w n

inductive Compiles : Position → Width → CoreExpr → Pat → Prop where
  | num (pos : Position) (kind : LiteralKind) (w : Width) (n : Signed)
      (mag : 0 ≤ magnitude n) (valid : w.Valid (signedValue n))
      (small : kind = .small → -(2^127) ≤ signedValue n ∧ signedValue n < 2^127) :
      Compiles pos w (literal w n) (encodedLiteral pos kind w (signedValue n))
  | bin {pos : Position} {w : Width} {a b : CoreExpr} {p q : Pat}
      (left : Compiles .ordinary w a p) (right : Compiles .contextualRight w b q) :
      Compiles pos w (add w a b) (badd p q)

theorem Compiles.closed {pos : Position} {w : Width} {e : CoreExpr} {p : Pat}
    (h : Compiles pos w e p) : Closed w e := by
  induction h with
  | num _ _ w n hm hv _ => exact .num w n hm hv
  | bin _ _ hl hr => exact .bin hl hr

structure Equation where
  premise : Pat
  lhs : Pat
  rhs : Pat
  priority : String

def Equation.formula (e : Equation) : Formula :=
  ⟨["R"], .bin .imp (.var "R") e.premise (.cmp .eq sortVal (.var "R") e.lhs e.rhs),
    [.app ⟨"priority", []⟩ [.lit e.priority]]⟩

def trueGuard (p : Pat) : Pat := .cmp .eq sortBool (.var "R") p (.dv sortBool "true")

def abruptPat := ctor "LblAbr" [vvar "x"]
def abruptLeft : Equation := ⟨.top (.var "R"), badd abruptPat (vvar "b"), abruptPat, "10"⟩
def abruptRight : Equation := ⟨.top (.var "R"), badd (vvar "a") abruptPat, abruptPat, "11"⟩

def rightPat (w : Width) (tag : Option Nat) : Pat :=
  match w, tag with
  | .int, _ => vIntPat (intDV 6) (ivar "b")
  | .u256, none => ctor "LblVU256" [ivar "b"]
  | .u256, some _ => vIntPat (ivar "wb") (ivar "b")
  | _, _ => vIntPat (ivar "w2") (ivar "b")

def rightNumber (w : Width) (tag : Option Nat) (b : Int) : Pat :=
  match w, tag with
  | .int, _ => valInt 6 b
  | _, none => encodeNumber w b
  | _, some k => valInt k b

def addLhs (w : Width) (tag : Option Nat) :=
  badd (numberPat w (ivar "a")) (rightPat w tag)

def addTerm (w : Width) (tag : Option Nat) :=
  hook₂ "LblIntAdd" (ivar "a")
    (if w = .u256 ∧ tag.isSome then hook₂ "LblIntEMod" (ivar "b") (intDV (2^256))
     else ivar "b")

def addEquation (w : Width) (tag : Option Nat) (sum : Int) : Equation :=
  let t := addTerm w tag
  let lhs := addLhs w tag
  let rhs := numberPat w t
  match w.bounds with
  | none => ⟨.top (.var "R"), lhs, rhs, "20"⟩
  | some (lo, hi) =>
    if w ≠ .u256 ∧ sum < lo then
      ⟨trueGuard (hook₂ "LblIntLt" t (intDV lo)), lhs, encodeFault "int-underflow", "20"⟩
    else if hi < sum then
      ⟨trueGuard (hook₂ "LblIntGt" t (intDV hi)), lhs, encodeFault "int-overflow", "20"⟩
    else
      let upper := hook₂ "LblIntLe" t (intDV hi)
      let guard := if w = .u256 then upper
        else hook₂ "LblBoolAnd" (hook₂ "LblIntGe" t (intDV lo)) upper
      ⟨trueGuard guard, lhs, rhs, "20"⟩

def addU8OK := (addEquation .u8 none 0).formula
def addU8Overflow := (addEquation .u8 none 256).formula
def addU8Underflow := (addEquation .u8 none (-1)).formula

end KayoBridge.EqModel.Production

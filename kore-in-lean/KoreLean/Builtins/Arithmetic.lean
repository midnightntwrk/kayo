import KoreLean.Builtins.Arithmetic.Shift
import KoreLean.Builtins.Arithmetic.Power

namespace KoreLean.Builtin

namespace Arithmetic

open Literal (Profile Decoder)
open Collections.Reader (boolCodec)
open Text (Rule Entry)

variable {p : Profile} {d : Domain}

structure Total (p : Profile) (d : Domain) where
  key : String
  val : p.Args → d.Carrier

def Total.rule (op : Total p d) : Rule p d :=
  ⟨op.key, fun _ a out => out = some (op.val a)⟩

def Total.answer (op : Total p d) (rs : Readings) (a : p.Args) : op.rule.Answer rs a :=
  some ⟨some (op.val a), fun _ _ => rfl⟩

/-- t714 on pairs of Boolean values. As for any KORE application
    these rules say nothing about bypassing empty operands. -/
def andThenOp : Total twoBools booleans := ⟨"BOOL.andThen",fun a => a.1 && a.2.1⟩
def orElseOp : Total twoBools booleans := ⟨"BOOL.orElse",fun a => a.1 || a.2.1⟩

/-- t715 on arbitrary-precision integers. -/
def minOp : Total pair integers := ⟨"INT.min",fun a => min a.1 a.2.1⟩
def maxOp : Total pair integers := ⟨"INT.max",fun a => max a.1 a.2.1⟩
def absOp : Total unary integers := ⟨"INT.abs",fun a => Int.ofNat a.1.natAbs⟩

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  andThen : andThenOp.rule.Law sig choice M
  orElse : orElseOp.rule.Law sig choice M
  minimum : minOp.rule.Law sig choice M
  maximum : maxOp.rule.Law sig choice M
  absolute : absOp.rule.Law sig choice M
  complement : invert.Law sig choice M
  bits : ∀ op : Bits, op.rule.Law sig choice M
  shifts : ∀ op : Direction, op.rule.Law sig choice M
  slices : ∀ op : Slice, op.rule.Law sig choice M
  logarithm : logRule.Law sig choice M
  pow : power.Law sig choice M
  powMod : powerMod.Law sig choice M

def singleInt : Decoder unary := .cons Bytes.intCodec .nil
def twoInts : Decoder pair := .cons Bytes.intCodec singleInt
def threeInts : Decoder triple := .cons Bytes.intCodec twoInts
def bools : Decoder twoBools := .cons boolCodec (.cons boolCodec .nil)

def bitEntry (op : Bits) : Entry Laws :=
  op.rule.entry twoInts Bytes.intCodec op.answer
    (fun _ _ _ h => ⟨h.bits op, ⟨h.ints,h.ints,trivial⟩,h.ints⟩)

def shiftEntry (budget : Nat) (op : Direction) : Entry Laws :=
  op.rule.entry twoInts Bytes.intCodec (Direction.answer budget op)
    (fun _ _ _ h => ⟨h.shifts op, ⟨h.ints,h.ints,trivial⟩,h.ints⟩)

def sliceEntry (budget : Nat) (op : Slice) : Entry Laws :=
  op.rule.entry threeInts Bytes.intCodec (Slice.answer budget op)
    (fun _ _ _ h => ⟨h.slices op, ⟨h.ints,h.ints,h.ints,trivial⟩,h.ints⟩)

def entries (budget : Nat) : List (Entry Laws) :=
  [andThenOp.rule.entry (T := Laws) bools boolCodec andThenOp.answer
    (fun _ _ _ h => ⟨h.andThen, ⟨h.bools,h.bools,trivial⟩, h.bools⟩),
   orElseOp.rule.entry (T := Laws) bools boolCodec orElseOp.answer
    (fun _ _ _ h => ⟨h.orElse, ⟨h.bools,h.bools,trivial⟩, h.bools⟩),
   minOp.rule.entry (T := Laws) twoInts Bytes.intCodec minOp.answer
    (fun _ _ _ h => ⟨h.minimum, ⟨h.ints,h.ints,trivial⟩, h.ints⟩),
   maxOp.rule.entry (T := Laws) twoInts Bytes.intCodec maxOp.answer
    (fun _ _ _ h => ⟨h.maximum, ⟨h.ints,h.ints,trivial⟩, h.ints⟩),
   absOp.rule.entry (T := Laws) singleInt Bytes.intCodec absOp.answer
    (fun _ _ _ h => ⟨h.absolute, ⟨h.ints,trivial⟩, h.ints⟩),
   invert.entry (T := Laws) singleInt Bytes.intCodec notAnswer
    (fun _ _ _ h => ⟨h.complement, ⟨h.ints,trivial⟩, h.ints⟩),
   bitEntry .band, bitEntry .bor, bitEntry .bxor,
   shiftEntry budget .left, shiftEntry budget .right,
   sliceEntry budget .signed, sliceEntry budget .unsigned,
   logRule.entry (T := Laws) singleInt Bytes.intCodec logAnswer
    (fun _ _ _ h => ⟨h.logarithm, ⟨h.ints,trivial⟩, h.ints⟩),
   power.entry (T := Laws) twoInts Bytes.intCodec (powerAnswer budget)
    (fun _ _ _ h => ⟨h.pow, ⟨h.ints,h.ints,trivial⟩, h.ints⟩),
   powerMod.entry (T := Laws) threeInts Bytes.intCodec powerModAnswer
    (fun _ _ _ h => ⟨h.powMod, ⟨h.ints,h.ints,h.ints,trivial⟩, h.ints⟩)]

def plugin (budget : Nat) : Plugin := ⟨Laws, Text.dispatch (entries budget)⟩

theorem plugin_sound (budget : Nat) : (plugin budget).Sound :=
  Text.dispatch_sound (T := Laws) (fun _ _ _ h => h.index) (entries budget)

end Arithmetic

/-- The host declines shifts, bit slices, and plain powers above its
    configured budget. The model laws do not depend on that budget. -/
def arithmeticPlugin : Plugin := Arithmetic.plugin 1048576
def arithmeticHost : Host := arithmeticPlugin.host

theorem arithmeticPlugin_sound : arithmeticPlugin.Sound := Arithmetic.plugin_sound _

end KoreLean.Builtin

module

public import KayoPrelude.V2

@[expose] public section
namespace CryptoSpec

open KayoPrelude

structure PubIo where
  msg : Nat
  modulus : Nat
  deriving DecidableEq, Repr

structure Req where
  pubIo : PubIo
  key : Nat
  deriving DecidableEq, Repr

inductive Ev where
  | cycle
  | out (v : Nat)
  deriving DecidableEq, Repr

abbrev abi : Iface := ⟨Req, fun _ => UInt16⟩

structure Obs where
  events : List Ev
  out : Out UInt16
  deriving DecidableEq, Repr

inductive HashIn where
  | key (k : Nat)
  | transcript (events : List Ev) (shape : Out Unit)

abbrev Hash := HashIn → Nat

def HashROPremise (H : Hash) : Prop := ∀ x y, H x = H y → x = y

def commitDigest (H : Hash) (key : Nat) : Nat := H (.key key)

abbrev Disclosed := PubIo × Nat

def traceLeak : Ev → Option Ev := some

def cycleOnly : Ev → Option Unit
  | .cycle => some ()
  | .out _ => none

def cycleLeak : Ev → Option Unit := fun e => (traceLeak e).bind cycleOnly

def divZeroCode : UInt16 := 0xD0

def msgZeroCode : UInt16 := 0xE0

def underflowCode : UInt16 := 0xF1

end CryptoSpec

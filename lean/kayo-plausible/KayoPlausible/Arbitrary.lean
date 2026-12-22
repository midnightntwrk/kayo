module

public import KayoPlausible.Gen

@[expose] public section
namespace KayoPlausible

class Arbitrary (α : Type) where
  arbitrary : Gen α

export Arbitrary (arbitrary)

variable {α β : Type}

instance : Arbitrary Bool := ⟨(· &&& 1 == 1) <$> Gen.word⟩

def Gen.boundaries : List Nat :=
  [1, 2, 127, 128, 254, 255, 256, 257, 65535, 65536,
   2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64,
   2^127 - 1, 2^127, 2^128 - 1, 2^128]

def Gen.boundaryNat : Gen Nat := Gen.oneOf (pure 0) (Gen.boundaries.map pure)

def Gen.boundaryInt : Gen Int := do
  let n := Int.ofNat (← Gen.boundaryNat)
  return if ← (arbitrary : Gen Bool) then n else -n

instance : Arbitrary Nat where
  arbitrary := do
    Gen.biased (← Gen.guards).nat Gen.boundaryNat <|
      Gen.frequency (5, do Gen.chooseNat 0 (← Gen.size)) [(1, Gen.chooseNat 0 (2^128 - 1))]

instance : Arbitrary Int where
  arbitrary := do
    Gen.biased (← Gen.guards).int Gen.boundaryInt <|
      Gen.frequency (5, do
        let n := Int.ofNat (← Gen.size)
        Gen.chooseInt (-n) n)
        [(1, Gen.chooseInt (-(2^127)) (2^127 - 1))]

def Gen.unsigned (bits : Nat) (cast : Nat → α) (dict : GuardDict → List α) : Gen α := do
  let guards ← Gen.guards
  Gen.biased (dict guards ++ (guards.natsBelow bits).map cast) (cast <$> Gen.boundaryNat)
    (cast <$> Gen.chooseNat 0 (2^bits - 1))

instance : Arbitrary UInt8 := ⟨Gen.unsigned 8 UInt8.ofNat (·.u8)⟩
instance : Arbitrary UInt16 := ⟨Gen.unsigned 16 UInt16.ofNat (·.u16)⟩
instance : Arbitrary UInt32 := ⟨Gen.unsigned 32 UInt32.ofNat (·.u32)⟩
instance : Arbitrary UInt64 := ⟨Gen.unsigned 64 UInt64.ofNat (·.u64)⟩

def Gen.int64Min : Int := -9223372036854775808
def Gen.int64Max : Int := 9223372036854775807

instance : Arbitrary Int64 where
  arbitrary := do
    let dict := (← Gen.guards).int.filter fun n => Gen.int64Min ≤ n && n ≤ Gen.int64Max
    Int64.ofInt <$> Gen.biased dict Gen.boundaryInt (Gen.chooseInt Gen.int64Min Gen.int64Max)

instance : Arbitrary Char where
  arbitrary := do
    let random : Gen Char := Gen.frequency (4, Char.ofNat <$> Gen.chooseNat 32 126)
      [(1, Gen.oneOf (pure '\x00') [pure '\n', pure 'λ', pure '界', pure '🚀']),
       (1, Char.ofNat <$> Gen.chooseNat 0 0x10ffff)]
    match (← Gen.guards).char with
    | [] => random
    | d :: ds => Gen.frequency (1, Gen.oneOf (pure d) (ds.map pure)) [(2, random)]

instance [Arbitrary α] : Arbitrary (List α) := ⟨Gen.listOf arbitrary⟩
instance : Arbitrary String where
  arbitrary := do
    let random : Gen String := String.ofList <$> arbitrary
    match (← Gen.guards).string with
    | [] => random
    | d :: ds => Gen.frequency (1, Gen.oneOf (pure d) (ds.map pure)) [(2, random)]
instance [Arbitrary α] : Arbitrary (Option α) := ⟨Gen.optionOf arbitrary⟩

instance [Arbitrary α] [Arbitrary β] : Arbitrary (Except α β) :=
  ⟨Gen.oneOf (.error <$> arbitrary) [.ok <$> arbitrary]⟩

instance [Arbitrary α] [Arbitrary β] : Arbitrary (α × β) :=
  ⟨Gen.pair arbitrary arbitrary⟩

end KayoPlausible

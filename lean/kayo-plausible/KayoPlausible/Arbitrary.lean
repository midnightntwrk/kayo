import KayoPlausible.Gen

namespace KayoPlausible

class Arbitrary (α : Type) where
  arbitrary : Gen α

export Arbitrary (arbitrary)

variable {α β : Type}

instance : Arbitrary Bool := ⟨(· &&& 1 == 1) <$> Gen.word⟩

private def boundaries : List Nat :=
  [1, 2, 127, 128, 254, 255, 256, 257, 65535, 65536,
   2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64,
   2^127 - 1, 2^127, 2^128 - 1, 2^128]

private def edge : Gen Nat := Gen.oneOf (pure 0) (boundaries.map pure)

instance : Arbitrary Nat where
  arbitrary := Gen.frequency (4, edge)
    [(5, do Gen.chooseNat 0 (← Gen.size)), (1, Gen.chooseNat 0 (2^128 - 1))]

instance : Arbitrary Int where
  arbitrary := Gen.frequency (4, do
      let n := Int.ofNat (← edge)
      return if ← (arbitrary : Gen Bool) then n else -n)
    [(5, do
      let n := Int.ofNat (← Gen.size)
      Gen.chooseInt (-n) n),
     (1, Gen.chooseInt (-(2^127)) (2^127 - 1))]

private def unsigned (bits : Nat) (cast : Nat → α) : Gen α :=
  cast <$> Gen.frequency (2, edge) [(1, Gen.chooseNat 0 (2^bits - 1))]

instance : Arbitrary UInt8 := ⟨unsigned 8 UInt8.ofNat⟩
instance : Arbitrary UInt16 := ⟨unsigned 16 UInt16.ofNat⟩
instance : Arbitrary UInt32 := ⟨unsigned 32 UInt32.ofNat⟩
instance : Arbitrary UInt64 := ⟨unsigned 64 UInt64.ofNat⟩
instance : Arbitrary Int64 :=
  ⟨Int64.ofInt <$> Gen.frequency (2, do
      let n := Int.ofNat (← edge)
      return if ← (arbitrary : Gen Bool) then n else -n)
    [(1, Gen.chooseInt (-9223372036854775808) 9223372036854775807)]⟩

instance : Arbitrary Char where
  arbitrary := Gen.frequency (4, Char.ofNat <$> Gen.chooseNat 32 126)
    [(1, Gen.oneOf (pure '\x00') [pure '\n', pure 'λ', pure '界', pure '🚀']),
     (1, Char.ofNat <$> Gen.chooseNat 0 0x10ffff)]

instance [Arbitrary α] : Arbitrary (List α) := ⟨Gen.listOf arbitrary⟩
instance : Arbitrary String := ⟨String.ofList <$> arbitrary⟩
instance [Arbitrary α] : Arbitrary (Option α) := ⟨Gen.optionOf arbitrary⟩

instance [Arbitrary α] [Arbitrary β] : Arbitrary (Except α β) :=
  ⟨Gen.oneOf (.error <$> arbitrary) [.ok <$> arbitrary]⟩

instance [Arbitrary α] [Arbitrary β] : Arbitrary (α × β) :=
  ⟨Gen.pair arbitrary arbitrary⟩

end KayoPlausible

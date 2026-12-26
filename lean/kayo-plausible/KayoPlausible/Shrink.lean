module

@[expose] public section
namespace KayoPlausible

class Shrinkable (α : Type) where
  shrink : α → List α

export Shrinkable (shrink)

variable {α β : Type}

instance : Shrinkable Bool := ⟨fun b => if b then [false] else []⟩

def shrinkNat (n : Nat) : List Nat :=
  if n == 0 then [] else
    (List.range (n.log2 + 1)).map fun i => n - (n >>> i)

instance : Shrinkable Nat := ⟨shrinkNat⟩

instance : Shrinkable Int where
  shrink n :=
    let smaller := (shrinkNat n.natAbs).map Int.ofNat
    if n < 0 then (-n) :: smaller.map (-·) else smaller

instance : Shrinkable UInt8 := ⟨fun x => (shrinkNat x.toNat).map UInt8.ofNat⟩
instance : Shrinkable UInt16 := ⟨fun x => (shrinkNat x.toNat).map UInt16.ofNat⟩
instance : Shrinkable UInt32 := ⟨fun x => (shrinkNat x.toNat).map UInt32.ofNat⟩
instance : Shrinkable UInt64 := ⟨fun x => (shrinkNat x.toNat).map UInt64.ofNat⟩
instance : Shrinkable Int64 where
  shrink x :=
    let candidates := shrink x.toInt
    (if x == Int64.minValue then candidates.drop 1 else candidates).map Int64.ofInt

example : Int64.minValue ∉ shrink Int64.minValue := by decide +kernel

instance : Shrinkable Char := ⟨fun x => (shrinkNat x.toNat).map Char.ofNat⟩

instance [Shrinkable α] : Shrinkable (Option α) where
  shrink
    | none => []
    | some x => none :: (shrink x).map some

instance [Shrinkable α] [Shrinkable β] : Shrinkable (Except α β) where
  shrink
    | .error e => (shrink e).map .error
    | .ok x => (shrink x).map .ok

instance [Shrinkable α] [Shrinkable β] : Shrinkable (α × β) where
  shrink p := (shrink p.1).map (·, p.2) ++ (shrink p.2).map (p.1, ·)

def shrinkElements [Shrinkable α] : List α → List (List α)
  | [] => []
  | x :: xs => xs :: ((shrink x).map (· :: xs) ++ (shrinkElements xs).map (x :: ·))

instance [Shrinkable α] : Shrinkable (List α) where
  shrink xs := if xs.length < 2 then shrinkElements xs else
    let (left, right) := xs.splitAt (xs.length / 2)
    [] :: left :: right :: shrinkElements xs

instance : Shrinkable String := ⟨fun s => (shrink s.toList).map String.ofList⟩

end KayoPlausible

import KayoPlausible.Rng

namespace KayoPlausible

structure Gen (α : Type) where
  run : Nat → Rng → α × Rng

namespace Gen

variable {α β : Type}

def pure (a : α) : Gen α := ⟨fun _ r => (a, r)⟩

def bind (g : Gen α) (f : α → Gen β) : Gen β :=
  ⟨fun size r =>
    let (a, r) := g.run size r
    (f a).run size r⟩

instance : Monad Gen where
  pure := pure
  bind := bind

def size : Gen Nat := ⟨fun n r => (n, r)⟩

def resize (n : Nat) (g : Gen α) : Gen α := ⟨fun _ => g.run n⟩

def word : Gen UInt64 := ⟨fun _ => Rng.next⟩

def chooseNat (lo hi : Nat) : Gen Nat := do
  let width := hi - lo + 1
  if width == 1 then return lo
  let words := (width - 1).log2 / 64 + 1
  let range := 1 <<< (64 * words)
  let limit := range - range % width
  let mut bits := 0
  for _ in [:64] do
    bits := 0
    for _ in [:words] do
      bits := (bits <<< 64) + (← word).toNat
    if bits < limit then break
  return lo + bits % width

def chooseInt (lo hi : Int) : Gen Int := do
  return lo + Int.ofNat (← chooseNat 0 (hi - lo).toNat)

def oneOf (first : Gen α) (rest : List (Gen α)) : Gen α := do
  let i ← chooseNat 0 rest.length
  (first :: rest)[i]?.getD first

def frequency (first : Nat × Gen α) (rest : List (Nat × Gen α)) : Gen α := do
  let choices := first :: rest
  let total := choices.foldl (fun n c => n + c.1) 0
  let mut i ← chooseNat 0 (total - 1)
  for (weight, g) in choices do
    if i < weight then return ← g
    i := i - weight
  first.2

def listOf (g : Gen α) : Gen (List α) := do
  let n ← size
  let len ← chooseNat 0 n
  (List.range len).mapM fun _ => resize (n / max 1 len) g

def optionOf (g : Gen α) : Gen (Option α) :=
  frequency (1, pure none) [(3, some <$> g)]

def pair (a : Gen α) (b : Gen β) : Gen (α × β) := do
  return (← a, ← b)

end Gen
end KayoPlausible

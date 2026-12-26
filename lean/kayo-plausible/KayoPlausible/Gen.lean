module

public import KayoPlausible.Rng

@[expose] public section
namespace KayoPlausible

structure GuardDict where
  u8 : List UInt8 := []
  u16 : List UInt16 := []
  u32 : List UInt32 := []
  u64 : List UInt64 := []
  int : List Int := []
  nat : List Nat := []
  string : List String := []
  char : List Char := []
  deriving BEq, Repr

def GuardDict.natsBelow (d : GuardDict) (bits : Nat) : List Nat := d.nat.filter (· < 2 ^ bits)

structure GenConfig where
  size : Nat
  guards : GuardDict := {}
  deriving BEq, Repr

instance : Coe Nat GenConfig := ⟨fun size => { size }⟩
instance (n : Nat) : OfNat GenConfig n := ⟨{ size := n }⟩

structure Gen (α : Type) where
  run : GenConfig → Rng → α × Rng

namespace Gen

variable {α β : Type}

def pure (a : α) : Gen α := ⟨fun _ r => (a, r)⟩

def bind (g : Gen α) (f : α → Gen β) : Gen β :=
  ⟨fun cfg r =>
    let (a, r) := g.run cfg r
    (f a).run cfg r⟩

instance : Monad Gen where
  pure := pure
  bind := bind

def size : Gen Nat := ⟨fun cfg r => (cfg.size, r)⟩

def guards : Gen GuardDict := ⟨fun cfg r => (cfg.guards, r)⟩

def resize (n : Nat) (g : Gen α) : Gen α := ⟨fun cfg => g.run { cfg with size := n }⟩

def withGuards (guards : GuardDict) (g : Gen α) : Gen α :=
  ⟨fun cfg => g.run { cfg with guards }⟩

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

def biased (dict : List α) (boundary uniform : Gen α) : Gen α :=
  match dict with
  | [] => oneOf boundary [uniform]
  | d :: ds => oneOf boundary [oneOf (pure d) (ds.map pure), uniform]

def drawN (draw : Rng → α × Rng) : Nat → Rng → List α → List α × Rng
  | 0, r, acc => (acc.reverse, r)
  | n + 1, r, acc =>
    let (a, r) := draw r
    drawN draw n r (a :: acc)

private theorem drawN_eq (g : Gen α) (cfg : GenConfig) (xs : List Nat) (r : Rng) (acc : List α) :
    drawN (g.run cfg) xs.length r acc =
      (List.mapM.loop (fun _ => g) xs acc).run cfg r := by
  induction xs generalizing r acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, drawN]
    exact ih _ _

def listOf (g : Gen α) : Gen (List α) := ⟨fun cfg r =>
  let (len, r) := (chooseNat 0 cfg.size).run cfg r
  let draw := (resize (cfg.size / max 1 len) g).run cfg
  drawN draw len r []⟩

theorem listOf_eq (g : Gen α) : listOf g = (do
    let n ← size
    let len ← chooseNat 0 n
    (List.range len).mapM fun _ => resize (n / max 1 len) g) := by
  apply congrArg Gen.mk
  funext cfg r
  let len := ((chooseNat 0 cfg.size).run cfg r).1
  have h := drawN_eq (resize (cfg.size / max 1 len) g) cfg (List.range len)
    ((chooseNat 0 cfg.size).run cfg r).2 []
  rw [List.length_range] at h
  exact h

def optionOf (g : Gen α) : Gen (Option α) :=
  frequency (1, pure none) [(3, some <$> g)]

def pair (a : Gen α) (b : Gen β) : Gen (α × β) := do
  return (← a, ← b)

end Gen
end KayoPlausible

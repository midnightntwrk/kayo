module

@[expose] public section
namespace KayoPlausible

structure Rng where
  seed : UInt64
  deriving BEq, Repr

namespace Rng

def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

def next (r : Rng) : UInt64 × Rng :=
  let seed := r.seed + 0x9e3779b97f4a7c15
  (mix seed, ⟨seed⟩)

def split (r : Rng) : Rng × Rng :=
  let (a, r) := r.next
  let (b, _) := r.next
  (⟨a⟩, ⟨b⟩)

end Rng
end KayoPlausible

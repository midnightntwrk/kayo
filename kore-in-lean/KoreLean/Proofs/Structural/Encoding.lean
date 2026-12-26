namespace KoreLean.Rulings.Loose

def encode (i : Int) : Nat := if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1
theorem enc_inj (a b : Int) (eq : encode a = encode b) : a = b := by
  unfold encode at eq
  split at eq <;> split at eq <;> omega
theorem enc_onto (z : Nat) : ∃ a, encode a = z := by
  by_cases even : z % 2 = 0
  · exact ⟨(z / 2 : Nat), by unfold encode; split <;> omega⟩
  · exact ⟨-((z / 2 : Nat) : Int) - 1, by unfold encode; split <;> omega⟩

def decode (n : Nat) : Int :=
  if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int) - 1

theorem decode_encode (a : Int) : decode (encode a) = a := by
  unfold decode encode
  split <;> split <;> omega

end KoreLean.Rulings.Loose

namespace KoreLean.Rulings.Held

def pair : Nat → Nat → Nat
  | 0,b => 2*b
  | a+1,b => 2*pair a b + 1

theorem inject {a b i j} (eq : pair a b = pair i j) : a = i ∧ b = j := by
  induction a generalizing i with
  | zero => cases i <;> simp only [pair] at eq <;> omega
  | succ a ih =>
    cases i with
    | zero => simp only [pair] at eq; omega
    | succ i =>
      simp only [pair] at eq
      have := ih (i := i) (by omega)
      omega

theorem onto (z : Nat) : ∃ a b, pair a b = z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases even : z % 2 = 0
    · exact ⟨0,z/2,by rw [pair]; omega⟩
    obtain ⟨a,b,eq⟩ := ih (z/2) (by omega)
    exact ⟨a+1,b,by rw [pair,eq]; omega⟩

/-- Zero is empty. Each nonempty list has a positive code, with its
    head and tail recoverable by injectivity of the pairing function. -/
def pack : List Nat → Nat
  | [] => 0
  | x::xs => pair x (pack xs) + 1

theorem pack_injective {xs ys} (eq : pack xs = pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pack] at eq
    | cons y ys =>
      obtain ⟨rfl,same⟩ := inject (Nat.succ.inj eq)
      rw [ih same]

end KoreLean.Rulings.Held

module

public import CryptoSpec.Abi

namespace CryptoSpec

open KayoPrelude

def pairNat : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pairNat a b

theorem pairNat_pos : ∀ a b, 0 < pairNat a b
  | 0, b => by simp only [pairNat]; omega
  | a + 1, b => by
    have := pairNat_pos a b
    simp only [pairNat]
    omega

theorem pairNat_inj : ∀ {a b a' b' : Nat}, pairNat a b = pairNat a' b' → a = a' ∧ b = b'
  | 0, b, 0, b', h => by
    simp only [pairNat] at h
    exact ⟨rfl, by omega⟩
  | 0, b, a' + 1, b', h => by
    simp only [pairNat] at h
    omega
  | a + 1, b, 0, b', h => by
    simp only [pairNat] at h
    omega
  | a + 1, b, a' + 1, b', h => by
    simp only [pairNat] at h
    obtain ⟨h1, h2⟩ := pairNat_inj (show pairNat a b = pairNat a' b' by omega)
    exact ⟨by rw [h1], h2⟩

def encEv : Ev → Nat
  | .cycle => 0
  | .out v => v + 1

theorem encEv_inj {x y : Ev} (h : encEv x = encEv y) : x = y := by
  cases x <;> cases y <;> simp only [encEv] at h
  · rfl
  · omega
  · omega
  · exact congrArg Ev.out (by omega)

def encEvs : List Ev → Nat
  | [] => 0
  | e :: es => pairNat (encEv e) (encEvs es)

theorem encEvs_inj : ∀ {xs ys : List Ev}, encEvs xs = encEvs ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    have := pairNat_pos (encEv y) (encEvs ys)
    simp only [encEvs] at h
    omega
  | x :: xs, [], h => by
    have := pairNat_pos (encEv x) (encEvs xs)
    simp only [encEvs] at h
    omega
  | x :: xs, y :: ys, h => by
    simp only [encEvs] at h
    obtain ⟨h1, h2⟩ := pairNat_inj h
    rw [encEv_inj h1, encEvs_inj h2]

def encShape : Out Unit → Nat
  | .ok _ => 0
  | .stuck => 1
  | .fail c => 2 + 2 * c.toNat
  | .undef l => 3 + 2 * l.toNat

theorem encShape_inj {x y : Out Unit} (h : encShape x = encShape y) : x = y := by
  cases x <;> cases y <;> simp only [encShape] at h <;>
    first
      | rfl
      | omega
      | exact congrArg Out.fail (UInt16.toNat_inj.mp (by omega))
      | exact congrArg Out.undef (UInt16.toNat_inj.mp (by omega))

def witnessHash : Hash
  | .key k => 2 * k
  | .transcript es sh => 2 * pairNat (encEvs es) (encShape sh) + 1

public theorem hashRO_satisfiable : ∃ H : Hash, HashROPremise H := by
  refine ⟨witnessHash, ?_⟩
  intro x y h
  cases x with
  | key k =>
    cases y with
    | key k' =>
      simp only [witnessHash] at h
      exact congrArg HashIn.key (by omega)
    | transcript es' sh' =>
      simp only [witnessHash] at h
      omega
  | transcript es sh =>
    cases y with
    | key k' =>
      simp only [witnessHash] at h
      omega
    | transcript es' sh' =>
      simp only [witnessHash] at h
      have hp : pairNat (encEvs es) (encShape sh) = pairNat (encEvs es') (encShape sh') := by
        omega
      obtain ⟨h1, h2⟩ := pairNat_inj hp
      rw [encEvs_inj h1, encShape_inj h2]

end CryptoSpec

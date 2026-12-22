module

public import ZkAirPkg.Sound

namespace FriSidecar

open KayoPrelude CryptoSpec ZkAirPkg

def noDiv (n : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (k == 0 || n % (k + 1) != 0) && noDiv n k

theorem noDiv_spec {n : Nat} :
    ∀ {k : Nat}, noDiv n k = true → ∀ d, 0 < d → d ≤ k → d ∣ n → d = 1
  | 0, _, d, h0, hk, _ => by omega
  | k + 1, h, d, h0, hk, hd => by
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact noDiv_spec h.2 d h0 (by omega) hd
    · rcases h.1 with h1 | h1
      · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1

set_option maxRecDepth 8192 in
theorem trial_division : noDiv 65537 256 = true := by decide

theorem prime_p {m : Nat} (h : m ∣ p) : m = 1 ∨ m = p := by
  obtain ⟨k, hk⟩ := h
  have hp : m * k = 65537 := hk.symm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp
  by_cases hm : m ≤ 256
  · exact .inl (noDiv_spec trial_division m hm0 hm ⟨k, hp.symm⟩)
  · by_cases hk2 : k ≤ 256
    · have h1 : k = 1 :=
        noDiv_spec trial_division k hk0 hk2 ⟨m, by rw [Nat.mul_comm]; exact hp.symm⟩
      subst h1
      exact .inr (by rw [Nat.mul_one] at hp; exact hp)
    · have : 257 * 257 ≤ m * k := Nat.mul_le_mul (by omega) (by omega)
      omega

public theorem fri_folding : FriFoldingPremise := by
  intro α e o hα he hf
  have hdvd : p ∣ α * o :=
    (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero he)).mp (Nat.dvd_of_mod_eq_zero hf)
  have hcop : Nat.Coprime p α := by
    rcases prime_p (Nat.gcd_dvd_left p α) with h | h
    · exact h
    · have hpa : p ∣ α := by
        rw [← h]
        exact Nat.gcd_dvd_right p α
      exact absurd (Nat.mod_eq_zero_of_dvd hpa) hα
  exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd)

public theorem thm_e2e_discharged (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) :=
  e2e_assuming fri_folding H h_ro

end FriSidecar

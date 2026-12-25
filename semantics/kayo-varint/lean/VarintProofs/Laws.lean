import Spec.Main
import VarintProofs.Roundtrip

open KayoSpec
namespace VarintProofs

theorem hex_nibble_in_range : law_hex_nibble_in_range := by
  intro b
  revert b
  decide

theorem payload_fits_seven_bits : law_payload_fits_seven_bits := by
  intro b
  revert b
  decide

theorem continuation_bit_boundary : law_continuation_bit_boundary := by
  intro b
  revert b
  decide

theorem terminating_byte_unchanged : law_terminating_byte_unchanged := by
  intro b
  revert b
  decide

theorem hex_nibble_upper_lower_eq : law_hex_nibble_upper_lower_eq := by
  intro b
  revert b
  decide

theorem hex_nibble_digit_exact : law_hex_nibble_digit_exact := by
  intro b
  revert b
  decide

theorem hex_nibble_rejects_non_ascii : law_hex_nibble_rejects_non_ascii := by
  intro b
  revert b
  decide

theorem payload_idempotent : law_payload_idempotent := by
  intro b
  revert b
  decide

private theorem encode_u64_fuel_of_ge_ten (k : Nat) (hk : 10 ≤ k) (v : UInt64) :
    __kayo_fn_varint_encode_u64_fuel k v = .ok (encN v.toNat) := by
  cases k with
  | zero => omega
  | succ fuel =>
    have hv : v.toNat < 128 ^ (9 + 1) := Nat.lt_of_lt_of_le v.toNat_lt (by decide)
    have h := encode_loop_fuel_eq 9 fuel v [] (by omega) hv
    rw [List.nil_append] at h
    exact (KayoProg.run_lift _ _).trans h

private theorem encode_loop_fuel_timeout_or_encN : ∀ (k : Nat) (v : UInt64) (acc : List UInt8),
    __kayo_fn_varint_encode_loop_fuel k v acc = .timeout ∨
      __kayo_fn_varint_encode_loop_fuel k v acc = .ok (acc ++ encN v.toNat)
  | 0, _, _ => Or.inl rfl
  | k + 1, v, acc => by
    rw [encode_loop_step, encN]
    split
    · exact Or.inr rfl
    · have hd : (v / 128).toNat = v.toNat / 128 := UInt64.toNat_div v 128
      rcases encode_loop_fuel_timeout_or_encN k (v / 128)
        (acc ++ [UInt8.ofNat (v.toNat % 128 + 128)]) with ht | hok
      · exact Or.inl ht
      · rw [hd, List.append_assoc] at hok
        exact Or.inr hok

private theorem encode_u64_fuel_timeout_or_encN (k : Nat) (v : UInt64) :
    __kayo_fn_varint_encode_u64_fuel k v = .timeout ∨
      __kayo_fn_varint_encode_u64_fuel k v = .ok (encN v.toNat) := by
  have hstep : __kayo_fn_varint_encode_u64_fuel k v =
      __kayo_fn_varint_encode_loop_fuel k v [] := KayoProg.run_lift _ _
  rw [hstep]
  simpa only [List.nil_append] using encode_loop_fuel_timeout_or_encN k v []

private theorem decode_exact_encN (v : UInt64) :
    __kayo_fn_varint_decode_exact (encN v.toNat) = .ok (.ok v) := by
  obtain ⟨bs, henc, hdec⟩ := encode_decode_exact v
  rw [encode_u64_eq v] at henc
  cases henc
  exact hdec

theorem encode_decode_exact_roundtrip : law_encode_decode_exact_roundtrip := by
  intro v
  have eval_ok : ∀ k, __kayo_fn_varint_encode_u64_fuel k v = .ok (encN v.toNat) →
      __kayo_law_encode_decode_exact_roundtrip_fuel k __KayoHooks.empty v = .ok true := by
    intro k hk
    unfold __kayo_law_encode_decode_exact_roundtrip_fuel
    rw [hk]
    simp only [bind, Outcome.bind, decode_exact_encN v, KayoLift.kLift, pure]
    show Outcome.ok (v == v) = Outcome.ok true
    simp
  refine ⟨⟨10, eval_ok 10 (encode_u64_fuel_of_ge_ten 10 (by decide) v)⟩, fun k => ?_⟩
  dsimp only
  rcases encode_u64_fuel_timeout_or_encN k v with ht | hok
  · left
    unfold __kayo_law_encode_decode_exact_roundtrip_fuel
    rw [ht]
    rfl
  · exact Or.inr (eval_ok k hok)

theorem law_encode_decode_exact_roundtrip : KayoSpec.law_encode_decode_exact_roundtrip :=
  encode_decode_exact_roundtrip

/-- info: 'VarintProofs.hex_nibble_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_nibble_in_range

/-- info: 'VarintProofs.payload_fits_seven_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms payload_fits_seven_bits

/-- info: 'VarintProofs.continuation_bit_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuation_bit_boundary

/-- info: 'VarintProofs.terminating_byte_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminating_byte_unchanged

/-- info: 'VarintProofs.hex_nibble_upper_lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_nibble_upper_lower_eq

/-- info: 'VarintProofs.hex_nibble_digit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_nibble_digit_exact

/-- info: 'VarintProofs.hex_nibble_rejects_non_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_nibble_rejects_non_ascii

/-- info: 'VarintProofs.payload_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms payload_idempotent

/-- info: 'VarintProofs.encode_decode_exact_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_decode_exact_roundtrip

end VarintProofs

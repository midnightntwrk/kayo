import IrSpec.Main
import CoreIrProofs.Widths

open KayoSpec
open KayoSpec.IrSpec
namespace CoreIrProofs

theorem mask_u8_range : law_mask_u8_range := by
  intro x
  change (if decide (__kayo_fn_residue x 0 256 ≥ 0) then
    Outcome.ok (decide (__kayo_fn_residue x 0 256 < 256)) else .ok false) = _
  obtain ⟨lo, hi⟩ := residue_bounds x 0 256 (by decide)
  rw [ite_eq_left (decide_eq_true lo), decide_eq_true (show __kayo_fn_residue x 0 256 < 256 from hi)]

theorem mask_u16_range : law_mask_u16_range := by
  intro x
  change (if decide (__kayo_fn_residue x 0 65536 ≥ 0) then
    Outcome.ok (decide (__kayo_fn_residue x 0 65536 < 65536)) else .ok false) = _
  obtain ⟨lo, hi⟩ := residue_bounds x 0 65536 (by decide)
  rw [ite_eq_left (decide_eq_true lo), decide_eq_true (show __kayo_fn_residue x 0 65536 < 65536 from hi)]

theorem mask_u32_range : law_mask_u32_range := by
  intro x
  change (if decide (__kayo_fn_residue x 0 4294967296 ≥ 0) then
    Outcome.ok (decide (__kayo_fn_residue x 0 4294967296 < 4294967296)) else .ok false) = _
  obtain ⟨lo, hi⟩ := residue_bounds x 0 4294967296 (by decide)
  rw [ite_eq_left (decide_eq_true lo), decide_eq_true (show __kayo_fn_residue x 0 4294967296 < 4294967296 from hi)]

theorem mask_u64_range : law_mask_u64_range := by
  intro x
  change (if decide (__kayo_fn_residue x 0 18446744073709551616 ≥ 0) then
    Outcome.ok (decide (__kayo_fn_residue x 0 18446744073709551616 < 18446744073709551616)) else .ok false) = _
  obtain ⟨lo, hi⟩ := residue_bounds x 0 18446744073709551616 (by decide)
  rw [ite_eq_left (decide_eq_true lo), decide_eq_true (show __kayo_fn_residue x 0 18446744073709551616 < 18446744073709551616 from hi)]

theorem residue_idempotent_u8 : law_residue_idempotent_u8 := by
  intro x
  change Outcome.ok (__kayo_fn_residue (__kayo_fn_residue x 0 256) 0 256 ==
    __kayo_fn_residue x 0 256) = _
  simp [__kayo_fn_residue, Int.emod_emod_of_dvd x (by decide : (256 : Int) ∣ 256)]

theorem signed_i64_range : law_signed_i64_range := by
  intro x
  let y := __kayo_fn_residue x (-9223372036854775808) 18446744073709551616
  change (if decide (y ≥ -9223372036854775808) then
    Outcome.ok (decide (y ≤ 9223372036854775807)) else .ok false) = _
  obtain ⟨lo, hi⟩ := residue_bounds x (-9223372036854775808) 18446744073709551616 (by decide)
  rw [ite_eq_left (decide_eq_true lo), decide_eq_true (show y ≤ 9223372036854775807 by omega)]

theorem narrow_u64_to_u8 : law_narrow_u64_to_u8 := by
  intro x
  change Outcome.ok (__kayo_fn_residue (__kayo_fn_residue x 0 18446744073709551616) 0 256 ==
    __kayo_fn_residue x 0 256) = _
  simp [__kayo_fn_residue, Int.emod_emod_of_dvd x (by decide : (256 : Int) ∣ 18446744073709551616)]

theorem narrow_u32_to_u16 : law_narrow_u32_to_u16 := by
  intro x
  change Outcome.ok (__kayo_fn_residue (__kayo_fn_residue x 0 4294967296) 0 65536 ==
    __kayo_fn_residue x 0 65536) = _
  simp [__kayo_fn_residue, Int.emod_emod_of_dvd x (by decide : (65536 : Int) ∣ 4294967296)]

theorem narrow_u16_to_u8 : law_narrow_u16_to_u8 := by
  intro x
  change Outcome.ok (__kayo_fn_residue (__kayo_fn_residue x 0 65536) 0 256 ==
    __kayo_fn_residue x 0 256) = _
  simp [__kayo_fn_residue, Int.emod_emod_of_dvd x (by decide : (256 : Int) ∣ 65536)]

theorem euclidean_law : law_euclidean_reconstruction := by
  intro a b
  by_cases h : b = 0
  · subst b; rfl
  · simp [__kayo_law_euclidean_reconstruction, h, KayoInt.kDiv, KayoInt.kRem, KayoInt.kMul,
      KayoInt.kAdd, kayoCheckInt, bind, pure, Outcome.bind, KayoLift.kLift,
      Int.ediv_mul_add_emod, Int.emod_nonneg a h]

-- Checked exact-type wrappers discovered by `lake comparator` law verification.
theorem law_mask_u8_range : KayoSpec.IrSpec.law_mask_u8_range := mask_u8_range
theorem law_mask_u16_range : KayoSpec.IrSpec.law_mask_u16_range := mask_u16_range
theorem law_mask_u32_range : KayoSpec.IrSpec.law_mask_u32_range := mask_u32_range
theorem law_mask_u64_range : KayoSpec.IrSpec.law_mask_u64_range := mask_u64_range
theorem law_residue_idempotent_u8 : KayoSpec.IrSpec.law_residue_idempotent_u8 := residue_idempotent_u8
theorem law_signed_i64_range : KayoSpec.IrSpec.law_signed_i64_range := signed_i64_range
theorem law_narrow_u64_to_u8 : KayoSpec.IrSpec.law_narrow_u64_to_u8 := narrow_u64_to_u8
theorem law_narrow_u32_to_u16 : KayoSpec.IrSpec.law_narrow_u32_to_u16 := narrow_u32_to_u16
theorem law_narrow_u16_to_u8 : KayoSpec.IrSpec.law_narrow_u16_to_u8 := narrow_u16_to_u8
theorem law_euclidean_reconstruction : KayoSpec.IrSpec.law_euclidean_reconstruction := euclidean_law

end CoreIrProofs

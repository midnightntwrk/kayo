import Spec.Varint
import VarintProofs.Encode

set_option linter.unusedSimpArgs false

open KayoSpec
namespace VarintProofs

theorem kres_pure {α : Type} (a : α) : (pure a : KayoRes α) = .ok a := rfl
theorem kres_bind_ok {α β : Type} (a : α) (f : α → KayoRes β) :
    (KayoRes.ok a >>= f) = f a := rfl
theorem kres_bind_refused {α β : Type} (c : String) (f : α → KayoRes β) :
    (KayoRes.refused c >>= f) = .refused c := rfl
theorem kres_lift {α : Type} (r : KayoRes α) : (KayoLift.kLift r : KayoRes α) = r := rfl

theorem u64_beq (x y : UInt64) : (x == y) = decide (x.toNat = y.toNat) := by
  by_cases h : x = y
  · simp [h]
  · have : x.toNat ≠ y.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

theorem u8_beq (x y : UInt8) : (x == y) = decide (x.toNat = y.toNat) := by
  by_cases h : x = y
  · simp [h]
  · have : x.toNat ≠ y.toNat := fun e => h (UInt8.toNat_inj.mp e)
    simp [h, this]

theorem u64_add (a b : UInt64) :
    KayoInt.kAdd a b =
      if a.toNat + b.toNat ≤ 18446744073709551615 then .ok (UInt64.ofNat (a.toNat + b.toNat))
      else .refused "int-overflow" := by
  show (if a.toNat + b.toNat > 18446744073709551615 then _ else _) = _
  split <;> split <;> first | rfl | omega

theorem u64_mul (a b : UInt64) :
    KayoInt.kMul a b =
      if a.toNat * b.toNat ≤ 18446744073709551615 then .ok (UInt64.ofNat (a.toNat * b.toNat))
      else .refused "int-overflow" := by
  show (if a.toNat * b.toNat > 18446744073709551615 then _ else _) = _
  split <;> split <;> first | rfl | omega

theorem u64_toNat_ofNat {n : Nat} (h : n ≤ 18446744073709551615) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  omega

theorem payload_eq (b : UInt8) :
    __kayo_fn_varint_payload b =
      .ok (if 128 ≤ b.toNat then UInt8.ofNat (b.toNat - 128) else b) := by
  unfold __kayo_fn_varint_payload
  have e : (128 : UInt8).toNat = 128 := rfl
  by_cases h : 128 ≤ b.toNat
  · have h' : b ≥ 128 := UInt8.le_iff_toNat_le.mpr (by rw [e]; exact h)
    have hlt : ¬ b.toNat < 128 := by omega
    simp only [h', h, decide_true, ite_true]
    show (if b.toNat < 128 then _ else _) = _
    simp only [hlt, ite_false, e]
  · have h' : ¬ b ≥ 128 := fun c => h (by have := UInt8.le_iff_toNat_le.mp c; rw [e] at this; exact this)
    simp only [h', h, decide_false, ite_false]
    rfl

theorem decode_loop_nil (acc step mul : UInt64) :
    __kayo_fn_varint_decode_loop [] acc step mul = .ok (.error "truncated") := by
  rw [__kayo_fn_varint_decode_loop]
  rfl

theorem decode_loop_cons (b : UInt8) (rest : List UInt8) (acc step mul : UInt64)
    (hs : step.toNat ≤ 9) :
    __kayo_fn_varint_decode_loop (b :: rest) acc step mul =
      if step.toNat = 9 then
        if b.toNat = 0 then .ok (.error "non-canonical")
        else if 1 < b.toNat then .ok (.error "overflow")
        else if acc.toNat + 9223372036854775808 ≤ 18446744073709551615 then
          .ok (.ok (UInt64.ofNat (acc.toNat + 9223372036854775808), 10))
        else .refused "int-overflow"
      else if b.toNat < 128 then
        if 0 < step.toNat ∧ b.toNat = 0 then .ok (.error "non-canonical")
        else if b.toNat * mul.toNat ≤ 18446744073709551615 then
          if acc.toNat + b.toNat * mul.toNat ≤ 18446744073709551615 then
            .ok (.ok (UInt64.ofNat (acc.toNat + b.toNat * mul.toNat), UInt64.ofNat (step.toNat + 1)))
          else .refused "int-overflow"
        else .refused "int-overflow"
      else if (b.toNat - 128) * mul.toNat ≤ 18446744073709551615 then
        if acc.toNat + (b.toNat - 128) * mul.toNat ≤ 18446744073709551615 then
          if step.toNat = 8 then
            __kayo_fn_varint_decode_loop rest
              (UInt64.ofNat (acc.toNat + (b.toNat - 128) * mul.toNat))
              (UInt64.ofNat (step.toNat + 1)) 9223372036854775808
          else if mul.toNat * 128 ≤ 18446744073709551615 then
            __kayo_fn_varint_decode_loop rest
              (UInt64.ofNat (acc.toNat + (b.toNat - 128) * mul.toNat))
              (UInt64.ofNat (step.toNat + 1)) (UInt64.ofNat (mul.toNat * 128))
          else .refused "int-overflow"
        else .refused "int-overflow"
      else .refused "int-overflow" := by
  have e9 : (9 : UInt64).toNat = 9 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e128 : (128 : UInt64).toNat = 128 := rfl
  have e63 : (9223372036854775808 : UInt64).toNat = 9223372036854775808 := rfl
  have b0 : (0 : UInt8).toNat = 0 := rfl
  have b1 : (1 : UInt8).toNat = 1 := rfl
  have b128 : (128 : UInt8).toNat = 128 := rfl
  have hblt := b.toNat_lt
  have hb64 : (UInt64.ofNat b.toNat).toNat = b.toNat := u64_toNat_ofNat (by omega)
  have hp8 : (UInt8.ofNat (b.toNat - 128)).toNat = b.toNat - 128 := by
    rw [UInt8.toNat_ofNat']
    omega
  have hp64 : (UInt64.ofNat (b.toNat - 128)).toNat = b.toNat - 128 := u64_toNat_ofNat (by omega)
  have hstep : step.toNat + 1 ≤ 18446744073709551615 := by omega
  rw [__kayo_fn_varint_decode_loop]
  simp only [kres_pure, kres_lift, u64_beq, u8_beq, u64_add, u64_mul, payload_eq,
    __kayo_fn_varint_is_continuation, e9, e8, e1, e0, e128, e63, b0, b1, b128,
    decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    gt_iff_lt, ge_iff_le, hstep, ite_true, kres_bind_ok]
  by_cases h9 : step.toNat = 9
  · replace h9 := eq_true h9
    by_cases hb0 : b.toNat = 0
    · simp only [h9, hb0, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
    · by_cases hb1 : 1 < b.toNat
      · simp only [h9, hb0, hb1, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
      · by_cases ho : acc.toNat + 9223372036854775808 ≤ 18446744073709551615
        · simp only [h9, hb0, hb1, ho, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
        · simp only [h9, hb0, hb1, ho, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
  · by_cases hlt : b.toNat < 128
    · have hge : ¬ 128 ≤ b.toNat := by omega
      have hz' : (if 0 < step.toNat then KayoRes.ok (decide (b.toNat = 0)) else KayoRes.ok false) =
          KayoRes.ok (decide (0 < step.toNat ∧ b.toNat = 0)) := by
        by_cases hp : 0 < step.toNat
        · simp only [hp, ite_true, true_and]
        · simp only [hp, ite_false, false_and, decide_false]
      by_cases hz : 0 < step.toNat ∧ b.toNat = 0
      · replace hz := eq_true hz
        simp only [h9, hlt, hge, hz', hz, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
      · by_cases hm : b.toNat * mul.toNat ≤ 18446744073709551615
        · have hmn := u64_toNat_ofNat hm
          by_cases ha : acc.toNat + b.toNat * mul.toNat ≤ 18446744073709551615
          · simp only [h9, hlt, hge, hz', hz, hb64, hm, hmn, ha, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
          · simp only [h9, hlt, hge, hz', hz, hb64, hm, hmn, ha, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
        · simp only [h9, hlt, hge, hz', hz, hb64, hm, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
    · have hge : 128 ≤ b.toNat := by omega
      by_cases hm : (b.toNat - 128) * mul.toNat ≤ 18446744073709551615
      · have hmn := u64_toNat_ofNat hm
        by_cases ha : acc.toNat + (b.toNat - 128) * mul.toNat ≤ 18446744073709551615
        · by_cases h8 : step.toNat = 8
          · replace h8 := eq_true h8
            simp only [h9, hlt, hge, hp8, hp64, hm, hmn, ha, h8, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
          · by_cases hmu : mul.toNat * 128 ≤ 18446744073709551615
            · simp only [h9, hlt, hge, hp8, hp64, hm, hmn, ha, h8, hmu, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
            · simp only [h9, hlt, hge, hp8, hp64, hm, hmn, ha, h8, hmu, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
        · simp only [h9, hlt, hge, hp8, hp64, hm, hmn, ha, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, kres_bind_ok, kres_bind_refused]
      · simp only [h9, hlt, hge, hp8, hp64, hm, ite_true, ite_false, eq_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, kres_bind_ok, kres_bind_refused]

end VarintProofs

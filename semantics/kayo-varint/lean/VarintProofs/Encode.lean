import Spec.Varint
import Spec.VarintEqns

open KayoSpec
namespace VarintProofs

def encN (n : Nat) : List UInt8 :=
  if n / 128 = 0 then [UInt8.ofNat (n % 128)]
  else UInt8.ofNat (n % 128 + 128) :: encN (n / 128)
termination_by n
decreasing_by omega

theorem u64_div_128_eq_zero (v : UInt64) : (v / 128 == 0) = decide (v.toNat / 128 = 0) := by
  have h : (v / 128).toNat = v.toNat / 128 := UInt64.toNat_div v 128
  by_cases hz : v.toNat / 128 = 0
  · have : v / 128 = 0 := UInt64.toNat_inj.mp (by rw [h, hz]; rfl)
    simp [this, hz]
  · have : v / 128 ≠ 0 := fun e => hz (by rw [← h, e]; rfl)
    simp [this, hz]

theorem u8_low_add (n : Nat) :
    KayoInt.kAdd (UInt8.ofNat (n % 128)) (128 : UInt8) = .ok (UInt8.ofNat (n % 128 + 128)) := by
  have h : (UInt8.ofNat (n % 128)).toNat = n % 128 := by
    rw [UInt8.toNat_ofNat']
    omega
  have h128 : (128 : UInt8).toNat = 128 := rfl
  show (if (UInt8.ofNat (n % 128)).toNat + (128 : UInt8).toNat > 255 then _ else _) = _
  rw [h, h128]
  split
  · omega
  · rfl

theorem encode_loop_step (k : Nat) (v : UInt64) (acc : List UInt8) :
    __kayo_fn_varint_encode_loop_fuel (k + 1) v acc =
      if v.toNat / 128 = 0 then .ok (acc ++ [UInt8.ofNat (v.toNat % 128)])
      else __kayo_fn_varint_encode_loop_fuel k (v / 128)
        (acc ++ [UInt8.ofNat (v.toNat % 128 + 128)]) := by
  have hr : KayoInt.kRem v (128 : UInt64) = .ok (v % 128) := rfl
  have hd : KayoInt.kDiv v (128 : UInt64) = .ok (v / 128) := rfl
  have hm : (v % 128).toNat = v.toNat % 128 := UInt64.toNat_mod v 128
  rw [varint_encode_loop_succ]
  unfold __kayo_body_varint_encode_loop
  simp only [KayoProg.run_bind, KayoProg.run_kLift, KayoProg.run_pure, hr, hd, hm,
    u64_div_128_eq_zero, decide_eq_true_eq]
  split
  · rfl
  · simp only [KayoProg.run_bind, KayoProg.run_kLift, KayoProg.run_pure, u8_low_add,
      varint_encode_loop_request_run]

theorem encode_loop_fuel_eq : ∀ (k fuel : Nat) (v : UInt64) (acc : List UInt8),
    k ≤ fuel → v.toNat < 128 ^ (k + 1) →
    __kayo_fn_varint_encode_loop_fuel (fuel + 1) v acc = .ok (acc ++ encN v.toNat)
  | k, fuel, v, acc, hk, hv => by
    rw [encode_loop_step, encN]
    split
    · rfl
    · rename_i hne
      cases k with
      | zero => omega
      | succ k =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          have hd : (v / 128).toNat = v.toNat / 128 := UInt64.toNat_div v 128
          rw [encode_loop_fuel_eq k fuel (v / 128) _ (by omega)
            (by rw [hd]; rw [Nat.pow_succ] at hv; omega), hd, List.append_assoc]
          rfl

theorem encode_u64_eq (v : UInt64) : __kayo_fn_varint_encode_u64 v = .ok (encN v.toNat) := by
  have hv : v.toNat < 128 ^ (9 + 1) := Nat.lt_of_lt_of_le v.toNat_lt (by decide)
  have h := encode_loop_fuel_eq 9 4095 v [] (by decide) hv
  rw [List.nil_append] at h
  exact (KayoProg.run_lift _ _).trans h

end VarintProofs

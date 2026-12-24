import VarintProofs.Decode

set_option linter.unusedSimpArgs false

open KayoSpec
namespace VarintProofs

theorem val_join (a r q P : Nat) : a + r * P + q * (P * 128) = a + (r + 128 * q) * P := by
  rw [Nat.add_mul, Nat.mul_assoc 128, Nat.mul_comm 128 (q * P), Nat.mul_assoc q P 128]
  omega

theorem val_split (a n P : Nat) : a + n % 128 * P + n / 128 * (P * 128) = a + n * P := by
  rw [val_join, Nat.add_comm (n % 128), Nat.div_add_mod]

theorem pow9 : 128 ^ 9 = 9223372036854775808 := by decide

theorem decode_loop_enc (n : Nat) (rest : List UInt8) (acc step mul : UInt64)
    (hs : step.toNat ≤ 9) (hmul : mul.toNat = 128 ^ step.toNat)
    (hv : acc.toNat + n * 128 ^ step.toNat ≤ 18446744073709551615)
    (hpos : 0 < step.toNat → 0 < n) :
    __kayo_fn_varint_decode_loop (encN n ++ rest) acc step mul =
      .ok (.ok (UInt64.ofNat (acc.toNat + n * 128 ^ step.toNat),
        UInt64.ofNat (step.toNat + (encN n).length))) := by
  rw [encN]
  split
  · rename_i hq
    have hn : n % 128 = n := by omega
    have hb : (UInt8.ofNat (n % 128)).toNat = n := by
      rw [UInt8.toNat_ofNat']
      omega
    rw [List.singleton_append, decode_loop_cons _ _ _ _ _ hs]
    simp only [hb, hmul]
    by_cases h9 : step.toNat = 9
    · have hp : 128 ^ step.toNat = 9223372036854775808 := by rw [h9, pow9]
      rw [hp] at hv
      have hn1 : n = 1 := by
        have := hpos (by omega)
        omega
      subst hn1
      have ho : acc.toNat + 9223372036854775808 ≤ 18446744073709551615 := by omega
      simp only [eq_true h9, hp, ho, ite_true, ite_false, Nat.one_mul, Nat.lt_irrefl,
        Nat.succ_ne_zero, List.length_singleton]
      rw [h9]
      rfl
    · have hlt : n < 128 := by omega
      have hz : ¬ (0 < step.toNat ∧ n = 0) := fun h => by
        have := hpos h.1
        omega
      have hm : n * 128 ^ step.toNat ≤ 18446744073709551615 := by omega
      simp only [h9, hlt, hz, hm, hv, ite_true, ite_false, List.length_singleton]
  · rename_i hq
    have hb : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
      rw [UInt8.toNat_ofNat']
      omega
    have h128 : 128 ≤ n := by omega
    have hP : 128 * 128 ^ step.toNat ≤ n * 128 ^ step.toNat := Nat.mul_le_mul_right _ h128
    have hr : n % 128 * 128 ^ step.toNat ≤ n * 128 ^ step.toNat :=
      Nat.mul_le_mul_right _ (Nat.mod_le n 128)
    have h9 : ¬ step.toNat = 9 := fun h => by
      rw [h, pow9] at hv
      omega
    have hge : ¬ n % 128 + 128 < 128 := by omega
    have hm : n % 128 * 128 ^ step.toNat ≤ 18446744073709551615 := by omega
    have ha : acc.toNat + n % 128 * 128 ^ step.toNat ≤ 18446744073709551615 := by omega
    have hmu : 128 ^ step.toNat * 128 ≤ 18446744073709551615 := by omega
    have hacc := u64_toNat_ofNat ha
    have hstep : (UInt64.ofNat (step.toNat + 1)).toNat = step.toNat + 1 :=
      u64_toNat_ofNat (by omega)
    have key : ∀ mul' : UInt64, mul'.toNat = 128 ^ (step.toNat + 1) →
        __kayo_fn_varint_decode_loop (encN (n / 128) ++ rest)
          (UInt64.ofNat (acc.toNat + n % 128 * 128 ^ step.toNat))
          (UInt64.ofNat (step.toNat + 1)) mul' =
        .ok (.ok (UInt64.ofNat (acc.toNat + n * 128 ^ step.toNat),
          UInt64.ofNat (step.toNat + (UInt8.ofNat (n % 128 + 128) :: encN (n / 128)).length))) := by
      intro mul' hmul'
      have hsum : acc.toNat + n % 128 * 128 ^ step.toNat + n / 128 * 128 ^ (step.toNat + 1) =
          acc.toNat + n * 128 ^ step.toNat := by
        rw [Nat.pow_succ, val_split]
      rw [decode_loop_enc (n / 128) rest _ _ mul' (by rw [hstep]; omega) (by rw [hstep]; exact hmul')
        (by rw [hstep, hacc, hsum]; exact hv) (fun _ => by omega)]
      rw [hstep, hacc, hsum, List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    rw [List.cons_append, decode_loop_cons _ _ _ _ _ hs]
    simp only [hb, hmul, Nat.add_sub_cancel, h9, hge, hm, ha, hmu, ite_true, ite_false]
    split
    · rename_i h8
      exact key _ (by rw [h8]; exact pow9.symm)
    · exact key _ (by rw [u64_toNat_ofNat hmu, Nat.pow_succ])
termination_by n
decreasing_by omega

theorem decode_prefix_enc (n : Nat) (rest : List UInt8) (hn : n ≤ 18446744073709551615) :
    __kayo_fn_varint_decode_prefix (encN n ++ rest) =
      .ok (.ok (UInt64.ofNat n, UInt64.ofNat (encN n).length)) := by
  have h := decode_loop_enc n rest 0 0 1 (by decide) (by decide)
    (by
      show (0 : UInt64).toNat + n * 128 ^ (0 : UInt64).toNat ≤ _
      have e : (0 : UInt64).toNat = 0 := rfl
      rw [e]
      omega)
    (fun h => absurd h (by decide))
  have e : (0 : UInt64).toNat = 0 := rfl
  rw [e, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.zero_add] at h
  exact h

theorem encode_decode_prefix (v : UInt64) (rest : List UInt8) :
    ∃ bs, __kayo_fn_varint_encode_u64 v = .ok bs ∧
      __kayo_fn_varint_decode_prefix (bs ++ rest) = .ok (.ok (v, UInt64.ofNat bs.length)) := by
  refine ⟨encN v.toNat, encode_u64_eq v, ?_⟩
  have hv : v.toNat ≤ 18446744073709551615 := by
    have := v.toNat_lt
    omega
  rw [decode_prefix_enc _ rest hv, UInt64.ofNat_toNat]

theorem decode_exact_eq (bs : List UInt8) :
    __kayo_fn_varint_decode_exact bs =
      match __kayo_fn_varint_decode_prefix bs with
      | .ok (.ok (v, c)) =>
        if (c != UInt64.ofNat bs.length) = true then .ok (.error "trailing-bytes") else .ok (.ok v)
      | .ok (.error e) => .ok (.error e)
      | .refused s => .refused s := by
  unfold __kayo_fn_varint_decode_exact
  cases __kayo_fn_varint_decode_prefix bs with
  | refused s => rfl
  | ok r =>
    cases r with
    | error e => rfl
    | ok p =>
      obtain ⟨v, c⟩ := p
      show kayoFinishErr (if (c != UInt64.ofNat bs.length) = true then
        pure (Except.error "trailing-bytes") else pure (Except.ok v)) = _
      by_cases hc : (c != UInt64.ofNat bs.length) = true
      · simp only [hc, ite_true]
        rfl
      · simp only [hc, ite_false]
        rfl

theorem encode_decode_exact (v : UInt64) :
    ∃ bs, __kayo_fn_varint_encode_u64 v = .ok bs ∧
      __kayo_fn_varint_decode_exact bs = .ok (.ok v) := by
  refine ⟨encN v.toNat, encode_u64_eq v, ?_⟩
  have hv : v.toNat ≤ 18446744073709551615 := by
    have := v.toNat_lt
    omega
  have h := decode_prefix_enc v.toNat [] hv
  rw [List.append_nil, UInt64.ofNat_toNat] at h
  rw [decode_exact_eq, h]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]

/--
info: 'VarintProofs.encode_decode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms encode_decode_prefix

/--
info: 'VarintProofs.encode_decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms encode_decode_exact

end VarintProofs

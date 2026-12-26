import VarintProofs.Roundtrip

set_option linter.unusedSimpArgs false

open KayoSpec
namespace VarintProofs

theorem encN_small (b : UInt8) (h : b.toNat < 128) : encN b.toNat = [b] := by
  rw [encN]
  have hq : b.toNat / 128 = 0 := by omega
  have hr : b.toNat % 128 = b.toNat := by omega
  simp only [hq, hr, ite_true, UInt8.ofNat_toNat]

theorem encN_big (b : UInt8) (q : Nat) (h : 128 ≤ b.toNat) (hq : 0 < q) :
    encN (b.toNat - 128 + 128 * q) = b :: encN q := by
  rw [encN]
  have hb := b.toNat_lt
  have hd : (b.toNat - 128 + 128 * q) / 128 = q := by omega
  have hr : (b.toNat - 128 + 128 * q) % 128 + 128 = b.toNat := by omega
  have hne : ¬ q = 0 := by omega
  simp only [hd, hr, hne, ite_false, UInt8.ofNat_toNat]

private theorem decode_loop_guard {α : Type} {p : Prop} [Decidable p]
    {r : KayoRes α} {a : α} {msg : String} :
    (if p then r else .refused msg) = .ok a ↔ p ∧ r = .ok a := by
  split <;> simp_all

private theorem decode_loop_reject {α : Type} {p : Prop} [Decidable p]
    {r : KayoRes (Except String α)} {a : α} {msg : String} :
    (if p then KayoRes.ok (.error msg) else r) = .ok (.ok a) ↔ ¬p ∧ r = .ok (.ok a) := by
  split <;> simp_all

private theorem decode_loop_step {b : UInt8} {rest : List UInt8} {acc step mul v c : UInt64}
    (hs : step.toNat ≤ 9) (hmul : mul.toNat = 128 ^ step.toNat)
    (h : __kayo_fn_varint_decode_loop (b :: rest) acc step mul = .ok (.ok (v, c))) :
    (b.toNat < 128 ∧ (0 < step.toNat → 0 < b.toNat) ∧
      v.toNat = acc.toNat + b.toNat * 128 ^ step.toNat ∧ c.toNat = step.toNat + 1) ∨
    (128 ≤ b.toNat ∧ step.toNat < 9 ∧
      ∃ acc' step' : UInt64,
        acc'.toNat = acc.toNat + (b.toNat - 128) * 128 ^ step.toNat ∧
        step'.toNat = step.toNat + 1 ∧
        ∃ mul' : UInt64, mul'.toNat = 128 ^ (step.toNat + 1) ∧
          __kayo_fn_varint_decode_loop rest acc' step' mul' = .ok (.ok (v, c))) := by
  rw [decode_loop_cons _ _ _ _ _ hs] at h
  by_cases h9 : step.toNat = 9
  · rw [ite_eq_left h9] at h
    simp only [decode_loop_guard, decode_loop_reject, KayoRes.ok.injEq, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hb0, hb1, ha, rfl, rfl⟩ := h
    have hb : b.toNat = 1 := by omega
    left
    rw [hb, h9, pow9, Nat.one_mul, u64_toNat_ofNat ha]
    exact ⟨by decide, fun _ => by decide, rfl, rfl⟩
  · rw [ite_eq_right h9] at h
    have hstep : (UInt64.ofNat (step.toNat + 1)).toNat = step.toNat + 1 :=
      u64_toNat_ofNat (by omega)
    by_cases hlt : b.toNat < 128
    · rw [ite_eq_left hlt] at h
      simp only [decode_loop_guard, decode_loop_reject, KayoRes.ok.injEq, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨hz, _, ha, rfl, rfl⟩ := h
      exact .inl ⟨hlt, fun _ => by omega, by rw [u64_toNat_ofNat ha, hmul], hstep⟩
    · rw [ite_eq_right hlt] at h
      simp only [decode_loop_guard] at h
      obtain ⟨_, ha, h⟩ := h
      refine .inr ⟨Nat.le_of_not_lt hlt, by omega,
        UInt64.ofNat (acc.toNat + (b.toNat - 128) * mul.toNat), _, ?_, hstep, ?_⟩
      · rw [u64_toNat_ofNat ha, hmul]
      · by_cases h8 : step.toNat = 8
        · rw [ite_eq_left h8] at h
          exact ⟨9223372036854775808, by rw [h8]; exact pow9.symm, h⟩
        · rw [ite_eq_right h8] at h
          obtain ⟨hmu, h⟩ := decode_loop_guard.mp h
          exact ⟨_, by rw [u64_toNat_ofNat hmu, hmul, Nat.pow_succ], h⟩

theorem decode_loop_canonical : ∀ (bs : List UInt8) (acc step mul v c : UInt64),
    step.toNat ≤ 9 → mul.toNat = 128 ^ step.toNat →
    __kayo_fn_varint_decode_loop bs acc step mul = .ok (.ok (v, c)) →
    ∃ n rest, bs = encN n ++ rest ∧ v.toNat = acc.toNat + n * 128 ^ step.toNat ∧
      c.toNat = step.toNat + (encN n).length ∧ (0 < step.toNat → 0 < n)
  | [], acc, step, mul, v, c, _, _, h => by
    rw [decode_loop_nil] at h
    cases h
  | b :: rest, acc, step, mul, v, c, hs, hmul, h => by
    rcases decode_loop_step hs hmul h with ⟨hlt, hp, hv, hc⟩ |
      ⟨hge, hlt, acc', step', ha, hstep, mul', hm, h'⟩
    · have e := encN_small b hlt
      exact ⟨b.toNat, rest, by rw [e]; rfl, hv, by rw [e]; exact hc, hp⟩
    · obtain ⟨q, rest', hrest, hval, hc, hq⟩ :=
        decode_loop_canonical rest acc' step' mul' v c (by rw [hstep]; exact hlt)
          (by rw [hstep]; exact hm) h'
      rw [hstep] at hval hc hq
      rw [ha, Nat.pow_succ, val_join] at hval
      have hq0 := hq (Nat.succ_pos _)
      have e := encN_big b q hge hq0
      refine ⟨b.toNat - 128 + 128 * q, rest', by rw [e, hrest]; rfl, hval, ?_, fun _ => by omega⟩
      rw [hc, e, List.length_cons]
      omega

theorem decode_prefix_canonical (bs : List UInt8) (v c : UInt64)
    (h : __kayo_fn_varint_decode_prefix bs = .ok (.ok (v, c))) :
    ∃ enc rest, bs = enc ++ rest ∧ __kayo_fn_varint_encode_u64 v = .ok enc ∧
      c.toNat = enc.length := by
  have e : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨n, rest, hbs, hv, hc, _⟩ :=
    decode_loop_canonical bs 0 0 1 v c (by decide) (by decide) h
  rw [e, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at hv
  rw [e, Nat.zero_add] at hc
  exact ⟨encN n, rest, hbs, by rw [encode_u64_eq, hv], hc⟩

theorem decode_loop_never_refuses : ∀ (bs : List UInt8) (acc step mul : UInt64),
    step.toNat ≤ 9 → mul.toNat = 128 ^ step.toNat → acc.toNat < 128 ^ step.toNat →
    ∃ r, __kayo_fn_varint_decode_loop bs acc step mul = .ok r
  | [], acc, step, mul, _, _, _ => ⟨_, decode_loop_nil acc step mul⟩
  | b :: rest, acc, step, mul, hs, hmul, hacc => by
    rw [decode_loop_cons _ _ _ _ _ hs]
    by_cases h9 : step.toNat = 9
    · rw [h9, pow9] at hacc
      have ha : acc.toNat + 9223372036854775808 ≤ 18446744073709551615 := by omega
      rw [ite_eq_left h9, ite_eq_left ha]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    · rw [ite_eq_right h9]
      have hP : 128 ^ step.toNat ≤ 128 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have hP8 : 128 ^ 8 = 72057594037927936 := by decide
      have hsucc : 128 ^ (step.toNat + 1) = 128 ^ step.toNat * 128 := Nat.pow_succ _ _
      have fits (d : Nat) (hd : d ≤ 127) :
          d * mul.toNat ≤ 18446744073709551615 ∧
          acc.toNat + d * mul.toNat ≤ 18446744073709551615 ∧
          acc.toNat + d * mul.toNat < 128 ^ (step.toNat + 1) := by
        have := Nat.mul_le_mul_right mul.toNat hd
        omega
      by_cases hlt : b.toNat < 128
      · rw [ite_eq_left hlt]
        obtain ⟨hm, ha, _⟩ := fits b.toNat (Nat.le_of_lt_succ hlt)
        rw [ite_eq_left hm, ite_eq_left ha]
        split <;> exact ⟨_, rfl⟩
      · rw [ite_eq_right hlt]
        have hb := b.toNat_lt
        obtain ⟨hm, ha, hnext⟩ := fits (b.toNat - 128) (by omega)
        have hmu : mul.toNat * 128 ≤ 18446744073709551615 := by omega
        have hstep : (UInt64.ofNat (step.toNat + 1)).toNat = step.toNat + 1 :=
          u64_toNat_ofNat (by omega)
        rw [ite_eq_left hm, ite_eq_left ha, ite_eq_left hmu]
        have ih := decode_loop_never_refuses rest
          (UInt64.ofNat (acc.toNat + (b.toNat - 128) * mul.toNat))
          (UInt64.ofNat (step.toNat + 1)) (UInt64.ofNat (mul.toNat * 128))
          (by rw [hstep]; omega) (by rw [u64_toNat_ofNat hmu, hstep, hsucc, hmul])
          (by rw [u64_toNat_ofNat ha, hstep]; exact hnext)
        by_cases h8 : step.toNat = 8
        · rw [ite_eq_left h8]
          have he : UInt64.ofNat (mul.toNat * 128) = 9223372036854775808 := by
            rw [hmul, h8]
            rfl
          rw [he] at ih
          exact ih
        · rw [ite_eq_right h8]
          exact ih

/--
`__kayo_fn_varint_decode_prefix` returns `.ok` for every byte sequence.
A malformed sequence yields `.ok (.error _)` and never `.refused "int-overflow"`.
-/
theorem decode_prefix_never_refuses (bs : List UInt8) :
    ∃ r, __kayo_fn_varint_decode_prefix bs = .ok r :=
  decode_loop_never_refuses bs 0 0 1 (by decide) (by decide) (by decide)

/--
An accepted exact decoding is the canonical encoding of its value.

The precondition `bs.length ≤ 18446744073709551615` (`UInt64.size - 1`, that is `2^64 - 1`) is required.
`__kayo_fn_varint_decode_exact` compares the consumed byte count with `UInt64.ofNat bs.length`, which reduces `bs.length` modulo `2^64`.
For a longer `bs` the comparison can hold while unconsumed bytes remain, so the theorem does not extend to such a `bs`.
-/
theorem decode_exact_canonical (bs : List UInt8) (v : UInt64)
    (hlen : bs.length ≤ 18446744073709551615)
    (h : __kayo_fn_varint_decode_exact bs = .ok (.ok v)) :
    __kayo_fn_varint_encode_u64 v = .ok bs := by
  rw [decode_exact_eq] at h
  split at h
  · rename_i v' c hp
    split at h
    · cases h
    · rename_i hne
      simp only [KayoRes.ok.injEq, Except.ok.injEq] at h
      subst h
      obtain ⟨enc, rest, hbs, henc, hc⟩ := decode_prefix_canonical bs v' c hp
      have hceq : c = UInt64.ofNat bs.length := by
        simpa using hne
      rw [hceq, u64_toNat_ofNat hlen, hbs, List.length_append] at hc
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hbs, hrest, List.append_nil]
      exact henc
  · cases h
  · cases h

/--
Two accepted exact decodings of the same value are the same byte sequence.

Each length precondition is the `2^64 - 1` bound that `decode_exact_canonical` requires, because `UInt64.ofNat bs.length` reduces a longer length modulo `2^64`.
-/
theorem decode_exact_unique (bs bs' : List UInt8) (v : UInt64)
    (hlen : bs.length ≤ 18446744073709551615) (hlen' : bs'.length ≤ 18446744073709551615)
    (h : __kayo_fn_varint_decode_exact bs = .ok (.ok v))
    (h' : __kayo_fn_varint_decode_exact bs' = .ok (.ok v)) : bs = bs' := by
  have e := decode_exact_canonical bs v hlen h
  rw [decode_exact_canonical bs' v hlen' h'] at e
  cases e
  rfl

theorem encN_ne_nil (n : Nat) : encN n ≠ [] := by
  rw [encN]
  split <;> exact List.cons_ne_nil _ _

theorem encN_ne_zero (n : Nat) (h : 0 < n) : encN n ≠ [0] := by
  rw [encN]
  split
  · intro e
    have hb : (UInt8.ofNat (n % 128)).toNat = n % 128 := by
      rw [UInt8.toNat_ofNat']
      omega
    have e0 : (UInt8.ofNat (n % 128)).toNat = (0 : UInt8).toNat := by rw [List.cons.inj e |>.1]
    have z : (0 : UInt8).toNat = 0 := rfl
    rw [hb, z] at e0
    omega
  · intro e
    exact encN_ne_nil _ (List.cons.inj e).2

theorem encN_no_trailing_zero (n : Nat) (pre : List UInt8) (hpre : pre ≠ []) :
    encN n ≠ pre ++ [0] := by
  rw [encN]
  split
  · intro e
    have hl := congrArg List.length e
    rw [List.length_append, List.length_singleton, List.length_singleton] at hl
    exact hpre (List.eq_nil_of_length_eq_zero (by omega))
  · rename_i hq
    cases pre with
    | nil => exact absurd rfl hpre
    | cons p pre' =>
      intro e
      have e' := (List.cons.inj e).2
      cases pre' with
      | nil => exact encN_ne_zero (n / 128) (by omega) e'
      | cons p' pre'' => exact encN_no_trailing_zero (n / 128) (p' :: pre'') (List.cons_ne_nil _ _) e'
termination_by n
decreasing_by omega

theorem encode_no_trailing_zero (v : UInt64) (pre : List UInt8) (hpre : pre ≠ []) :
    __kayo_fn_varint_encode_u64 v ≠ .ok (pre ++ [0]) := by
  rw [encode_u64_eq]
  intro e
  exact encN_no_trailing_zero v.toNat pre hpre (Outcome.ok.inj e)

/--
Exact decoding does not accept a multi-byte sequence that ends in a zero byte.

The length precondition is the `2^64 - 1` bound that `decode_exact_canonical` requires, because `UInt64.ofNat bs.length` reduces a longer length modulo `2^64`.
-/
theorem decode_exact_rejects_trailing_zero (pre : List UInt8) (v : UInt64) (hpre : pre ≠ [])
    (hlen : (pre ++ [0]).length ≤ 18446744073709551615) :
    __kayo_fn_varint_decode_exact (pre ++ [0]) ≠ .ok (.ok v) := fun h =>
  encode_no_trailing_zero v pre hpre (decode_exact_canonical _ v hlen h)

/--
info: 'VarintProofs.decode_prefix_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_prefix_canonical

/--
info: 'VarintProofs.decode_prefix_never_refuses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_prefix_never_refuses

/--
info: 'VarintProofs.decode_exact_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_exact_canonical

/--
info: 'VarintProofs.decode_exact_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_exact_unique

/--
info: 'VarintProofs.encode_no_trailing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms encode_no_trailing_zero

/--
info: 'VarintProofs.decode_exact_rejects_trailing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_exact_rejects_trailing_zero

example : __kayo_fn_varint_decode_exact [0x80, 0x00] = .ok (.error "non-canonical") := rfl
example : __kayo_fn_varint_decode_exact [0x85, 0x00] = .ok (.error "non-canonical") := rfl
example :
    __kayo_fn_varint_decode_exact [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00] =
      .ok (.error "non-canonical") := rfl
example :
    __kayo_fn_varint_decode_exact [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02] =
      .ok (.error "overflow") := rfl
example : __kayo_fn_varint_decode_exact [0x05, 0x00] = .ok (.error "trailing-bytes") := rfl
example : __kayo_fn_varint_decode_exact [0x80] = .ok (.error "truncated") := rfl
example : __kayo_fn_varint_decode_exact [0xac, 0x02] = .ok (.ok 300) := rfl

end VarintProofs

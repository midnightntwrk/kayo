module
public import Spec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_varint_is_continuation (b : UInt8) : Bool :=
  (decide (b ≥ (128 : UInt8)))
@[expose] def __kayo_fn_varint_payload (b : UInt8) : KayoRes UInt8 :=
  (if (decide (b >= (128 : UInt8))) then (KayoLift.kLift (KayoInt.kSub b (128 : UInt8))) else (pure b))
def __kayo_fn_varint_decode_loop (bs : (List UInt8)) (acc : UInt64) (step : UInt64) (mul : UInt64) : KayoRes (Except String (UInt64 × UInt64)) :=
  (match bs with | [] => (pure (Except.error "truncated")) | (b :: rest) => (if (step == (9 : UInt64)) then (if (b == (0 : UInt8)) then (pure (Except.error "non-canonical")) else (if (decide (b > (1 : UInt8))) then (pure (Except.error "overflow")) else (do let __k_arg_1 ← (do let __k_t1_0 ← (KayoLift.kLift (KayoInt.kAdd acc (9223372036854775808 : UInt64))); pure (__k_t1_0, (10 : UInt64))); pure (Except.ok __k_arg_1)))) else (if (!(__kayo_fn_varint_is_continuation b)) then (do let __k_if_2 ← (if (decide (step > (0 : UInt64))) then (pure (b == (0 : UInt8))) else pure false); if __k_if_2 then (pure (Except.error "non-canonical")) else (do let __k_arg_6 ← (do let __k_t1_4 ← (do let __k_b_3 ← (KayoLift.kLift (KayoInt.kMul (UInt64.ofNat b.toNat) mul)); KayoLift.kLift (KayoInt.kAdd acc __k_b_3)); let __k_t2_5 ← (KayoLift.kLift (KayoInt.kAdd step (1 : UInt64))); pure (__k_t1_4, __k_t2_5)); pure (Except.ok __k_arg_6))) else (do let __k_lv_7 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); (let payload := __k_lv_7; (do let __k_lv_9 ← (do let __k_b_8 ← (KayoLift.kLift (KayoInt.kMul (UInt64.ofNat payload.toNat) mul)); KayoLift.kLift (KayoInt.kAdd acc __k_b_8)); (let next_acc := __k_lv_9; (do let __k_lv_10 ← (if (step == (8 : UInt64)) then (pure (9223372036854775808 : UInt64)) else (KayoLift.kLift (KayoInt.kMul mul (128 : UInt64)))); (let next_mul := __k_lv_10; (do let __k_arg_11 ← (KayoLift.kLift (KayoInt.kAdd step (1 : UInt64))); KayoLift.kLift (__kayo_fn_varint_decode_loop rest next_acc __k_arg_11 next_mul)))))))))))
@[expose] def __kayo_fn_varint_decode_prefix (bs : (List UInt8)) : KayoRes (Except String (UInt64 × UInt64)) :=
  (KayoLift.kLift (__kayo_fn_varint_decode_loop bs (0 : UInt64) (0 : UInt64) (1 : UInt64)))
@[expose] def __kayo_fn_varint_decode_exact (bs : (List UInt8)) : KayoRes (Except String UInt64) :=
  kayoFinishErr ((let total_len := (UInt64.ofNat (bs).length); (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_varint_decode_prefix bs)); kayoUnwrapErr __k_tr_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let val := __k_p1_3; (let consumed := __k_p2_4; (if (consumed != total_len) then (pure (Except.error "trailing-bytes")) else (pure (Except.ok val)))))))) : KayoErr String (Except String UInt64))
@[expose] section
inductive kayo_varint_encode_loopIn where
  | call_varint_encode_loop (v : UInt64) (acc : (List UInt8))
inductive kayo_varint_encode_loopOut where
  | ret_varint_encode_loop : (List UInt8) → kayo_varint_encode_loopOut
abbrev __kayo_req_varint_encode_loop {ε : Type} (v : UInt64) (acc : (List UInt8)) : KayoBody kayo_varint_encode_loopIn kayo_varint_encode_loopOut ε (List UInt8) :=
  KayoBody.bind (KayoBody.request (.call_varint_encode_loop v acc)) fun
    | .ret_varint_encode_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_varint_encode_loop (v : UInt64) (acc : (List UInt8)) : KayoBody kayo_varint_encode_loopIn kayo_varint_encode_loopOut Empty (List UInt8) :=
  (do let __k_lv_1 ← (do let __k_w0_0 ← (KayoLift.kLift (KayoInt.kRem v (128 : UInt64))); pure (UInt8.ofNat __k_w0_0.toNat)); (let low := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (KayoInt.kDiv v (128 : UInt64))); (let next := __k_lv_2; (if (next == (0 : UInt64)) then (pure (acc ++ [low])) else (do let __k_arg_4 ← (do let __k_e_3 ← (KayoLift.kLift (KayoInt.kAdd low (128 : UInt8))); pure (acc ++ [__k_e_3])); (__kayo_req_varint_encode_loop next __k_arg_4)))))))
def kayo_varint_encode_loop_body : kayo_varint_encode_loopIn → KayoBody kayo_varint_encode_loopIn kayo_varint_encode_loopOut Empty kayo_varint_encode_loopOut
  | .call_varint_encode_loop v acc => do let v ← __kayo_body_varint_encode_loop v acc; pure (.ret_varint_encode_loop v)
def kayo_varint_encode_loop_step (r : kayo_varint_encode_loopIn → Outcome kayo_varint_encode_loopOut) (s : kayo_varint_encode_loopIn) := (kayo_varint_encode_loop_body s).run r
theorem kayo_varint_encode_loop_fuel_mono : FuelMono (runFuel kayo_varint_encode_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_varint_encode_loop_body)
def __kayo_fn_varint_encode_loop_fuel (fuel : Nat) (v : UInt64) (acc : (List UInt8)) : Outcome (List UInt8) := do
  match ← runFuel kayo_varint_encode_loop_step fuel (.call_varint_encode_loop v acc) with
  | .ret_varint_encode_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_varint_encode_loop := @__kayo_fn_varint_encode_loop_fuel
def __kayo_fn_varint_encode_loop (v : UInt64) (acc : (List UInt8)) : Outcome (List UInt8) := __kayo_fn_varint_encode_loop_fuel defaultFuel v acc
end
@[expose] def __kayo_fn_varint_encode_u64 (v : UInt64) : Outcome (List UInt8) :=
  ((KayoBody.lift (__kayo_fn_varint_encode_loop v ([] : List UInt8))) : KayoBody Unit Unit Empty (List UInt8)).run (fun _ => .timeout)
@[expose] def __kayo_fn_varint_encode_u64_fuel (__kayo_fuel : Nat) (v : UInt64) : Outcome (List UInt8) :=
  ((KayoBody.lift (__kayo_fn_varint_encode_loop_fuel __kayo_fuel v ([] : List UInt8))) : KayoBody Unit Unit Empty (List UInt8)).run (fun _ => .timeout)
@[expose] def __kayo_fn_varint_nibble_hex (n : UInt8) : String :=
  (match n with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | 10 => "a" | 11 => "b" | 12 => "c" | 13 => "d" | 14 => "e" | _ => "f")
@[expose] def __kayo_fn_varint_format_hex (bs : (List UInt8)) : KayoRes String :=
  (match bs with | [] => (pure "") | (b :: rest) => (do let __k_a_4 ← (do let __k_a_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv b (16 : UInt8))); pure (__kayo_fn_varint_nibble_hex __k_arg_0)); let __k_b_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kRem b (16 : UInt8))); pure (__kayo_fn_varint_nibble_hex __k_arg_2)); pure (KayoConcat.kConcat __k_a_1 __k_b_3)); let __k_b_5 ← (KayoLift.kLift (__kayo_fn_varint_format_hex rest)); pure (KayoConcat.kConcat __k_a_4 __k_b_5)))
@[expose] def __kayo_fn_varint_hex_nibble (b : UInt8) : KayoRes (Option UInt8) :=
  (do let __k_if_0 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_0 then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub b (48 : UInt8))); pure (Option.some __k_arg_1)) else (do let __k_if_2 ← (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (70 : UInt8)))) else pure false); if __k_if_2 then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub b (55 : UInt8))); pure (Option.some __k_arg_3)) else (do let __k_if_4 ← (if (decide (b >= (97 : UInt8))) then (pure (decide (b <= (102 : UInt8)))) else pure false); if __k_if_4 then (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub b (87 : UInt8))); pure (Option.some __k_arg_5)) else (pure Option.none))))
@[expose] section
inductive kayo_varint_parse_hex_loopIn where
  | call_varint_parse_hex_loop (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8))
inductive kayo_varint_parse_hex_loopOut where
  | ret_varint_parse_hex_loop : (Except String (List UInt8)) → kayo_varint_parse_hex_loopOut
abbrev __kayo_req_varint_parse_hex_loop {ε : Type} (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) : KayoBody kayo_varint_parse_hex_loopIn kayo_varint_parse_hex_loopOut ε (Except String (List UInt8)) :=
  KayoBody.bind (KayoBody.request (.call_varint_parse_hex_loop s idx len acc)) fun
    | .ret_varint_parse_hex_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_varint_parse_hex_loop (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) : KayoBody kayo_varint_parse_hex_loopIn kayo_varint_parse_hex_loopOut Empty (Except String (List UInt8)) :=
  (if (decide (idx >= len)) then (pure (Except.ok acc)) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | Option.none => (pure (Except.error "invalid-hex")) | (Option.some b0) => (do let __k_if_1 ← (if (b0 == (32 : UInt8)) then pure true else (pure (b0 == (95 : UInt8)))); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_varint_parse_hex_loop s __k_arg_2 len acc)) else (do let __k_scrut_4 ← (do let __k_i_3 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); pure (kayoStrByteAt s __k_i_3)); (match __k_scrut_4 with | Option.none => (pure (Except.error "invalid-hex")) | (Option.some b1) => (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b0)); (match __k_scrut_5 with | Option.none => (pure (Except.error "invalid-hex")) | (Option.some hi) => (do let __k_scrut_6 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b1)); (match __k_scrut_6 with | Option.none => (pure (Except.error "invalid-hex")) | (Option.some lo) => (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd idx (2 : UInt64))); let __k_arg_10 ← (do let __k_e_9 ← (do let __k_a_8 ← (KayoLift.kLift (KayoInt.kMul hi (16 : UInt8))); KayoLift.kLift (KayoInt.kAdd __k_a_8 lo)); pure (acc ++ [__k_e_9])); (__kayo_req_varint_parse_hex_loop s __k_arg_7 len __k_arg_10))))))))))))
def kayo_varint_parse_hex_loop_body : kayo_varint_parse_hex_loopIn → KayoBody kayo_varint_parse_hex_loopIn kayo_varint_parse_hex_loopOut Empty kayo_varint_parse_hex_loopOut
  | .call_varint_parse_hex_loop s idx len acc => do let v ← __kayo_body_varint_parse_hex_loop s idx len acc; pure (.ret_varint_parse_hex_loop v)
def kayo_varint_parse_hex_loop_step (r : kayo_varint_parse_hex_loopIn → Outcome kayo_varint_parse_hex_loopOut) (s : kayo_varint_parse_hex_loopIn) := (kayo_varint_parse_hex_loop_body s).run r
theorem kayo_varint_parse_hex_loop_fuel_mono : FuelMono (runFuel kayo_varint_parse_hex_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_varint_parse_hex_loop_body)
def __kayo_fn_varint_parse_hex_loop_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) : Outcome (Except String (List UInt8)) := do
  match ← runFuel kayo_varint_parse_hex_loop_step fuel (.call_varint_parse_hex_loop s idx len acc) with
  | .ret_varint_parse_hex_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_varint_parse_hex_loop := @__kayo_fn_varint_parse_hex_loop_fuel
def __kayo_fn_varint_parse_hex_loop (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) : Outcome (Except String (List UInt8)) := __kayo_fn_varint_parse_hex_loop_fuel defaultFuel s idx len acc
end
@[expose] def __kayo_fn_varint_parse_hex (s : String) : Outcome (Except String (List UInt8)) :=
  ((KayoBody.lift (__kayo_fn_varint_parse_hex_loop s (0 : UInt64) (UInt64.ofNat (s).utf8ByteSize) ([] : List UInt8))) : KayoBody Unit Unit Empty (Except String (List UInt8))).run (fun _ => .timeout)
@[expose] section
inductive kayo_varint_parse_u64_loopIn where
  | call_varint_parse_u64_loop (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64)
inductive kayo_varint_parse_u64_loopOut where
  | ret_varint_parse_u64_loop : (Except String UInt64) → kayo_varint_parse_u64_loopOut
abbrev __kayo_req_varint_parse_u64_loop {ε : Type} (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) : KayoBody kayo_varint_parse_u64_loopIn kayo_varint_parse_u64_loopOut ε (Except String UInt64) :=
  KayoBody.bind (KayoBody.request (.call_varint_parse_u64_loop s idx len acc)) fun
    | .ret_varint_parse_u64_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_varint_parse_u64_loop (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) : KayoBody kayo_varint_parse_u64_loopIn kayo_varint_parse_u64_loopOut Empty (Except String UInt64) :=
  (if (decide (idx >= len)) then (pure (Except.ok acc)) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | Option.none => (pure (Except.error "invalid-number")) | (Option.some b) => (do let __k_if_1 ← (if (decide (b < (48 : UInt8))) then pure true else (pure (decide (b > (57 : UInt8))))); if __k_if_1 then (pure (Except.error "invalid-number")) else (do let __k_lv_3 ← (do let __k_w0_2 ← (KayoLift.kLift (KayoInt.kSub b (48 : UInt8))); pure (UInt64.ofNat __k_w0_2.toNat)); (let digit := __k_lv_3; (do let __k_if_4 ← (if (decide (acc > (1844674407370955161 : UInt64))) then pure true else (if (acc == (1844674407370955161 : UInt64)) then (pure (decide (digit > (5 : UInt64)))) else pure false)); if __k_if_4 then (pure (Except.error "overflow")) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_7 ← (do let __k_a_6 ← (KayoLift.kLift (KayoInt.kMul acc (10 : UInt64))); KayoLift.kLift (KayoInt.kAdd __k_a_6 digit)); (__kayo_req_varint_parse_u64_loop s __k_arg_5 len __k_arg_7)))))))))
def kayo_varint_parse_u64_loop_body : kayo_varint_parse_u64_loopIn → KayoBody kayo_varint_parse_u64_loopIn kayo_varint_parse_u64_loopOut Empty kayo_varint_parse_u64_loopOut
  | .call_varint_parse_u64_loop s idx len acc => do let v ← __kayo_body_varint_parse_u64_loop s idx len acc; pure (.ret_varint_parse_u64_loop v)
def kayo_varint_parse_u64_loop_step (r : kayo_varint_parse_u64_loopIn → Outcome kayo_varint_parse_u64_loopOut) (s : kayo_varint_parse_u64_loopIn) := (kayo_varint_parse_u64_loop_body s).run r
theorem kayo_varint_parse_u64_loop_fuel_mono : FuelMono (runFuel kayo_varint_parse_u64_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_varint_parse_u64_loop_body)
def __kayo_fn_varint_parse_u64_loop_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) : Outcome (Except String UInt64) := do
  match ← runFuel kayo_varint_parse_u64_loop_step fuel (.call_varint_parse_u64_loop s idx len acc) with
  | .ret_varint_parse_u64_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_varint_parse_u64_loop := @__kayo_fn_varint_parse_u64_loop_fuel
def __kayo_fn_varint_parse_u64_loop (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) : Outcome (Except String UInt64) := __kayo_fn_varint_parse_u64_loop_fuel defaultFuel s idx len acc
end
@[expose] def __kayo_fn_varint_parse_u64 (s : String) : Outcome (Except String UInt64) :=
  ((let len := (UInt64.ofNat (s).utf8ByteSize); (if (len == (0 : UInt64)) then (pure (Except.error "invalid-number")) else (KayoBody.lift (__kayo_fn_varint_parse_u64_loop s (0 : UInt64) len (0 : UInt64))))) : KayoBody Unit Unit Empty (Except String UInt64)).run (fun _ => .timeout)

theorem varint_encode_loop_raw_succ (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_encode_loop_step (__k + 1) (.call_varint_encode_loop v acc) =
      tagOutcome kayo_varint_encode_loopOut.ret_varint_encode_loop (KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) kayo_varint_encode_loopOut.ret_varint_encode_loop

theorem varint_encode_loop_succ (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    __kayo_fn_varint_encode_loop_fuel (__k + 1) v acc = KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) := by
  unfold __kayo_fn_varint_encode_loop_fuel
  rw [varint_encode_loop_raw_succ]
  cases KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) <;> rfl

theorem varint_encode_loop_dispatch (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_encode_loop_step __k (.call_varint_encode_loop v acc) = tagOutcome kayo_varint_encode_loopOut.ret_varint_encode_loop (__kayo_fn_varint_encode_loop_fuel __k v acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varint_encode_loop_raw_succ, varint_encode_loop_succ]

theorem varint_encode_loop_request_eval {ε : Type} (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    KayoProg.eval (__kayo_req_varint_encode_loop (ε := ε) v acc) (runFuel kayo_varint_encode_loop_step __k) =
      match __kayo_fn_varint_encode_loop_fuel __k v acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varint_encode_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varint_encode_loop_dispatch]
  cases __kayo_fn_varint_encode_loop_fuel __k v acc <;> rfl

theorem varint_encode_loop_request_run (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    KayoProg.run (__kayo_req_varint_encode_loop (ε := Empty) v acc) (runFuel kayo_varint_encode_loop_step __k) = __kayo_fn_varint_encode_loop_fuel __k v acc := by
  unfold KayoProg.run
  rw [varint_encode_loop_request_eval]
  cases __kayo_fn_varint_encode_loop_fuel __k v acc <;> rfl

end KayoSpec

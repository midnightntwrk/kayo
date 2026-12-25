module
public import Spec.Types
public import Spec.Ast
public import Spec.Syntax
public import Spec.Varint

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_eval_stmts (ss : (List VarintStmt)) (acc : String) : Outcome (Except String String) :=
  (KayoBody.finish ((match ss with | [] => (pure (Except.ok acc)) | ((VarintStmt.Decode hex_lit) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_varint_parse_hex (kayoStrUnescapeLit hex_lit))); KayoBody.err __k_tr_0); (let bs := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_varint_decode_exact bs)); KayoBody.err __k_tr_2); (let val := __k_lv_3; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat (KayoConcat.kConcat acc (toString (val : UInt64))) ";"))))))) | ((VarintStmt.Prefix hex_lit) :: rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_varint_parse_hex (kayoStrUnescapeLit hex_lit))); KayoBody.err __k_tr_4); (let bs := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoLift.kLift (__kayo_fn_varint_decode_prefix bs)); KayoBody.err __k_tr_6); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let val := __k_p1_8; (let consumed := __k_p2_9; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat acc (toString (val : UInt64))) ":") (toString (consumed : UInt64))) ";"))))))))) | ((VarintStmt.Encode num_lit) :: rest) => (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_varint_parse_u64 num_lit)); KayoBody.err __k_tr_10); (let val := __k_lv_11; (do let __k_lv_13 ← (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_varint_encode_u64 val)); KayoLift.kLift (__kayo_fn_varint_format_hex __k_arg_12)); (let hex := __k_lv_13; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat (KayoConcat.kConcat acc hex) ";"))))))) | ((VarintStmt.Roundtrip num_lit) :: rest) => (do let __k_lv_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_varint_parse_u64 num_lit)); KayoBody.err __k_tr_14); (let val := __k_lv_15; (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_varint_encode_u64 val)); (let enc := __k_lv_16; (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoLift.kLift (__kayo_fn_varint_decode_exact enc)); KayoBody.err __k_tr_17); (let dec := __k_lv_18; (if (dec == val) then (do let __k_arg_23 ← (do let __k_a_22 ← (do let __k_a_21 ← (do let __k_a_20 ← (do let __k_b_19 ← (KayoLift.kLift (__kayo_fn_varint_format_hex enc)); pure (KayoConcat.kConcat acc __k_b_19)); pure (KayoConcat.kConcat __k_a_20 "=")); pure (KayoConcat.kConcat __k_a_21 (toString (dec : UInt64)))); pure (KayoConcat.kConcat __k_a_22 ";")); KayoBody.lift (__kayo_fn_eval_stmts rest __k_arg_23)) else (pure (Except.error "roundtrip-mismatch")))))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_varint_case (src : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_VarintCase_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some (VarintDoc.Doc ss)) => (KayoBody.lift (__kayo_fn_eval_stmts ss "")))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_hex_nibble_in_range (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b)); (match __k_scrut_0 with | (Option.some n) => (pure (decide (n < (16 : UInt8)))) | Option.none => (pure true)))

def law_hex_nibble_in_range : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_in_range __KayoHooks.empty b = Outcome.ok true

def __kayo_law_payload_fits_seven_bits (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); pure (decide (__k_cmp_0 < (128 : UInt8))))

def law_payload_fits_seven_bits : Prop :=
  ∀ (b : UInt8), __kayo_law_payload_fits_seven_bits __KayoHooks.empty b = Outcome.ok true

def __kayo_law_continuation_bit_boundary (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (__kayo_fn_varint_is_continuation b) then (if (decide (b >= (128 : UInt8))) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kSub b (128 : UInt8))); pure (__k_cmp_0 == __k_cmp_1)) else pure false) else pure true)

def law_continuation_bit_boundary : Prop :=
  ∀ (b : UInt8), __kayo_law_continuation_bit_boundary __KayoHooks.empty b = Outcome.ok true

def __kayo_law_terminating_byte_unchanged (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (!(__kayo_fn_varint_is_continuation b)) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); pure (__k_cmp_0 == b)) else pure true)

def law_terminating_byte_unchanged : Prop :=
  ∀ (b : UInt8), __kayo_law_terminating_byte_unchanged __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_upper_lower_eq (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (70 : UInt8)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b)); let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd b (32 : UInt8))); KayoLift.kLift (__kayo_fn_varint_hex_nibble __k_arg_2)); pure (__k_cmp_1 == __k_cmp_3)) else pure true)

def law_hex_nibble_upper_lower_eq : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_upper_lower_eq __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_digit_exact (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b)); let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub b (48 : UInt8))); pure (Option.some __k_arg_2)); pure (__k_cmp_1 == __k_cmp_3)) else pure true)

def law_hex_nibble_digit_exact : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_digit_exact __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_rejects_non_ascii (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (decide (b >= (128 : UInt8))) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_varint_hex_nibble b)); pure (__k_cmp_0 == Option.none)) else pure true)

def law_hex_nibble_rejects_non_ascii : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_rejects_non_ascii __KayoHooks.empty b = Outcome.ok true

def __kayo_law_payload_idempotent (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); KayoLift.kLift (__kayo_fn_varint_payload __k_arg_0)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_varint_payload b)); pure (__k_cmp_1 == __k_cmp_2))

def law_payload_idempotent : Prop :=
  ∀ (b : UInt8), __kayo_law_payload_idempotent __KayoHooks.empty b = Outcome.ok true

def __kayo_law_encode_decode_exact_roundtrip_fuel (__kayo_fuel : Nat) (__kayo_hooks : __KayoHooks) (v : UInt64) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (__kayo_fn_varint_encode_u64_fuel __kayo_fuel v); KayoLift.kLift (__kayo_fn_varint_decode_exact __k_arg_0)); pure (__k_cmp_1 == (Except.ok v)))

def __kayo_law_encode_decode_exact_roundtrip (__kayo_hooks : __KayoHooks) (v : UInt64) : Outcome Bool :=
  __kayo_law_encode_decode_exact_roundtrip_fuel defaultFuel __kayo_hooks v

def law_encode_decode_exact_roundtrip : Prop :=
  ∀ (v : UInt64), FuelLawValid (fun __kayo_fuel => __kayo_law_encode_decode_exact_roundtrip_fuel __kayo_fuel __KayoHooks.empty v)

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_as_0 ← (do let __k_cmp_1 ← (__kayo_fn_eval_varint_case "decode \"00\""); pure (__k_cmp_1 == (Except.ok "0;"))); if __k_as_0 then (do let __k_as_2 ← (do let __k_cmp_3 ← (__kayo_fn_eval_varint_case "decode \"ac 02\""); pure (__k_cmp_3 == (Except.ok "300;"))); if __k_as_2 then (do let __k_as_4 ← (do let __k_cmp_5 ← (__kayo_fn_eval_varint_case "decode \"85 00\""); pure (__k_cmp_5 == (Except.error "non-canonical"))); if __k_as_4 then (do let __k_as_6 ← (do let __k_cmp_7 ← (__kayo_fn_eval_varint_case "decode \"05 00\""); pure (__k_cmp_7 == (Except.error "trailing-bytes"))); if __k_as_6 then (do let __k_as_8 ← (do let __k_cmp_9 ← (__kayo_fn_eval_varint_case "decode \"80\""); pure (__k_cmp_9 == (Except.error "truncated"))); if __k_as_8 then (do let __k_as_10 ← (do let __k_cmp_11 ← (__kayo_fn_eval_varint_case "decode \"ff ff ff ff ff ff ff ff ff 02\""); pure (__k_cmp_11 == (Except.error "overflow"))); if __k_as_10 then (do let __k_as_12 ← (do let __k_cmp_13 ← (__kayo_fn_eval_varint_case "roundtrip 18446744073709551615"); pure (__k_cmp_13 == (Except.ok "ffffffffffffffffff01=18446744073709551615;"))); if __k_as_12 then (do let __k_as_14 ← (do let __k_cmp_15 ← (__kayo_fn_eval_varint_case "bad syntax"); pure (__k_cmp_15 == (Except.error "parse-error"))); if __k_as_14 then (pure ()) else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed")
  kayoFormatOutcome res


end KayoSpec

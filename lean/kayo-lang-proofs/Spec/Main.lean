module
public import Spec.Types
public import Spec.Ast
public import Spec.Syntax
public import Spec.Helpers
public import Spec.Check
public import Spec.EvalBase
public import Spec.Eval
meta import Lean.Elab.Command

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_fn_parse_kayo_modules (srcs : (List (String × String))) : KayoRes (Except String (List (String × KProgram))) :=
  kayoFinishErr ((match srcs with | [] => (do let __k_ok_0 ← (pure ([] : List (String × KProgram))); pure (Except.ok __k_ok_0)) | ((name, src) :: rest) => (do let __k_scrut_2 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_2 with | Option.none => (do let __k_er_3 ← (pure "parse-error"); pure (Except.error __k_er_3)) | (Option.some prog) => (do let __k_ok_4 ← (do let __k_a_5 ← (do let __k_el_7 ← (do let __k_t1_8 ← (pure name); let __k_t2_9 ← (pure prog); pure (__k_t1_8, __k_t2_9)); pure [__k_el_7]); let __k_b_6 ← (do let __k_tr_10 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules rest)); kayoUnwrapErr __k_tr_10); pure (__k_a_5 ++ __k_b_6)); pure (Except.ok __k_ok_4))))) : KayoErr String (Except String (List (String × KProgram))))
@[expose] def __kayo_fn_check_kayo_modules (srcs : (List (String × String))) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules srcs)); KayoBody.err __k_tr_0); (let mods := __k_lv_2; (do let __k_lv_5 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_module_imports mods)); KayoBody.err __k_tr_3); (do let __k_ok_6 ← (pure "ok"); pure (Except.ok __k_ok_6))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_scrut_1 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_1 with | Option.none => (do let __k_er_2 ← (pure "parse-error"); pure (Except.error __k_er_2)) | (Option.some prog) => (do let __k_lv_5 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_3); (do let __k_ok_6 ← (pure "ok"); pure (Except.ok __k_ok_6))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_scrut_1 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_1 with | Option.none => (do let __k_er_2 ← (pure "parse-error"); pure (Except.error __k_er_2)) | (Option.some prog) => (do let __k_lv_5 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_3); (let checked := __k_lv_5; (do let __k_lv_8 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_eval_program_ast checked)); KayoBody.err __k_tr_6); (let val := __k_lv_8; (do let __k_ok_9 ← (KayoBody.lift (__kayo_fn_format_val val)); pure (Except.ok __k_ok_9)))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parse_kayo_ok (src : String) : Bool :=
  Id.run ((do let __k_scrut_1 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_1 with | (Option.some _) => (pure true) | Option.none => (pure false))) : Id Bool)
def __kayo_law_kayo_u8_mask_in_bounds (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_l_2 ← (pure n); let __k_r_3 ← (pure 0); pure (decide (__k_l_2 >= __k_r_3))); if __k_sc_1 then (do let __k_l_4 ← (pure n); let __k_r_5 ← (pure 255); pure (decide (__k_l_4 <= __k_r_5))) else pure false); if __k_sc_0 then (do let __k_l_6 ← (do let __k_a_8 ← (pure n); let __k_b_9 ← (pure (256 : Int)); KayoLift.kLift (KayoInt.kRem __k_a_8 __k_b_9)); let __k_r_7 ← (pure n); pure (__k_l_6 == __k_r_7)) else pure true)

def law_kayo_u8_mask_in_bounds : Prop :=
  ∀ (n : Int), __kayo_law_kayo_u8_mask_in_bounds __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_euclid_rem_nonneg (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_l_1 ← (do let __k_a_3 ← (pure n); let __k_b_4 ← (pure (256 : Int)); KayoLift.kLift (KayoInt.kRem __k_a_3 __k_b_4)); let __k_r_2 ← (pure 0); pure (decide (__k_l_1 >= __k_r_2))); if __k_sc_0 then (do let __k_l_5 ← (do let __k_a_7 ← (pure n); let __k_b_8 ← (pure (256 : Int)); KayoLift.kLift (KayoInt.kRem __k_a_7 __k_b_8)); let __k_r_6 ← (pure 256); pure (decide (__k_l_5 < __k_r_6))) else pure false)

def law_kayo_euclid_rem_nonneg : Prop :=
  ∀ (n : Int), __kayo_law_kayo_euclid_rem_nonneg __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_trunc_rem_sign (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_l_1 ← (pure n); let __k_r_2 ← (pure 0); pure (decide (__k_l_1 < __k_r_2))); if __k_sc_0 then (do let __k_l_3 ← (do let __k_w0_5 ← (pure n); let __k_w1_6 ← (pure (2 : Int)); KayoLift.kLift (KayoInt.kTruncRem __k_w0_5 __k_w1_6)); let __k_r_4 ← (pure 0); pure (decide (__k_l_3 <= __k_r_4))) else pure true)

def law_kayo_trunc_rem_sign : Prop :=
  ∀ (n : Int), __kayo_law_kayo_trunc_rem_sign __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_idempotent_u8 (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_l_0 ← (do let __k_arg_2 ← (do let __k_arg_4 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_euclid_mod n __k_arg_4)); let __k_arg_5 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_2 __k_arg_5)); let __k_r_1 ← (do let __k_arg_7 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_euclid_mod n __k_arg_7)); pure (__k_l_0 == __k_r_1))

def law_kayo_mask_idempotent_u8 : Prop :=
  ∀ (n : Int), __kayo_law_kayo_mask_idempotent_u8 __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_matches_wrapping_u64 (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_sc_2 ← (do let __k_sc_3 ← (do let __k_l_4 ← (pure a); let __k_r_5 ← (pure 0); pure (decide (__k_l_4 >= __k_r_5))); if __k_sc_3 then (do let __k_l_6 ← (pure a); let __k_r_7 ← (pure 18446744073709551615); pure (decide (__k_l_6 <= __k_r_7))) else pure false); if __k_sc_2 then (do let __k_l_8 ← (pure b); let __k_r_9 ← (pure 0); pure (decide (__k_l_8 >= __k_r_9))) else pure false); if __k_sc_1 then (do let __k_l_10 ← (pure b); let __k_r_11 ← (pure 18446744073709551615); pure (decide (__k_l_10 <= __k_r_11))) else pure false); if __k_sc_0 then (do let __k_l_12 ← (do let __k_arg_14 ← (do let __k_a_15 ← (pure a); let __k_b_16 ← (pure b); KayoLift.kLift (KayoInt.kAdd __k_a_15 __k_b_16)); let __k_arg_17 ← (pure (18446744073709551616 : Int)); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_14 __k_arg_17)); let __k_r_13 ← (do let __k_wide_18 ← (do let __k_w0_19 ← (do let __k_int_21 ← (pure a); pure (UInt64.ofInt __k_int_21)); let __k_w1_20 ← (do let __k_int_22 ← (pure b); pure (UInt64.ofInt __k_int_22)); pure (kayoWrapAddU64 __k_w0_19 __k_w1_20)); pure (Int.ofNat (KayoInt.kToNat __k_wide_18))); pure (__k_l_12 == __k_r_13)) else pure true)

def law_kayo_mask_matches_wrapping_u64 : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_mask_matches_wrapping_u64 __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_div_rem_reconstruct_u64 (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_sc_2 ← (do let __k_sc_3 ← (do let __k_l_4 ← (pure a); let __k_r_5 ← (pure 0); pure (decide (__k_l_4 >= __k_r_5))); if __k_sc_3 then (do let __k_l_6 ← (pure a); let __k_r_7 ← (pure 18446744073709551615); pure (decide (__k_l_6 <= __k_r_7))) else pure false); if __k_sc_2 then (do let __k_l_8 ← (pure b); let __k_r_9 ← (pure 0); pure (decide (__k_l_8 > __k_r_9))) else pure false); if __k_sc_1 then (do let __k_l_10 ← (pure b); let __k_r_11 ← (pure 18446744073709551615); pure (decide (__k_l_10 <= __k_r_11))) else pure false); if __k_sc_0 then (do let __k_l_12 ← (do let __k_a_14 ← (do let __k_a_16 ← (pure b); let __k_b_17 ← (do let __k_a_18 ← (pure a); let __k_b_19 ← (pure b); KayoLift.kLift (KayoInt.kDiv __k_a_18 __k_b_19)); KayoLift.kLift (KayoInt.kMul __k_a_16 __k_b_17)); let __k_b_15 ← (do let __k_a_20 ← (pure a); let __k_b_21 ← (pure b); KayoLift.kLift (KayoInt.kRem __k_a_20 __k_b_21)); KayoLift.kLift (KayoInt.kAdd __k_a_14 __k_b_15)); let __k_r_13 ← (pure a); pure (__k_l_12 == __k_r_13)) else pure true)

def law_kayo_div_rem_reconstruct_u64 : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_div_rem_reconstruct_u64 __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_signed_div_rem_reconstruct (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_sc_2 ← (do let __k_sc_3 ← (do let __k_sc_4 ← (do let __k_l_5 ← (pure a); let __k_r_6 ← (do let __k_ng_7 ← (pure (1000 : Int)); KayoLift.kLift (KayoInt.kNeg __k_ng_7)); pure (decide (__k_l_5 >= __k_r_6))); if __k_sc_4 then (do let __k_l_8 ← (pure a); let __k_r_9 ← (pure 1000); pure (decide (__k_l_8 <= __k_r_9))) else pure false); if __k_sc_3 then (do let __k_l_10 ← (pure b); let __k_r_11 ← (pure 0); pure (__k_l_10 != __k_r_11)) else pure false); if __k_sc_2 then (do let __k_l_12 ← (pure b); let __k_r_13 ← (do let __k_ng_14 ← (pure (1000 : Int)); KayoLift.kLift (KayoInt.kNeg __k_ng_14)); pure (decide (__k_l_12 >= __k_r_13))) else pure false); if __k_sc_1 then (do let __k_l_15 ← (pure b); let __k_r_16 ← (pure 1000); pure (decide (__k_l_15 <= __k_r_16))) else pure false); if __k_sc_0 then (do let __k_sc_17 ← (do let __k_l_18 ← (do let __k_a_20 ← (do let __k_a_22 ← (pure b); let __k_b_23 ← (do let __k_a_24 ← (pure a); let __k_b_25 ← (pure b); KayoLift.kLift (KayoInt.kDiv __k_a_24 __k_b_25)); KayoLift.kLift (KayoInt.kMul __k_a_22 __k_b_23)); let __k_b_21 ← (do let __k_a_26 ← (pure a); let __k_b_27 ← (pure b); KayoLift.kLift (KayoInt.kRem __k_a_26 __k_b_27)); KayoLift.kLift (KayoInt.kAdd __k_a_20 __k_b_21)); let __k_r_19 ← (pure a); pure (__k_l_18 == __k_r_19)); if __k_sc_17 then (do let __k_l_28 ← (do let __k_a_30 ← (pure a); let __k_b_31 ← (pure b); KayoLift.kLift (KayoInt.kRem __k_a_30 __k_b_31)); let __k_r_29 ← (pure 0); pure (decide (__k_l_28 >= __k_r_29))) else pure false) else pure true)

def law_kayo_signed_div_rem_reconstruct : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_signed_div_rem_reconstruct __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_trunc_div_rem_reconstruct (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_sc_2 ← (do let __k_sc_3 ← (do let __k_sc_4 ← (do let __k_l_5 ← (pure a); let __k_r_6 ← (do let __k_ng_7 ← (pure (1000 : Int)); KayoLift.kLift (KayoInt.kNeg __k_ng_7)); pure (decide (__k_l_5 >= __k_r_6))); if __k_sc_4 then (do let __k_l_8 ← (pure a); let __k_r_9 ← (pure 1000); pure (decide (__k_l_8 <= __k_r_9))) else pure false); if __k_sc_3 then (do let __k_l_10 ← (pure b); let __k_r_11 ← (pure 0); pure (__k_l_10 != __k_r_11)) else pure false); if __k_sc_2 then (do let __k_l_12 ← (pure b); let __k_r_13 ← (do let __k_ng_14 ← (pure (1000 : Int)); KayoLift.kLift (KayoInt.kNeg __k_ng_14)); pure (decide (__k_l_12 >= __k_r_13))) else pure false); if __k_sc_1 then (do let __k_l_15 ← (pure b); let __k_r_16 ← (pure 1000); pure (decide (__k_l_15 <= __k_r_16))) else pure false); if __k_sc_0 then (do let __k_l_17 ← (do let __k_a_19 ← (do let __k_a_21 ← (pure b); let __k_b_22 ← (do let __k_w0_23 ← (pure a); let __k_w1_24 ← (pure b); KayoLift.kLift (KayoInt.kTruncDiv __k_w0_23 __k_w1_24)); KayoLift.kLift (KayoInt.kMul __k_a_21 __k_b_22)); let __k_b_20 ← (do let __k_w0_25 ← (pure a); let __k_w1_26 ← (pure b); KayoLift.kLift (KayoInt.kTruncRem __k_w0_25 __k_w1_26)); KayoLift.kLift (KayoInt.kAdd __k_a_19 __k_b_20)); let __k_r_18 ← (pure a); pure (__k_l_17 == __k_r_18)) else pure true)

def law_kayo_trunc_div_rem_reconstruct : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_trunc_div_rem_reconstruct __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_saturate_in_range_idempotent (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_l_2 ← (do let __k_arg_5 ← (pure (0 : Int)); let __k_arg_6 ← (pure (255 : Int)); pure (__kayo_fn_clamp_int n __k_arg_5 __k_arg_6)); let __k_r_3 ← (pure 0); pure (decide (__k_l_2 >= __k_r_3))); if __k_sc_1 then (do let __k_l_7 ← (do let __k_arg_10 ← (pure (0 : Int)); let __k_arg_11 ← (pure (255 : Int)); pure (__kayo_fn_clamp_int n __k_arg_10 __k_arg_11)); let __k_r_8 ← (pure 255); pure (decide (__k_l_7 <= __k_r_8))) else pure false); if __k_sc_0 then (do let __k_l_12 ← (do let __k_arg_14 ← (do let __k_arg_16 ← (pure (0 : Int)); let __k_arg_17 ← (pure (255 : Int)); pure (__kayo_fn_clamp_int n __k_arg_16 __k_arg_17)); let __k_arg_18 ← (pure (0 : Int)); let __k_arg_19 ← (pure (255 : Int)); pure (__kayo_fn_clamp_int __k_arg_14 __k_arg_18 __k_arg_19)); let __k_r_13 ← (do let __k_arg_21 ← (pure (0 : Int)); let __k_arg_22 ← (pure (255 : Int)); pure (__kayo_fn_clamp_int n __k_arg_21 __k_arg_22)); pure (__k_l_12 == __k_r_13)) else pure false)

def law_kayo_saturate_in_range_idempotent : Prop :=
  ∀ (n : Int), __kayo_law_kayo_saturate_in_range_idempotent __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_u256_wrapping_add_sub_inverse (__kayo_hooks : __KayoHooks) (a : KayoU256) (b : KayoU256) : Outcome Bool :=
  (do let __k_l_0 ← (do let __k_w0_2 ← (do let __k_w0_4 ← (pure a); let __k_w1_5 ← (pure b); pure (kayoWrapAddU256 __k_w0_4 __k_w1_5)); let __k_w1_3 ← (pure b); pure (kayoWrapSubU256 __k_w0_2 __k_w1_3)); let __k_r_1 ← (pure a); pure (__k_l_0 == __k_r_1))

def law_kayo_u256_wrapping_add_sub_inverse : Prop :=
  ∀ (a : KayoU256) (b : KayoU256), __kayo_law_kayo_u256_wrapping_add_sub_inverse __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_t1_0 ← (do let __k_arg_2 ← (pure "fn add(a: U64, b: U64) -> U64 { a + b } test t { add(20, 22) }"); __kayo_fn_eval_kayo_source __k_arg_2); let __k_t2_1 ← (do let __k_t1_3 ← (do let __k_arg_5 ← (pure "enum C { R, G } fn f(c: C) -> U8 { match c { C::R => 1 } } test t { f(C::R) }"); __kayo_fn_eval_kayo_source __k_arg_5); let __k_t2_4 ← (do let __k_arg_6 ← (pure "test t { U256::checked_add(1, 2) }"); __kayo_fn_eval_kayo_source __k_arg_6); pure (__k_t1_3, __k_t2_4)); pure (__k_t1_0, __k_t2_1))
  kayoFormatOutcome res


end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"

module
public import Spec.Types
public import Spec.Ast
public import Spec.Syntax
public import Spec.Helpers
public import Spec.Check
public import Spec.EvalBase
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_fn_parse_kayo_modules (srcs : (List (String × String))) : KayoRes (Except String (List (String × KProgram))) :=
  kayoFinishErr ((match srcs with | [] => (pure (Except.ok ([] : List (String × KProgram)))) | ((name, src) :: rest) => (do let __k_scrut_0 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_4 ← (do let __k_a_1 ← (pure [(name, prog)]); let __k_b_2 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules rest)); kayoUnwrapErr __k_tr_3); pure (__k_a_1 ++ __k_b_2)); pure (Except.ok __k_arg_4))))) : KayoErr String (Except String (List (String × KProgram))))
@[expose] def __kayo_fn_check_kayo_modules (srcs : (List (String × String))) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules srcs)); KayoBody.err __k_tr_0); (let mods := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_check_module_imports mods)); KayoBody.err __k_tr_2); (pure (Except.ok "ok"))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_scrut_0 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_1); (pure (Except.ok "ok"))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_scrut_0 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_1); (let checked := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_eval_program_ast checked)); KayoBody.err __k_tr_3); (let val := __k_lv_4; (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_format_val val)); pure (Except.ok __k_arg_5)))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parse_kayo_ok (src : String) : Bool :=
  Id.run ((do let __k_scrut_0 ← (pure (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_0 with | (Option.some _) => (pure true) | Option.none => (pure false))) : Id Bool)
def __kayo_law_kayo_u8_mask_in_bounds (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (n >= (0 : Int))) then (pure (decide (n <= (255 : Int)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (__k_cmp_1 == n)) else pure true)

def law_kayo_u8_mask_in_bounds : Prop :=
  ∀ (n : Int), __kayo_law_kayo_u8_mask_in_bounds __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_euclid_rem_nonneg (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (decide (__k_cmp_2 < (256 : Int)))) else pure false)

def law_kayo_euclid_rem_nonneg : Prop :=
  ∀ (n : Int), __kayo_law_kayo_euclid_rem_nonneg __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_trunc_rem_sign (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (if (decide (n < (0 : Int))) then (do let __k_cmp_2 ← (do let __k_w0_0 ← (pure n); let __k_w1_1 ← (pure (2 : Int)); KayoLift.kLift (KayoInt.kTruncRem __k_w0_0 __k_w1_1)); pure (decide (__k_cmp_2 <= (0 : Int)))) else pure true)

def law_kayo_trunc_rem_sign : Prop :=
  ∀ (n : Int), __kayo_law_kayo_trunc_rem_sign __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_idempotent_u8 (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_euclid_mod n (256 : Int))); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_0 (256 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_euclid_mod n (256 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_kayo_mask_idempotent_u8 : Prop :=
  ∀ (n : Int), __kayo_law_kayo_mask_idempotent_u8 __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_matches_wrapping_u64 (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (decide (a <= (18446744073709551615 : Int)))) else pure false); if __k_sc_0 then (pure (decide (b >= (0 : Int)))) else pure false); if __k_sc_1 then (pure (decide (b <= (18446744073709551615 : Int)))) else pure false); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_3 (18446744073709551616 : Int))); let __k_cmp_10 ← (do let __k_w0_5 ← (do let __k_w0_6 ← (do let __k_iv_8 ← (pure a); pure (UInt64.ofInt __k_iv_8)); let __k_w1_7 ← (do let __k_iv_9 ← (pure b); pure (UInt64.ofInt __k_iv_9)); pure (kayoWrapAddU64 __k_w0_6 __k_w1_7)); pure (Int.ofNat __k_w0_5.toNat)); pure (__k_cmp_4 == __k_cmp_10)) else pure true)

def law_kayo_mask_matches_wrapping_u64 : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_mask_matches_wrapping_u64 __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_div_rem_reconstruct_u64 (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (decide (a <= (18446744073709551615 : Int)))) else pure false); if __k_sc_0 then (pure (decide (b > (0 : Int)))) else pure false); if __k_sc_1 then (pure (decide (b <= (18446744073709551615 : Int)))) else pure false); if __k_sc_2 then (do let __k_cmp_6 ← (do let __k_a_4 ← (do let __k_b_3 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (KayoInt.kMul b __k_b_3)); let __k_b_5 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (KayoInt.kAdd __k_a_4 __k_b_5)); pure (__k_cmp_6 == a)) else pure true)

def law_kayo_div_rem_reconstruct_u64 : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_div_rem_reconstruct_u64 __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_signed_div_rem_reconstruct (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= ((-1000) : Int))) then (pure (decide (a <= (1000 : Int)))) else pure false); if __k_sc_0 then (pure (b != (0 : Int))) else pure false); if __k_sc_1 then (pure (decide (b >= ((-1000) : Int)))) else pure false); if __k_sc_2 then (pure (decide (b <= (1000 : Int)))) else pure false); if __k_sc_3 then (do let __k_sc_8 ← (do let __k_cmp_7 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (KayoInt.kMul b __k_b_4)); let __k_b_6 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); pure (__k_cmp_7 == a)); if __k_sc_8 then (do let __k_cmp_9 ← (KayoLift.kLift (KayoInt.kRem a b)); pure (decide (__k_cmp_9 >= (0 : Int)))) else pure false) else pure true)

def law_kayo_signed_div_rem_reconstruct : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_signed_div_rem_reconstruct __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_trunc_div_rem_reconstruct (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= ((-1000) : Int))) then (pure (decide (a <= (1000 : Int)))) else pure false); if __k_sc_0 then (pure (b != (0 : Int))) else pure false); if __k_sc_1 then (pure (decide (b >= ((-1000) : Int)))) else pure false); if __k_sc_2 then (pure (decide (b <= (1000 : Int)))) else pure false); if __k_sc_3 then (do let __k_cmp_11 ← (do let __k_a_7 ← (do let __k_b_6 ← (do let __k_w0_4 ← (pure a); let __k_w1_5 ← (pure b); KayoLift.kLift (KayoInt.kTruncDiv __k_w0_4 __k_w1_5)); KayoLift.kLift (KayoInt.kMul b __k_b_6)); let __k_b_10 ← (do let __k_w0_8 ← (pure a); let __k_w1_9 ← (pure b); KayoLift.kLift (KayoInt.kTruncRem __k_w0_8 __k_w1_9)); KayoLift.kLift (KayoInt.kAdd __k_a_7 __k_b_10)); pure (__k_cmp_11 == a)) else pure true)

def law_kayo_trunc_div_rem_reconstruct : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_trunc_div_rem_reconstruct __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_saturate_in_range_idempotent (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_1 ← (do let __k_cmp_0 ← (pure (__kayo_fn_clamp_int n (0 : Int) (255 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (pure (__kayo_fn_clamp_int n (0 : Int) (255 : Int))); pure (decide (__k_cmp_2 <= (255 : Int)))) else pure false); if __k_sc_3 then (do let __k_cmp_5 ← (do let __k_arg_4 ← (pure (__kayo_fn_clamp_int n (0 : Int) (255 : Int))); pure (__kayo_fn_clamp_int __k_arg_4 (0 : Int) (255 : Int))); let __k_cmp_6 ← (pure (__kayo_fn_clamp_int n (0 : Int) (255 : Int))); pure (__k_cmp_5 == __k_cmp_6)) else pure false)

def law_kayo_saturate_in_range_idempotent : Prop :=
  ∀ (n : Int), __kayo_law_kayo_saturate_in_range_idempotent __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_u256_wrapping_add_sub_inverse (__kayo_hooks : __KayoHooks) (a : KayoU256) (b : KayoU256) : Outcome Bool :=
  (do let __k_cmp_4 ← (do let __k_w0_0 ← (do let __k_w0_2 ← (pure a); let __k_w1_3 ← (pure b); pure (kayoWrapAddU256 __k_w0_2 __k_w1_3)); let __k_w1_1 ← (pure b); pure (kayoWrapSubU256 __k_w0_0 __k_w1_1)); pure (__k_cmp_4 == a))

def law_kayo_u256_wrapping_add_sub_inverse : Prop :=
  ∀ (a : KayoU256) (b : KayoU256), __kayo_law_kayo_u256_wrapping_add_sub_inverse __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_t1_0 ← (__kayo_fn_eval_kayo_source "fn add(a: U64, b: U64) -> U64 { a + b } test t { add(20, 22) }"); let __k_t2_3 ← (do let __k_t1_1 ← (__kayo_fn_eval_kayo_source "enum C { R, G } fn f(c: C) -> U8 { match c { C::R => 1 } } test t { f(C::R) }"); let __k_t2_2 ← (__kayo_fn_eval_kayo_source "test t { U256::checked_add(1, 2) }"); pure (__k_t1_1, __k_t2_2)); pure (__k_t1_0, __k_t2_3))
  kayoFormatOutcome res


end KayoSpec

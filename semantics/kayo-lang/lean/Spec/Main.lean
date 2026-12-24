module
public import Spec.Types
public import Spec.Ast
public import Spec.Syntax
public import Spec.Helpers
public import Spec.Check
public import Spec.Elaborate
public import Spec.Verify
public import Spec.EvalBase
public import Spec.Eval
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_check_kayo_elaboration («elab» : String) (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := ((__kayo_fn_KayoLang_parse_str «elab»), (__kayo_fn_KayoLang_parse_str src)); (match __k_scrut_0 with | ((Option.some e), (Option.some s)) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_verified_corrupted e s)); KayoBody.err __k_tr_1); (pure (Except.ok "ok"))) | _ => (pure (Except.error "parse-error")))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_parse_kayo_modules (srcs : (List (String × String))) : KayoRes (Except String (List (String × KProgram))) :=
  kayoFinishErr ((match srcs with | [] => (pure (Except.ok ([] : List (String × KProgram)))) | ((name, src) :: rest) => (let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_3 ← (do let __k_b_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules rest)); kayoUnwrapErr __k_tr_1); pure ([(name, prog)] ++ __k_b_2)); pure (Except.ok __k_arg_3))))) : KayoErr String (Except String (List (String × KProgram))))
@[expose] def __kayo_fn_check_kayo_modules (srcs : (List (String × String))) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_parse_kayo_modules srcs)); KayoBody.err __k_tr_0); (let mods := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_check_module_imports mods)); KayoBody.err __k_tr_2); (pure (Except.ok "ok"))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_1); (pure (Except.ok "ok"))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_elab_calls_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program_elaborated prog)); KayoBody.err __k_tr_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let «elab» := __k_p2_6; (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_elab_calls «elab»)); KayoBody.lift (__kayo_fn_elab_calls_text __k_arg_3)); pure (Except.ok __k_arg_4))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_elaboration_prelude : String :=
  "struct Word<const N: Nat> { v: Int } enum Opt<T> { No, Yes(T) } fn id<T>(x: T) -> T { x } fn size<T>() -> Int { unconstrained<Int>() } fn pair<A, B>(a: A, b: B) -> (A, B) { (a, b) } fn wide<const N: Nat >= 2>(w: Word<N>) -> Word<2 * N + 1> { unconstrained<Word<2 * N + 1>>() } fn index<const N: Nat>() -> Int { unconstrained<Int>() } "
def __kayo_fn_elaboration («elab» : String) (src : String) : Outcome String :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_check_kayo_elaboration (KayoConcat.kConcat (__kayo_fn_elaboration_prelude ) «elab») (KayoConcat.kConcat (__kayo_fn_elaboration_prelude ) src))); (match __k_scrut_0 with | (Except.ok text) | (Except.error text) => (pure text))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_probe_arg (w : KWidth) (n : Int) : KVal :=
  Id.run ((match w with | (KWidth.U256 ) => (pure (KVal.U256Val (kayoIntToU256 n))) | _ => (pure (KVal.Int w n))) : Id KVal)
def __kayo_fn_probe_width (w : String) : KWidth :=
  (match w with | "U8" => (KWidth.U8 ) | "U16" => (KWidth.U16 ) | "U32" => (KWidth.U32 ) | "U64" => (KWidth.U64 ) | _ => (KWidth.U256 ))
@[expose] def __kayo_fn_eval_fixed_width_probe (w : String) (op : String) (args : (List Int)) : Outcome String :=
  ((let kw := (__kayo_fn_probe_width w); (do let __k_scrut_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure args); let __k_fi_2 ← (pure ([] : List KVal)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let n := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_probe_arg kw n)])))) __k_fi_2); KayoBody.lift (__kayo_fn_eval_fixed_width_qual kw op __k_arg_4)); (match __k_scrut_5 with | (Option.some (Except.ok v)) => (KayoBody.lift (__kayo_fn_format_val (__kayo_fn_empty_decl_order ) v)) | (Option.some (Except.error code)) => (pure (KayoConcat.kConcat "refused:" code)) | Option.none => (pure "unsupported")))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_kayo_source (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program prog)); KayoBody.err __k_tr_1); (let checked := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_eval_program_ast_ord checked)); KayoBody.err __k_tr_3); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let val := __k_p1_6; (let ord := __k_p2_7; (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_format_val ord val)); pure (Except.ok __k_arg_5)))))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_verdict (ok : Bool) : String :=
  (if ok then "ok" else "elab-verify-failed")
def __kayo_fn_has_type (e : KExpr) (t : KType) : KayoRes String :=
  (do let __k_arg_2 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_verify_env ([] : List KTopItem))); KayoLift.kLift (__kayo_fn_verify_expr __k_arg_0 e (Option.some t))); pure (__k_cmp_1 == (Except.ok t))); pure (__kayo_fn_verdict __k_arg_2))
@[expose] def __kayo_fn_lower_kayo_to_core (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program_typed prog)); KayoBody.err __k_tr_1); KayoBody.lift (__kayo_fn_lower_program_to_core_dump __k_arg_2)))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_misjudged (cases : (List (String × (Bool × String)))) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure cases); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_scrut_3 ← (if (((c).snd).snd == (__kayo_fn_verdict ((c).snd).fst)) then (pure Option.none) else (pure (Option.some (c).fst))); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List String))
@[expose] def __kayo_fn_parse_kayo_ok (src : String) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | (Option.some _) => (pure true) | Option.none => (pure false))) : Id Bool)
def __kayo_law_kayo_u8_mask_in_bounds (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (n >= (0 : Int))) then (pure (decide (n <= (255 : Int)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (__k_cmp_1 == n)) else pure true)

def law_kayo_u8_mask_in_bounds : Prop :=
  ∀ (n : Int), __kayo_law_kayo_u8_mask_in_bounds __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_euclid_rem_nonneg (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kRem n (256 : Int))); pure (decide (__k_cmp_2 < (256 : Int)))) else pure false)

def law_kayo_euclid_rem_nonneg : Prop :=
  ∀ (n : Int), __kayo_law_kayo_euclid_rem_nonneg __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_trunc_rem_sign (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (if (decide (n < (0 : Int))) then (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kTruncRem n (2 : Int))); pure (decide (__k_cmp_0 <= (0 : Int)))) else pure true)

def law_kayo_trunc_rem_sign : Prop :=
  ∀ (n : Int), __kayo_law_kayo_trunc_rem_sign __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_idempotent_u8 (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_euclid_mod n (256 : Int))); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_0 (256 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_euclid_mod n (256 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_kayo_mask_idempotent_u8 : Prop :=
  ∀ (n : Int), __kayo_law_kayo_mask_idempotent_u8 __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_mask_matches_wrapping_u64 (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (decide (a <= (18446744073709551615 : Int)))) else pure false); if __k_sc_0 then (pure (decide (b >= (0 : Int)))) else pure false); if __k_sc_1 then (pure (decide (b <= (18446744073709551615 : Int)))) else pure false); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_euclid_mod __k_arg_3 (18446744073709551616 : Int))); pure (__k_cmp_4 == (Int.ofNat (kayoWrapAddU64 (UInt64.ofInt a) (UInt64.ofInt b)).toNat))) else pure true)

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
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= ((-1000) : Int))) then (pure (decide (a <= (1000 : Int)))) else pure false); if __k_sc_0 then (pure (b != (0 : Int))) else pure false); if __k_sc_1 then (pure (decide (b >= ((-1000) : Int)))) else pure false); if __k_sc_2 then (pure (decide (b <= (1000 : Int)))) else pure false); if __k_sc_3 then (do let __k_cmp_7 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoLift.kLift (KayoInt.kTruncDiv a b)); KayoLift.kLift (KayoInt.kMul b __k_b_4)); let __k_b_6 ← (KayoLift.kLift (KayoInt.kTruncRem a b)); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); pure (__k_cmp_7 == a)) else pure true)

def law_kayo_trunc_div_rem_reconstruct : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_kayo_trunc_div_rem_reconstruct __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_kayo_saturate_in_range_idempotent (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide ((__kayo_fn_clamp_int n (0 : Int) (255 : Int)) >= (0 : Int))) then (pure (decide ((__kayo_fn_clamp_int n (0 : Int) (255 : Int)) <= (255 : Int)))) else pure false); if __k_sc_0 then (pure ((__kayo_fn_clamp_int (__kayo_fn_clamp_int n (0 : Int) (255 : Int)) (0 : Int) (255 : Int)) == (__kayo_fn_clamp_int n (0 : Int) (255 : Int)))) else pure false)

def law_kayo_saturate_in_range_idempotent : Prop :=
  ∀ (n : Int), __kayo_law_kayo_saturate_in_range_idempotent __KayoHooks.empty n = Outcome.ok true

def __kayo_law_kayo_u256_wrapping_add_sub_inverse (__kayo_hooks : __KayoHooks) (a : KayoU256) (b : KayoU256) : Outcome Bool :=
  (pure ((kayoWrapSubU256 (kayoWrapAddU256 a b) b) == a))

def law_kayo_u256_wrapping_add_sub_inverse : Prop :=
  ∀ (a : KayoU256) (b : KayoU256), __kayo_law_kayo_u256_wrapping_add_sub_inverse __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_t1_0 ← (__kayo_fn_eval_kayo_source "fn add(a: U64, b: U64) -> U64 { a + b } test t { add(20, 22) }"); let __k_t2_3 ← (do let __k_t1_1 ← (__kayo_fn_eval_kayo_source "enum C { R, G } fn f(c: C) -> U8 { match c { C::R => 1 } } test t { f(C::R) }"); let __k_t2_2 ← (__kayo_fn_eval_kayo_source "test t { U256::checked_add(1, 2) }"); pure (__k_t1_1, __k_t2_2)); pure (__k_t1_0, __k_t2_3))
  kayoFormatOutcome res


end KayoSpec

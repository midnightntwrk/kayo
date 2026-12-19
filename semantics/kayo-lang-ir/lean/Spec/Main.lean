module
public import Spec.Types
public import Spec.CoreAst
public import Spec.CoreSyntax
public import Spec.EvalCore
meta import Lean.Elab.Command

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
@[expose] def __kayo_fn_eval_core_dump (dump : String) : Outcome (Except String String) :=
  ((do let __k_scrut_1 ← (pure (__kayo_fn_CoreDump_parse_str dump)); (match __k_scrut_1 with | Option.none => (do let __k_er_2 ← (pure "parse-error"); pure (Except.error __k_er_2)) | (Option.some p) => (KayoBody.lift (__kayo_fn_eval_program p)))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_mask_u8_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_l_1 ← (do let __k_arg_4 ← (pure (0 : Int)); let __k_arg_5 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_4 __k_arg_5)); let __k_r_2 ← (pure 0); pure (decide (__k_l_1 >= __k_r_2))); if __k_sc_0 then (do let __k_l_6 ← (do let __k_arg_9 ← (pure (0 : Int)); let __k_arg_10 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_9 __k_arg_10)); let __k_r_7 ← (pure 256); pure (decide (__k_l_6 < __k_r_7))) else pure false)

def law_mask_u8_range : Prop :=
  ∀ (x : Int), __kayo_law_mask_u8_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_narrow_u64_to_u8 (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_l_0 ← (do let __k_arg_2 ← (do let __k_arg_4 ← (pure (0 : Int)); let __k_arg_5 ← (pure (18446744073709551616 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_4 __k_arg_5)); let __k_arg_6 ← (pure (0 : Int)); let __k_arg_7 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_residue __k_arg_2 __k_arg_6 __k_arg_7)); let __k_r_1 ← (do let __k_arg_9 ← (pure (0 : Int)); let __k_arg_10 ← (pure (256 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_9 __k_arg_10)); pure (__k_l_0 == __k_r_1))

def law_narrow_u64_to_u8 : Prop :=
  ∀ (x : Int), __kayo_law_narrow_u64_to_u8 __KayoHooks.empty x = Outcome.ok true

def __kayo_law_signed_i64_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_l_1 ← (do let __k_arg_4 ← (pure ((-9223372036854775808) : Int)); let __k_arg_5 ← (pure (18446744073709551616 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_4 __k_arg_5)); let __k_r_2 ← (pure ((-9223372036854775808) : Int)); pure (decide (__k_l_1 >= __k_r_2))); if __k_sc_0 then (do let __k_l_6 ← (do let __k_arg_9 ← (pure ((-9223372036854775808) : Int)); let __k_arg_10 ← (pure (18446744073709551616 : Int)); KayoLift.kLift (__kayo_checked_residue x __k_arg_9 __k_arg_10)); let __k_r_7 ← (pure 9223372036854775807); pure (decide (__k_l_6 <= __k_r_7))) else pure false)

def law_signed_i64_range : Prop :=
  ∀ (x : Int), __kayo_law_signed_i64_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_euclidean_reconstruction (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (do let __k_l_1 ← (pure b); let __k_r_2 ← (pure 0); pure (__k_l_1 != __k_r_2)); if __k_sc_0 then (do let __k_sc_3 ← (do let __k_l_4 ← (do let __k_a_6 ← (do let __k_a_8 ← (do let __k_a_10 ← (pure a); let __k_b_11 ← (pure b); KayoLift.kLift (KayoInt.kDiv __k_a_10 __k_b_11)); let __k_b_9 ← (pure b); KayoLift.kLift (KayoInt.kMul __k_a_8 __k_b_9)); let __k_b_7 ← (do let __k_a_12 ← (pure a); let __k_b_13 ← (pure b); KayoLift.kLift (KayoInt.kRem __k_a_12 __k_b_13)); KayoLift.kLift (KayoInt.kAdd __k_a_6 __k_b_7)); let __k_r_5 ← (pure a); pure (__k_l_4 == __k_r_5)); if __k_sc_3 then (do let __k_l_14 ← (do let __k_a_16 ← (pure a); let __k_b_17 ← (pure b); KayoLift.kLift (KayoInt.kRem __k_a_16 __k_b_17)); let __k_r_15 ← (pure 0); pure (decide (__k_l_14 >= __k_r_15))) else pure false) else pure true)

def law_euclidean_reconstruction : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_euclidean_reconstruction __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_1 ← (do let __k_arg_0 ← (pure "core1 test t (U8 builtin IntWrappingAdd U8 (U8 num 255) (U8 num 1))"); __kayo_fn_eval_core_dump __k_arg_0); (let out := __k_lv_1; (do let __k_as_2 ← (match out with | (Except.ok s) => (do let __k_l_3 ← (pure s); let __k_r_4 ← (pure "int(0)"); pure (__k_l_3 == __k_r_4)) | _ => (pure false)); if __k_as_2 then (pure true) else KayoLift.kRefuse "assertion-failed")))
  kayoFormatOutcome res


end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"

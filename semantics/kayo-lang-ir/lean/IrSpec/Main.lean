module
public import IrSpec.Types
public import IrSpec.CoreAst
public import IrSpec.CoreSyntax
public import IrSpec.EvalCore
public import IrSpec.EvalFull

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
@[expose] def __kayo_fn_eval_core_dump (dump : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_CoreDump_parse_str dump); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some p) => (KayoBody.lift (__kayo_fn_eval_program p)))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_mask_u8_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); pure (decide (__k_cmp_2 < (256 : Int)))) else pure false)

def law_mask_u8_range : Prop :=
  ∀ (x : Int), __kayo_law_mask_u8_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_mask_u16_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (65536 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (65536 : Int))); pure (decide (__k_cmp_2 < (65536 : Int)))) else pure false)

def law_mask_u16_range : Prop :=
  ∀ (x : Int), __kayo_law_mask_u16_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_mask_u32_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (4294967296 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (4294967296 : Int))); pure (decide (__k_cmp_2 < (4294967296 : Int)))) else pure false)

def law_mask_u32_range : Prop :=
  ∀ (x : Int), __kayo_law_mask_u32_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_mask_u64_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (18446744073709551616 : Int))); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (18446744073709551616 : Int))); pure (decide (__k_cmp_2 < (18446744073709551616 : Int)))) else pure false)

def law_mask_u64_range : Prop :=
  ∀ (x : Int), __kayo_law_mask_u64_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_residue_idempotent_u8 (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); KayoLift.kLift (__kayo_checked_residue __k_arg_0 (0 : Int) (256 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_residue_idempotent_u8 : Prop :=
  ∀ (x : Int), __kayo_law_residue_idempotent_u8 __KayoHooks.empty x = Outcome.ok true

def __kayo_law_narrow_u64_to_u8 (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (18446744073709551616 : Int))); KayoLift.kLift (__kayo_checked_residue __k_arg_0 (0 : Int) (256 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_narrow_u64_to_u8 : Prop :=
  ∀ (x : Int), __kayo_law_narrow_u64_to_u8 __KayoHooks.empty x = Outcome.ok true

def __kayo_law_narrow_u32_to_u16 (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (4294967296 : Int))); KayoLift.kLift (__kayo_checked_residue __k_arg_0 (0 : Int) (65536 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (65536 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_narrow_u32_to_u16 : Prop :=
  ∀ (x : Int), __kayo_law_narrow_u32_to_u16 __KayoHooks.empty x = Outcome.ok true

def __kayo_law_narrow_u16_to_u8 (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (65536 : Int))); KayoLift.kLift (__kayo_checked_residue __k_arg_0 (0 : Int) (256 : Int))); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x (0 : Int) (256 : Int))); pure (__k_cmp_1 == __k_cmp_2))

def law_narrow_u16_to_u8 : Prop :=
  ∀ (x : Int), __kayo_law_narrow_u16_to_u8 __KayoHooks.empty x = Outcome.ok true

def __kayo_law_signed_i64_range (__kayo_hooks : __KayoHooks) (x : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_residue x ((-9223372036854775808) : Int) (18446744073709551616 : Int))); pure (decide (__k_cmp_0 >= ((-9223372036854775808) : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_residue x ((-9223372036854775808) : Int) (18446744073709551616 : Int))); pure (decide (__k_cmp_2 <= (9223372036854775807 : Int)))) else pure false)

def law_signed_i64_range : Prop :=
  ∀ (x : Int), __kayo_law_signed_i64_range __KayoHooks.empty x = Outcome.ok true

def __kayo_law_euclidean_reconstruction (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (if (b != (0 : Int)) then (do let __k_sc_4 ← (do let __k_cmp_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (KayoInt.kMul __k_a_0 b)); let __k_b_2 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)); pure (__k_cmp_3 == a)); if __k_sc_4 then (do let __k_cmp_5 ← (KayoLift.kLift (KayoInt.kRem a b)); pure (decide (__k_cmp_5 >= (0 : Int)))) else pure false) else pure true)

def law_euclidean_reconstruction : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_euclidean_reconstruction __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_0 ← (__kayo_fn_eval_core_dump "core1 test t (U8 builtin IntWrappingAdd U8 (U8 num 255) (U8 num 1))"); (let out := __k_lv_0; (do let __k_as_1 ← (match out with | (Except.ok s) => (pure (s == "int(0)")) | _ => (pure false)); if __k_as_1 then (pure ()) else KayoLift.kRefuse "assertion-failed")))
  kayoFormatOutcome res


end KayoSpec.IrSpec

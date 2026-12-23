module
public import Spec.Check
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import Spec.KayoRegexRegexEqns
public import Spec.CheckEqns593f3d74
public import Spec.CheckEqnscaabce51
public import Spec.CheckEqns16936745
public import Spec.CheckEqns369f8749
public import Spec.CheckEqns1bab2f5d
public import Spec.CheckEqnsb05a336d
public import Spec.CheckEqns1478e81a
public import Spec.CheckEqns29967be1
public import Spec.CheckEqnsedaceeb6
public import Spec.CheckEqns02408fbc
public import Spec.CheckEqnsfea8beb8
public import Spec.CheckEqns87c1fc9d
public import Spec.CheckEqns3c177616
public import Spec.CheckEqns3c505b03
public import Spec.CheckEqnsae64b915
public import Spec.CheckEqnse8cc8419
public import Spec.CheckEqns9aa57787
public import Spec.CheckEqnsd20948b0
public import Spec.CheckEqnsc632bc0a
public import Spec.CheckEqns62b9b2ae
public import Spec.CheckEqns53130fb0
public import Spec.CheckEqns53511cec
public import Spec.CheckEqns4e21307a
public import Spec.CheckEqns564788ca
public import Spec.CheckEqns0e0a8eb6
public import Spec.CheckEqnsb6c8aca4
public import Spec.CheckEqns6e4f3bee
public import Spec.CheckEqns6e5681a0
public import Spec.CheckEqns30bb4101
public import Spec.CheckEqnsb36f71b2
public import Spec.CheckEqns84b087e7
public import Spec.CheckEqns673ba64c
public import Spec.CheckEqns56f00162
public import Spec.CheckEqns8b1ceab9
public import Spec.CheckEqns0ec0150b
public import Spec.CheckEqns640bb44b
public import Spec.CheckEqns96c67581
public import Spec.CheckEqns96cb9d04
public import Spec.CheckEqns39e0acdd
public import Spec.CheckEqns6839713b
public import Spec.CheckEqns477fed1a
public import Spec.CheckEqns67de28ac
public import Spec.CheckEqnsa6c6f75b
public import Spec.CheckEqnsa76df7ea
public import Spec.CheckEqnsa8050569
public import Spec.CheckEqnsa9a75dce
public import Spec.CheckEqns23429882
public import Spec.CheckEqnsbe45cfba
public import Spec.CheckEqns42e72430
public import Spec.CheckEqns579efb6c
public import Spec.CheckEqns27cc717b
public import Spec.CheckEqns606daa71
public import Spec.CheckEqnsd0deda4c
public import Spec.CheckEqnsd3951c7b
public import Spec.CheckEqns5445b6ac
public import Spec.CheckEqnsf7fd470d
public import Spec.CheckEqns776d5ef2
public import Spec.CheckEqnse9a33eb5
public import Spec.CheckEqnsd046820a
public import Spec.CheckEqnsdb0b7733
public import Spec.CheckEqns195d6db7
public import Spec.CheckEqnsc0b7bb1b
public import Spec.CheckEqns0b890558

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_expr_static_Unit (k : Nat) (env : CheckEnv) (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) .Unit env w r em hs = .ok (.ok ()) := by
  rw [check_expr_static_succ]
  rfl

theorem check_expr_static_Block (k : Nat) (b : KBlock) (env : CheckEnv)
    (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) (.Block b) env w r em hs =
      __kayo_fn_check_block_static_fuel k b env w r em hs := by
  rw [check_expr_static_succ]
  simp only [__kayo_body_check_expr_static, KayoBody.finish, KayoProg.run_finish, check_block_static_request_eval]
  cases __kayo_fn_check_block_static_fuel k b env w r em hs <;> rfl

theorem check_expr_static_Unconstrained (k : Nat) (t : KType) (env : CheckEnv)
    (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) (.Unconstrained t) env w r em hs =
      __kayo_fn_visible_types [t] env := by
  rw [check_expr_static_succ]
  simp only [__kayo_body_check_expr_static]
  cases __kayo_fn_visible_types [t] env <;> rfl

theorem normalize_pat_Var (k : Nat) (x : String) :
    __kayo_fn_normalize_pat_fuel (k + 1) (.Var x) = .ok [(.Wild, [x], false)] := by
  rw [normalize_pat_succ]
  rfl

theorem normalize_pat_Or (k : Nat) (l r : KPat) :
    __kayo_fn_normalize_pat_fuel (k + 1) (.Or l r) =
      (do let xs ← __kayo_fn_normalize_pat_fuel k l
          let ys ← __kayo_fn_normalize_pat_fuel k r
          pure (xs ++ ys)) := by
  rw [normalize_pat_succ]
  simp only [__kayo_body_normalize_pat, KayoProg.run_bind, normalize_pat_request_run]
  cases __kayo_fn_normalize_pat_fuel k l <;> cases __kayo_fn_normalize_pat_fuel k r <;> rfl

end KayoSpec

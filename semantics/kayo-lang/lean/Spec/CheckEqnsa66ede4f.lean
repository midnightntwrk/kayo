module
public import Spec.Check
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import Spec.CheckEqnsdd9b710c
public import Spec.CheckEqns16936745
public import Spec.CheckEqns8f949da6
public import Spec.CheckEqns1fb2828b
public import Spec.CheckEqns1478e81a
public import Spec.CheckEqns29967be1
public import Spec.CheckEqnsedaceeb6
public import Spec.CheckEqns2cfe5171
public import Spec.CheckEqns16553eb1
public import Spec.CheckEqns3c177616
public import Spec.CheckEqns3c505b03
public import Spec.CheckEqns8fd801be
public import Spec.CheckEqns085cef67
public import Spec.CheckEqns4953dfa4
public import Spec.CheckEqns4a1f1017
public import Spec.CheckEqns4c9c5a56
public import Spec.CheckEqns53511cec
public import Spec.CheckEqnse1eb0567
public import Spec.CheckEqns9d157fe9
public import Spec.CheckEqnsdb8b3ca9
public import Spec.CheckEqnsf51ac162
public import Spec.CheckEqns673ba64c
public import Spec.CheckEqns56f00162
public import Spec.CheckEqns8b1ceab9
public import Spec.CheckEqns0ec0150b
public import Spec.CheckEqns9253557d
public import Spec.CheckEqns96c67581
public import Spec.CheckEqns96cb9d04
public import Spec.CheckEqns970313c2
public import Spec.CheckEqnsa36314b9
public import Spec.CheckEqnsa2bb73ad
public import Spec.CheckEqnsa8050569
public import Spec.CheckEqnsa9a75dce
public import Spec.CheckEqns03888d62
public import Spec.CheckEqnsb0e2f0b0
public import Spec.CheckEqns10820145
public import Spec.CheckEqns12cf78d7
public import Spec.CheckEqnsd0c07e88
public import Spec.CheckEqns28033b52
public import Spec.CheckEqnsf7fd470d
public import Spec.CheckEqns776d5ef2
public import Spec.CheckEqnsd046820a
public import Spec.CheckEqnsc81b94e4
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

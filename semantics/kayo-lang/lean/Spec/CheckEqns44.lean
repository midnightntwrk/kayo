module
public import Spec.Check
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import Spec.CheckEqns0
public import Spec.CheckEqns1
public import Spec.CheckEqns2
public import Spec.CheckEqns3
public import Spec.CheckEqns4
public import Spec.CheckEqns5
public import Spec.CheckEqns6
public import Spec.CheckEqns7
public import Spec.CheckEqns8
public import Spec.CheckEqns9
public import Spec.CheckEqns10
public import Spec.CheckEqns11
public import Spec.CheckEqns12
public import Spec.CheckEqns13
public import Spec.CheckEqns14
public import Spec.CheckEqns15
public import Spec.CheckEqns16
public import Spec.CheckEqns17
public import Spec.CheckEqns18
public import Spec.CheckEqns19
public import Spec.CheckEqns20
public import Spec.CheckEqns21
public import Spec.CheckEqns22
public import Spec.CheckEqns23
public import Spec.CheckEqns24
public import Spec.CheckEqns25
public import Spec.CheckEqns26
public import Spec.CheckEqns27
public import Spec.CheckEqns28
public import Spec.CheckEqns29
public import Spec.CheckEqns30
public import Spec.CheckEqns31
public import Spec.CheckEqns32
public import Spec.CheckEqns33
public import Spec.CheckEqns34
public import Spec.CheckEqns35
public import Spec.CheckEqns36
public import Spec.CheckEqns37
public import Spec.CheckEqns38
public import Spec.CheckEqns39
public import Spec.CheckEqns40
public import Spec.CheckEqns41
public import Spec.CheckEqns42
public import Spec.CheckEqns43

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

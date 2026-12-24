module
public import Spec.Check
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import Spec.KayoRegexRegexEqns
public import Spec.CheckEqnsd13cf0a9
public import Spec.CheckEqns069389c0
public import Spec.CheckEqnsd57f4ba2
public import Spec.CheckEqns0e394358
public import Spec.CheckEqns15d2e0bc
public import Spec.CheckEqns634f8a67
public import Spec.CheckEqns26c6dc04
public import Spec.CheckEqns205b1b38
public import Spec.CheckEqns1478e81a
public import Spec.CheckEqnsedaceeb6
public import Spec.CheckEqns02408fbc
public import Spec.CheckEqnse2bc48a9
public import Spec.CheckEqns0fc6e430
public import Spec.CheckEqns52f8c3e1
public import Spec.CheckEqns9aa57787
public import Spec.CheckEqnsd20948b0
public import Spec.CheckEqnsc8897ea7
public import Spec.CheckEqns770506cb
public import Spec.CheckEqnsb5cccef4
public import Spec.CheckEqns0b26eb78
public import Spec.CheckEqns5c1fc416
public import Spec.CheckEqns5c9df431
public import Spec.CheckEqns5d064420
public import Spec.CheckEqns8cd30430
public import Spec.CheckEqnsb6c8aca4
public import Spec.CheckEqns60afa3fe
public import Spec.CheckEqns6e5681a0
public import Spec.CheckEqns3dc733db
public import Spec.CheckEqns762d20b2
public import Spec.CheckEqns785295ed
public import Spec.CheckEqnsc1dd1097
public import Spec.CheckEqns84b087e7
public import Spec.CheckEqns2ff9602e
public import Spec.CheckEqns8b1ceab9
public import Spec.CheckEqns0ec0150b
public import Spec.CheckEqns165a9920
public import Spec.CheckEqns96599965
public import Spec.CheckEqns27f5a111
public import Spec.CheckEqns589f2888
public import Spec.CheckEqns99f663fc
public import Spec.CheckEqns9ace5241
public import Spec.CheckEqns7f9a639b
public import Spec.CheckEqns9f2776a0
public import Spec.CheckEqnsa2bac13a
public import Spec.CheckEqnsecc6352d
public import Spec.CheckEqns6f275ac0
public import Spec.CheckEqns98899f14
public import Spec.CheckEqnsdbe61480
public import Spec.CheckEqns033351a2
public import Spec.CheckEqns42e72430
public import Spec.CheckEqnsc783f4ad
public import Spec.CheckEqnsc0adcd4a
public import Spec.CheckEqnsc0d553b2
public import Spec.CheckEqns5b2816e3
public import Spec.CheckEqnsb0d7af13
public import Spec.CheckEqnsd697223f
public import Spec.CheckEqnsf714c8be
public import Spec.CheckEqns4b155c80
public import Spec.CheckEqns78816714
public import Spec.CheckEqnse0bf852f
public import Spec.CheckEqnse18fedd2
public import Spec.CheckEqns0c736082
public import Spec.CheckEqns195d6db7
public import Spec.CheckEqnsc0b7bb1b
public import Spec.CheckEqns4aa001ff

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

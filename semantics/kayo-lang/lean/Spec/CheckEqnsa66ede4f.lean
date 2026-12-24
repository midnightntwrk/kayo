module
public import Spec.Check
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import Spec.KayoRegexRegexEqns
public import Spec.CheckEqns00b662e8
public import Spec.CheckEqns01dd1415
public import Spec.CheckEqnsbe1ebeca
public import Spec.CheckEqnsd2dc1192
public import Spec.CheckEqns1b894a88
public import Spec.CheckEqns24d36f21
public import Spec.CheckEqns1259df7b
public import Spec.CheckEqns152977fd
public import Spec.CheckEqns15d2e0bc
public import Spec.CheckEqns1631e311
public import Spec.CheckEqns1a0c4c15
public import Spec.CheckEqns1af27886
public import Spec.CheckEqns26c6dc04
public import Spec.CheckEqns205b1b38
public import Spec.CheckEqns29699c4e
public import Spec.CheckEqnsedaceeb6
public import Spec.CheckEqns6efab699
public import Spec.CheckEqns1ea56a83
public import Spec.CheckEqns0fc6e430
public import Spec.CheckEqns88f8e5c1
public import Spec.CheckEqns41898ad1
public import Spec.CheckEqnsd20948b0
public import Spec.CheckEqnsab1ea5c0
public import Spec.CheckEqns8e9eb29b
public import Spec.CheckEqnsb5cccef4
public import Spec.CheckEqnsaa084b90
public import Spec.CheckEqns67d9253d
public import Spec.CheckEqns8cd30430
public import Spec.CheckEqns7289400f
public import Spec.CheckEqns7a05606d
public import Spec.CheckEqns60afa3fe
public import Spec.CheckEqns6e5681a0
public import Spec.CheckEqns31ae8f36
public import Spec.CheckEqnsec4c614e
public import Spec.CheckEqnsefa03624
public import Spec.CheckEqns4006acd4
public import Spec.CheckEqns2ff9602e
public import Spec.CheckEqns8b1ceab9
public import Spec.CheckEqns0ec0150b
public import Spec.CheckEqnsb66997e0
public import Spec.CheckEqnsbc02734e
public import Spec.CheckEqns9357b8e7
public import Spec.CheckEqns96599965
public import Spec.CheckEqns27f5a111
public import Spec.CheckEqnsa9999f9d
public import Spec.CheckEqns99f663fc
public import Spec.CheckEqns549e892e
public import Spec.CheckEqnsb2135e5f
public import Spec.CheckEqnsa2bac13a
public import Spec.CheckEqns847dc4e8
public import Spec.CheckEqnsa76df7ea
public import Spec.CheckEqnscfc2cb26
public import Spec.CheckEqns51de5471
public import Spec.CheckEqns400ee274
public import Spec.CheckEqns409934e9
public import Spec.CheckEqns42e72430
public import Spec.CheckEqnsa54efb2f
public import Spec.CheckEqnsc0003153
public import Spec.CheckEqnsf683194f
public import Spec.CheckEqnsc30dfcaa
public import Spec.CheckEqnsb80798a9
public import Spec.CheckEqns40ecf502
public import Spec.CheckEqns05f105f5
public import Spec.CheckEqns32605eff
public import Spec.CheckEqnsfb29645f
public import Spec.CheckEqnse29bf7ae
public import Spec.CheckEqnsf282dcf4
public import Spec.CheckEqnse18fedd2
public import Spec.CheckEqnsead59803
public import Spec.CheckEqnsee7d9714
public import Spec.CheckEqns195d6db7
public import Spec.CheckEqns99383d16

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

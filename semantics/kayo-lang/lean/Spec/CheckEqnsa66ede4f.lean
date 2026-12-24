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
public import Spec.CheckEqns0c85d450
public import Spec.CheckEqnsf59f2211
public import Spec.CheckEqns1259df7b
public import Spec.CheckEqnsef4ad8f8
public import Spec.CheckEqns15d2e0bc
public import Spec.CheckEqns1818239b
public import Spec.CheckEqns1a0c4c15
public import Spec.CheckEqns1ab4c8a3
public import Spec.CheckEqns1b04b3a3
public import Spec.CheckEqns1af27886
public import Spec.CheckEqns7e14156a
public import Spec.CheckEqnsdc353291
public import Spec.CheckEqns205b1b38
public import Spec.CheckEqns2152ba49
public import Spec.CheckEqns8292b8d8
public import Spec.CheckEqnsedaceeb6
public import Spec.CheckEqns8d003140
public import Spec.CheckEqnsbe5cc8a8
public import Spec.CheckEqns0c87e4a4
public import Spec.CheckEqnsf088bf56
public import Spec.CheckEqnsf22bc748
public import Spec.CheckEqns6e532922
public import Spec.CheckEqnsce00e327
public import Spec.CheckEqns81d07115
public import Spec.CheckEqns3caaa820
public import Spec.CheckEqns8a29e185
public import Spec.CheckEqns2137d138
public import Spec.CheckEqns8cd30430
public import Spec.CheckEqns7289400f
public import Spec.CheckEqns50d4332d
public import Spec.CheckEqns35d2db35
public import Spec.CheckEqns60afa3fe
public import Spec.CheckEqns6e5681a0
public import Spec.CheckEqns6eee4f3f
public import Spec.CheckEqnsf0cfea1d
public import Spec.CheckEqns73e6a712
public import Spec.CheckEqnsb18e80dc
public import Spec.CheckEqnsb7f043be
public import Spec.CheckEqns6a8f5223
public import Spec.CheckEqns900b8f95
public import Spec.CheckEqns1da0aa59
public import Spec.CheckEqns8839c559
public import Spec.CheckEqnsdc39a9f9
public import Spec.CheckEqns8b1ceab9
public import Spec.CheckEqnsc911c5c2
public import Spec.CheckEqnsb66997e0
public import Spec.CheckEqnsbc02734e
public import Spec.CheckEqns16f8dd42
public import Spec.CheckEqns96599965
public import Spec.CheckEqnsb80adc3b
public import Spec.CheckEqns98fb34a1
public import Spec.CheckEqnsbfb105be
public import Spec.CheckEqns99f663fc
public import Spec.CheckEqns79c0f14a
public import Spec.CheckEqnsb2135e5f
public import Spec.CheckEqnsa2bac13a
public import Spec.CheckEqnsa40ffcf4
public import Spec.CheckEqns847dc4e8
public import Spec.CheckEqnsa76df7ea
public import Spec.CheckEqns75c502eb
public import Spec.CheckEqnsc860b01f
public import Spec.CheckEqns65b202bb
public import Spec.CheckEqnse88c4b86
public import Spec.CheckEqns279faeb4
public import Spec.CheckEqnsa600c40c
public import Spec.CheckEqnsc0003153
public import Spec.CheckEqnse658fd3f
public import Spec.CheckEqns72cf09d5
public import Spec.CheckEqnsc30dfcaa
public import Spec.CheckEqnsb80798a9
public import Spec.CheckEqns40ecf502
public import Spec.CheckEqns05f105f5
public import Spec.CheckEqns32605eff
public import Spec.CheckEqns3502b754
public import Spec.CheckEqns91c1a709
public import Spec.CheckEqnse89da036
public import Spec.CheckEqnse18fedd2
public import Spec.CheckEqnsc7d975ad
public import Spec.CheckEqns5979b636
public import Spec.CheckEqnsee7d9714
public import Spec.CheckEqns195d6db7
public import Spec.CheckEqns33a3a43a
public import Spec.CheckEqns09535a3e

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

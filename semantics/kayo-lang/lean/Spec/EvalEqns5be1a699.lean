module
public import Spec.Eval
public import Spec.CheckEqns
public import Spec.ElaborateEqns
public import Spec.EvalBaseEqns
public import Spec.HelpersEqns
public import RegexSpec.RegexEqns
public import Spec.UsefulnessEqns
public import Spec.EvalEqns0827d0e6
public import Spec.EvalEqns4161539b
public import Spec.EvalEqnscfa0ca74
public import Spec.EvalEqns889a1949
public import Spec.EvalEqnse811a99f
public import Spec.EvalEqnsb3879d4e
public import Spec.EvalEqns65ae3bc0

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem eval_expr_step (k : Nat) (e : KExpr) (w : EvalWorld) (env : KayoMap String KVal) :
    __kayo_fn_eval_expr_fuel (k + 1) e w env =
      (do let v ← __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty; pure v.1) := by
  rw [eval_expr_succ]
  simp only [__kayo_body_eval_expr, KayoProg.run_bind, eval_expr_eff_request_run]
  cases __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty <;> rfl

theorem eval_expr_eff_Unit (k : Nat) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) .Unit w env effs = .ok (.Ok .Unit, effs) := by
  rw [eval_expr_eff_succ]
  rfl

theorem eval_expr_eff_Block (k : Nat) (b : KBlock) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.Block b) w env effs =
      __kayo_fn_eval_block_eff_fuel k b w env effs := by
  rw [eval_expr_eff_succ]
  exact eval_block_eff_request_run k b w env effs

theorem eval_expr_eff_HexLit (k : Nat) (h : String) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.HexLit h) w env effs =
      (do let n ← __kayo_fn_hex_integer h
          pure (.Ok (__kayo_fn_decimal_value n .Int), effs)) := by
  rw [eval_expr_eff_succ]
  simp only [__kayo_body_eval_expr_eff]
  cases __kayo_fn_hex_integer h <;> rfl

theorem eval_match_arms_eff_nil (k : Nat) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) [] v w env effs =
      .ok (.Refused "non-exhaustive-match", effs) := by
  rw [eval_match_arms_eff_succ]
  rfl

theorem eval_match_arms_eff_miss (k : Nat) (p : KPat) (wh : Option KBlock)
    (rhs : KExpr) (rest : List KMatchArm) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal)
    (regular : __kayo_fn_is_temporal_pat p = none)
    (miss : __kayo_fn_match_pat p v KayoMap.empty = .ok none) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) (.Arm p wh rhs :: rest) v w env effs =
      __kayo_fn_eval_match_arms_eff_fuel k rest v w env effs := by
  rw [eval_match_arms_eff_succ]
  simp only [__kayo_body_eval_match_arms_eff, regular, miss, KayoProg.run_bind,
    KayoBody.lift, KayoProg.run_lift, eval_match_arms_eff_request_run]

end KayoSpec

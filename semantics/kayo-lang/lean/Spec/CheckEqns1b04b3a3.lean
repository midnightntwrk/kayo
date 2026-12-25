module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem linear_value_zero (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    __kayo_fn_linear_value_fuel 0 e scope values = .timeout := rfl

theorem linear_value_raw_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    runFuel kayo_linear_value_step (__k + 1) (.call_linear_value e scope values) =
      tagOutcome kayo_linear_valueOut.ret_linear_value (KayoProg.run (__kayo_body_linear_value e scope values) (runFuel kayo_linear_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_linear_value e scope values) (runFuel kayo_linear_value_step __k) kayo_linear_valueOut.ret_linear_value

theorem linear_value_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    __kayo_fn_linear_value_fuel (__k + 1) e scope values = KayoProg.run (__kayo_body_linear_value e scope values) (runFuel kayo_linear_value_step __k) := by
  unfold __kayo_fn_linear_value_fuel
  rw [linear_value_raw_succ]
  cases KayoProg.run (__kayo_body_linear_value e scope values) (runFuel kayo_linear_value_step __k) <;> rfl

theorem linear_value_dispatch (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    runFuel kayo_linear_value_step __k (.call_linear_value e scope values) = tagOutcome kayo_linear_valueOut.ret_linear_value (__kayo_fn_linear_value_fuel __k e scope values) := by
  cases __k with
  | zero => rfl
  | succ k => rw [linear_value_raw_succ, linear_value_succ]

theorem linear_value_return_tag (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) (__out : kayo_linear_valueOut)
    (__h : runFuel kayo_linear_value_step __k (.call_linear_value e scope values) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_linear_value __v ∧ __kayo_fn_linear_value_fuel __k e scope values = .ok __v := by
  rw [linear_value_dispatch] at __h
  cases __r : __kayo_fn_linear_value_fuel __k e scope values <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem linear_value_request_eval {ε : Type} (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_linear_value (ε := ε) e scope values) (runFuel kayo_linear_value_step __k) =
      match __kayo_fn_linear_value_fuel __k e scope values with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_linear_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, linear_value_dispatch]
  cases __kayo_fn_linear_value_fuel __k e scope values <;> rfl

theorem linear_value_request_run (__k : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_linear_value (ε := Empty) e scope values) (runFuel kayo_linear_value_step __k) = __kayo_fn_linear_value_fuel __k e scope values := by
  unfold KayoProg.run
  rw [linear_value_request_eval]
  cases __kayo_fn_linear_value_fuel __k e scope values <;> rfl


end KayoSpec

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

theorem v2_is_nat_form_zero (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_form_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_form_raw_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_form_step (__k + 1) (.call_v2_is_nat_form t consts) =
      tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) kayo_v2_is_nat_formOut.ret_v2_is_nat_form

theorem v2_is_nat_form_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_form_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) := by
  unfold __kayo_fn_v2_is_nat_form_fuel
  rw [v2_is_nat_form_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) <;> rfl

theorem v2_is_nat_form_dispatch (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (__kayo_fn_v2_is_nat_form_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_form_raw_succ, v2_is_nat_form_succ]

theorem v2_is_nat_form_return_tag (__k : Nat) (t : KType) (consts : (KayoMap String Int)) (__out : kayo_v2_is_nat_formOut)
    (__h : runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_form __v ∧ __kayo_fn_v2_is_nat_form_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_form_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_form_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_is_nat_form (ε := ε) t consts) (runFuel kayo_v2_is_nat_form_step __k) =
      match __kayo_fn_v2_is_nat_form_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_form KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_form_dispatch]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl

theorem v2_is_nat_form_request_run (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_is_nat_form (ε := Empty) t consts) (runFuel kayo_v2_is_nat_form_step __k) = __kayo_fn_v2_is_nat_form_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_form_request_eval]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl


end KayoSpec

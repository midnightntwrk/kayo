module
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem params_ok_zero (params : (List String)) (s : KoreSort) :
    __kayo_fn_params_ok_fuel 0 params s = .timeout := rfl

theorem params_ok_raw_succ (__k : Nat) (params : (List String)) (s : KoreSort) :
    runFuel kayo_params_ok_step (__k + 1) (.call_params_ok params s) =
      tagOutcome kayo_params_okOut.ret_params_ok (KayoProg.run (__kayo_body_params_ok params s) (runFuel kayo_params_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_params_ok params s) (runFuel kayo_params_ok_step __k) kayo_params_okOut.ret_params_ok

theorem params_ok_succ (__k : Nat) (params : (List String)) (s : KoreSort) :
    __kayo_fn_params_ok_fuel (__k + 1) params s = KayoProg.run (__kayo_body_params_ok params s) (runFuel kayo_params_ok_step __k) := by
  unfold __kayo_fn_params_ok_fuel
  rw [params_ok_raw_succ]
  cases KayoProg.run (__kayo_body_params_ok params s) (runFuel kayo_params_ok_step __k) <;> rfl

theorem params_ok_dispatch (__k : Nat) (params : (List String)) (s : KoreSort) :
    runFuel kayo_params_ok_step __k (.call_params_ok params s) = tagOutcome kayo_params_okOut.ret_params_ok (__kayo_fn_params_ok_fuel __k params s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [params_ok_raw_succ, params_ok_succ]

theorem params_ok_return_tag (__k : Nat) (params : (List String)) (s : KoreSort) (__out : kayo_params_okOut)
    (__h : runFuel kayo_params_ok_step __k (.call_params_ok params s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_params_ok __v ∧ __kayo_fn_params_ok_fuel __k params s = .ok __v := by
  rw [params_ok_dispatch] at __h
  cases __r : __kayo_fn_params_ok_fuel __k params s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem params_ok_request_eval {ε : Type} (__k : Nat) (params : (List String)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_params_ok (ε := ε) params s) (runFuel kayo_params_ok_step __k) =
      match __kayo_fn_params_ok_fuel __k params s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_params_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, params_ok_dispatch]
  cases __kayo_fn_params_ok_fuel __k params s <;> rfl

theorem params_ok_request_run (__k : Nat) (params : (List String)) (s : KoreSort) :
    KayoProg.run (__kayo_req_params_ok (ε := Empty) params s) (runFuel kayo_params_ok_step __k) = __kayo_fn_params_ok_fuel __k params s := by
  unfold KayoProg.run
  rw [params_ok_request_eval]
  cases __kayo_fn_params_ok_fuel __k params s <;> rfl


end KayoSpec

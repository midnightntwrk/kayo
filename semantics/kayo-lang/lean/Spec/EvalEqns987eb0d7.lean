module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem coerce_payload_zero (args : (List KVal)) (tys : (List KType)) :
    __kayo_fn_coerce_payload_fuel 0 args tys = .timeout := rfl

theorem coerce_payload_raw_succ (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    runFuel kayo_coerce_payload_step (__k + 1) (.call_coerce_payload args tys) =
      tagOutcome kayo_coerce_payloadOut.ret_coerce_payload (KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) kayo_coerce_payloadOut.ret_coerce_payload

theorem coerce_payload_succ (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    __kayo_fn_coerce_payload_fuel (__k + 1) args tys = KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) := by
  unfold __kayo_fn_coerce_payload_fuel
  rw [coerce_payload_raw_succ]
  cases KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) <;> rfl

theorem coerce_payload_dispatch (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    runFuel kayo_coerce_payload_step __k (.call_coerce_payload args tys) = tagOutcome kayo_coerce_payloadOut.ret_coerce_payload (__kayo_fn_coerce_payload_fuel __k args tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coerce_payload_raw_succ, coerce_payload_succ]

theorem coerce_payload_return_tag (__k : Nat) (args : (List KVal)) (tys : (List KType)) (__out : kayo_coerce_payloadOut)
    (__h : runFuel kayo_coerce_payload_step __k (.call_coerce_payload args tys) = .ok __out) :
    ∃ __v : (List KVal), __out = .ret_coerce_payload __v ∧ __kayo_fn_coerce_payload_fuel __k args tys = .ok __v := by
  rw [coerce_payload_dispatch] at __h
  cases __r : __kayo_fn_coerce_payload_fuel __k args tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coerce_payload_request_eval {ε : Type} (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_coerce_payload (ε := ε) args tys) (runFuel kayo_coerce_payload_step __k) =
      match __kayo_fn_coerce_payload_fuel __k args tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coerce_payload KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coerce_payload_dispatch]
  cases __kayo_fn_coerce_payload_fuel __k args tys <;> rfl

theorem coerce_payload_request_run (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_coerce_payload (ε := Empty) args tys) (runFuel kayo_coerce_payload_step __k) = __kayo_fn_coerce_payload_fuel __k args tys := by
  unfold KayoProg.run
  rw [coerce_payload_request_eval]
  cases __kayo_fn_coerce_payload_fuel __k args tys <;> rfl


end KayoSpec

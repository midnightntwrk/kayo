module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_unwrap_zero (p : KorePattern) :
    __kayo_fn_rf_unwrap_fuel 0 p = .timeout := rfl

theorem rf_unwrap_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_unwrap_step (__k + 1) (.call_rf_unwrap p) =
      tagOutcome kayo_rf_unwrapOut.ret_rf_unwrap (KayoProg.run (__kayo_body_rf_unwrap p) (runFuel kayo_rf_unwrap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_unwrap p) (runFuel kayo_rf_unwrap_step __k) kayo_rf_unwrapOut.ret_rf_unwrap

theorem rf_unwrap_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_unwrap_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_unwrap p) (runFuel kayo_rf_unwrap_step __k) := by
  unfold __kayo_fn_rf_unwrap_fuel
  rw [rf_unwrap_raw_succ]
  cases KayoProg.run (__kayo_body_rf_unwrap p) (runFuel kayo_rf_unwrap_step __k) <;> rfl

theorem rf_unwrap_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_unwrap_step __k (.call_rf_unwrap p) = tagOutcome kayo_rf_unwrapOut.ret_rf_unwrap (__kayo_fn_rf_unwrap_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_unwrap_raw_succ, rf_unwrap_succ]

theorem rf_unwrap_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_unwrapOut)
    (__h : runFuel kayo_rf_unwrap_step __k (.call_rf_unwrap p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_rf_unwrap __v ∧ __kayo_fn_rf_unwrap_fuel __k p = .ok __v := by
  rw [rf_unwrap_dispatch] at __h
  cases __r : __kayo_fn_rf_unwrap_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_unwrap_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_unwrap (ε := ε) p) (runFuel kayo_rf_unwrap_step __k) =
      match __kayo_fn_rf_unwrap_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_unwrap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_unwrap_dispatch]
  cases __kayo_fn_rf_unwrap_fuel __k p <;> rfl

theorem rf_unwrap_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_unwrap (ε := Empty) p) (runFuel kayo_rf_unwrap_step __k) = __kayo_fn_rf_unwrap_fuel __k p := by
  unfold KayoProg.run
  rw [rf_unwrap_request_eval]
  cases __kayo_fn_rf_unwrap_fuel __k p <;> rfl


end KayoSpec

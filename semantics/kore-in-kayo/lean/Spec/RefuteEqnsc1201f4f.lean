module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_bounded_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_bounded_fuel 0 kb p = .timeout := rfl

theorem rf_bounded_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_bounded_step (__k + 1) (.call_rf_bounded kb p) =
      tagOutcome kayo_rf_boundedOut.ret_rf_bounded (KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) kayo_rf_boundedOut.ret_rf_bounded

theorem rf_bounded_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_bounded_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) := by
  unfold __kayo_fn_rf_bounded_fuel
  rw [rf_bounded_raw_succ]
  cases KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) <;> rfl

theorem rf_bounded_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_bounded_step __k (.call_rf_bounded kb p) = tagOutcome kayo_rf_boundedOut.ret_rf_bounded (__kayo_fn_rf_bounded_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_bounded_raw_succ, rf_bounded_succ]

theorem rf_bounded_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_boundedOut)
    (__h : runFuel kayo_rf_bounded_step __k (.call_rf_bounded kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_bounded __v ∧ __kayo_fn_rf_bounded_fuel __k kb p = .ok __v := by
  rw [rf_bounded_dispatch] at __h
  cases __r : __kayo_fn_rf_bounded_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_bounded_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_bounded (ε := ε) kb p) (runFuel kayo_rf_bounded_step __k) =
      match __kayo_fn_rf_bounded_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_bounded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_bounded_dispatch]
  cases __kayo_fn_rf_bounded_fuel __k kb p <;> rfl

theorem rf_bounded_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_bounded (ε := Empty) kb p) (runFuel kayo_rf_bounded_step __k) = __kayo_fn_rf_bounded_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_bounded_request_eval]
  cases __kayo_fn_rf_bounded_fuel __k kb p <;> rfl


end KayoSpec

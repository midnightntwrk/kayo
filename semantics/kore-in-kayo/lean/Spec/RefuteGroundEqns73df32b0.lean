module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_shallow_zero (fuel : Int) (p : KorePattern) :
    __kayo_fn_gk_shallow_fuel 0 fuel p = .timeout := rfl

theorem gk_shallow_raw_succ (__k : Nat) (fuel : Int) (p : KorePattern) :
    runFuel kayo_gk_shallow_step (__k + 1) (.call_gk_shallow fuel p) =
      tagOutcome kayo_gk_shallowOut.ret_gk_shallow (KayoProg.run (__kayo_body_gk_shallow fuel p) (runFuel kayo_gk_shallow_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_shallow fuel p) (runFuel kayo_gk_shallow_step __k) kayo_gk_shallowOut.ret_gk_shallow

theorem gk_shallow_succ (__k : Nat) (fuel : Int) (p : KorePattern) :
    __kayo_fn_gk_shallow_fuel (__k + 1) fuel p = KayoProg.run (__kayo_body_gk_shallow fuel p) (runFuel kayo_gk_shallow_step __k) := by
  unfold __kayo_fn_gk_shallow_fuel
  rw [gk_shallow_raw_succ]
  cases KayoProg.run (__kayo_body_gk_shallow fuel p) (runFuel kayo_gk_shallow_step __k) <;> rfl

theorem gk_shallow_dispatch (__k : Nat) (fuel : Int) (p : KorePattern) :
    runFuel kayo_gk_shallow_step __k (.call_gk_shallow fuel p) = tagOutcome kayo_gk_shallowOut.ret_gk_shallow (__kayo_fn_gk_shallow_fuel __k fuel p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_shallow_raw_succ, gk_shallow_succ]

theorem gk_shallow_return_tag (__k : Nat) (fuel : Int) (p : KorePattern) (__out : kayo_gk_shallowOut)
    (__h : runFuel kayo_gk_shallow_step __k (.call_gk_shallow fuel p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_shallow __v ∧ __kayo_fn_gk_shallow_fuel __k fuel p = .ok __v := by
  rw [gk_shallow_dispatch] at __h
  cases __r : __kayo_fn_gk_shallow_fuel __k fuel p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_shallow_request_eval {ε : Type} (__k : Nat) (fuel : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_shallow (ε := ε) fuel p) (runFuel kayo_gk_shallow_step __k) =
      match __kayo_fn_gk_shallow_fuel __k fuel p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_shallow KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_shallow_dispatch]
  cases __kayo_fn_gk_shallow_fuel __k fuel p <;> rfl

theorem gk_shallow_request_run (__k : Nat) (fuel : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_shallow (ε := Empty) fuel p) (runFuel kayo_gk_shallow_step __k) = __kayo_fn_gk_shallow_fuel __k fuel p := by
  unfold KayoProg.run
  rw [gk_shallow_request_eval]
  cases __kayo_fn_gk_shallow_fuel __k fuel p <;> rfl


end KayoSpec

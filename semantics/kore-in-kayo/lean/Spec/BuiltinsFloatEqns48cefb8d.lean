module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem exp_sum_zero (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_exp_sum_fuel 0 r w fuel k t s = .timeout := rfl

theorem exp_sum_raw_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_exp_sum_step (__k + 1) (.call_exp_sum r w fuel k t s) =
      tagOutcome kayo_exp_sumOut.ret_exp_sum (KayoProg.run (__kayo_body_exp_sum r w fuel k t s) (runFuel kayo_exp_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exp_sum r w fuel k t s) (runFuel kayo_exp_sum_step __k) kayo_exp_sumOut.ret_exp_sum

theorem exp_sum_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_exp_sum_fuel (__k + 1) r w fuel k t s = KayoProg.run (__kayo_body_exp_sum r w fuel k t s) (runFuel kayo_exp_sum_step __k) := by
  unfold __kayo_fn_exp_sum_fuel
  rw [exp_sum_raw_succ]
  cases KayoProg.run (__kayo_body_exp_sum r w fuel k t s) (runFuel kayo_exp_sum_step __k) <;> rfl

theorem exp_sum_dispatch (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_exp_sum_step __k (.call_exp_sum r w fuel k t s) = tagOutcome kayo_exp_sumOut.ret_exp_sum (__kayo_fn_exp_sum_fuel __k r w fuel k t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exp_sum_raw_succ, exp_sum_succ]

theorem exp_sum_return_tag (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) (__out : kayo_exp_sumOut)
    (__h : runFuel kayo_exp_sum_step __k (.call_exp_sum r w fuel k t s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_exp_sum __v ∧ __kayo_fn_exp_sum_fuel __k r w fuel k t s = .ok __v := by
  rw [exp_sum_dispatch] at __h
  cases __r : __kayo_fn_exp_sum_fuel __k r w fuel k t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exp_sum_request_eval {ε : Type} (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.eval (__kayo_req_exp_sum (ε := ε) r w fuel k t s) (runFuel kayo_exp_sum_step __k) =
      match __kayo_fn_exp_sum_fuel __k r w fuel k t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exp_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exp_sum_dispatch]
  cases __kayo_fn_exp_sum_fuel __k r w fuel k t s <;> rfl

theorem exp_sum_request_run (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.run (__kayo_req_exp_sum (ε := Empty) r w fuel k t s) (runFuel kayo_exp_sum_step __k) = __kayo_fn_exp_sum_fuel __k r w fuel k t s := by
  unfold KayoProg.run
  rw [exp_sum_request_eval]
  cases __kayo_fn_exp_sum_fuel __k r w fuel k t s <;> rfl


theorem odd_sum_zero (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_odd_sum_fuel 0 r w fuel k t s = .timeout := rfl

theorem odd_sum_raw_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_odd_sum_step (__k + 1) (.call_odd_sum r w fuel k t s) =
      tagOutcome kayo_odd_sumOut.ret_odd_sum (KayoProg.run (__kayo_body_odd_sum r w fuel k t s) (runFuel kayo_odd_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_odd_sum r w fuel k t s) (runFuel kayo_odd_sum_step __k) kayo_odd_sumOut.ret_odd_sum

theorem odd_sum_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_odd_sum_fuel (__k + 1) r w fuel k t s = KayoProg.run (__kayo_body_odd_sum r w fuel k t s) (runFuel kayo_odd_sum_step __k) := by
  unfold __kayo_fn_odd_sum_fuel
  rw [odd_sum_raw_succ]
  cases KayoProg.run (__kayo_body_odd_sum r w fuel k t s) (runFuel kayo_odd_sum_step __k) <;> rfl

theorem odd_sum_dispatch (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_odd_sum_step __k (.call_odd_sum r w fuel k t s) = tagOutcome kayo_odd_sumOut.ret_odd_sum (__kayo_fn_odd_sum_fuel __k r w fuel k t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [odd_sum_raw_succ, odd_sum_succ]

theorem odd_sum_return_tag (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) (__out : kayo_odd_sumOut)
    (__h : runFuel kayo_odd_sum_step __k (.call_odd_sum r w fuel k t s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_odd_sum __v ∧ __kayo_fn_odd_sum_fuel __k r w fuel k t s = .ok __v := by
  rw [odd_sum_dispatch] at __h
  cases __r : __kayo_fn_odd_sum_fuel __k r w fuel k t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem odd_sum_request_eval {ε : Type} (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.eval (__kayo_req_odd_sum (ε := ε) r w fuel k t s) (runFuel kayo_odd_sum_step __k) =
      match __kayo_fn_odd_sum_fuel __k r w fuel k t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_odd_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, odd_sum_dispatch]
  cases __kayo_fn_odd_sum_fuel __k r w fuel k t s <;> rfl

theorem odd_sum_request_run (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.run (__kayo_req_odd_sum (ε := Empty) r w fuel k t s) (runFuel kayo_odd_sum_step __k) = __kayo_fn_odd_sum_fuel __k r w fuel k t s := by
  unfold KayoProg.run
  rw [odd_sum_request_eval]
  cases __kayo_fn_odd_sum_fuel __k r w fuel k t s <;> rfl


end KayoSpec

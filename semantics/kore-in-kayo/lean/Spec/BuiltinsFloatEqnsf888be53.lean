module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem power_sum_zero (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_power_sum_fuel 0 alternate u w fuel k p s = .timeout := rfl

theorem power_sum_raw_succ (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_power_sum_step (__k + 1) (.call_power_sum alternate u w fuel k p s) =
      tagOutcome kayo_power_sumOut.ret_power_sum (KayoProg.run (__kayo_body_power_sum alternate u w fuel k p s) (runFuel kayo_power_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_power_sum alternate u w fuel k p s) (runFuel kayo_power_sum_step __k) kayo_power_sumOut.ret_power_sum

theorem power_sum_succ (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_power_sum_fuel (__k + 1) alternate u w fuel k p s = KayoProg.run (__kayo_body_power_sum alternate u w fuel k p s) (runFuel kayo_power_sum_step __k) := by
  unfold __kayo_fn_power_sum_fuel
  rw [power_sum_raw_succ]
  cases KayoProg.run (__kayo_body_power_sum alternate u w fuel k p s) (runFuel kayo_power_sum_step __k) <;> rfl

theorem power_sum_dispatch (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_power_sum_step __k (.call_power_sum alternate u w fuel k p s) = tagOutcome kayo_power_sumOut.ret_power_sum (__kayo_fn_power_sum_fuel __k alternate u w fuel k p s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [power_sum_raw_succ, power_sum_succ]

theorem power_sum_return_tag (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) (__out : kayo_power_sumOut)
    (__h : runFuel kayo_power_sum_step __k (.call_power_sum alternate u w fuel k p s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_power_sum __v ∧ __kayo_fn_power_sum_fuel __k alternate u w fuel k p s = .ok __v := by
  rw [power_sum_dispatch] at __h
  cases __r : __kayo_fn_power_sum_fuel __k alternate u w fuel k p s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem power_sum_request_eval {ε : Type} (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.eval (__kayo_req_power_sum (ε := ε) alternate u w fuel k p s) (runFuel kayo_power_sum_step __k) =
      match __kayo_fn_power_sum_fuel __k alternate u w fuel k p s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_power_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, power_sum_dispatch]
  cases __kayo_fn_power_sum_fuel __k alternate u w fuel k p s <;> rfl

theorem power_sum_request_run (__k : Nat) (alternate : Bool) (u : Int) (w : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.run (__kayo_req_power_sum (ε := Empty) alternate u w fuel k p s) (runFuel kayo_power_sum_step __k) = __kayo_fn_power_sum_fuel __k alternate u w fuel k p s := by
  unfold KayoProg.run
  rw [power_sum_request_eval]
  cases __kayo_fn_power_sum_fuel __k alternate u w fuel k p s <;> rfl


theorem trim_end_zero (s : String) (n : UInt64) :
    __kayo_fn_trim_end_fuel 0 s n = .timeout := rfl

theorem trim_end_raw_succ (__k : Nat) (s : String) (n : UInt64) :
    runFuel kayo_trim_end_step (__k + 1) (.call_trim_end s n) =
      tagOutcome kayo_trim_endOut.ret_trim_end (KayoProg.run (__kayo_body_trim_end s n) (runFuel kayo_trim_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_trim_end s n) (runFuel kayo_trim_end_step __k) kayo_trim_endOut.ret_trim_end

theorem trim_end_succ (__k : Nat) (s : String) (n : UInt64) :
    __kayo_fn_trim_end_fuel (__k + 1) s n = KayoProg.run (__kayo_body_trim_end s n) (runFuel kayo_trim_end_step __k) := by
  unfold __kayo_fn_trim_end_fuel
  rw [trim_end_raw_succ]
  cases KayoProg.run (__kayo_body_trim_end s n) (runFuel kayo_trim_end_step __k) <;> rfl

theorem trim_end_dispatch (__k : Nat) (s : String) (n : UInt64) :
    runFuel kayo_trim_end_step __k (.call_trim_end s n) = tagOutcome kayo_trim_endOut.ret_trim_end (__kayo_fn_trim_end_fuel __k s n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [trim_end_raw_succ, trim_end_succ]

theorem trim_end_return_tag (__k : Nat) (s : String) (n : UInt64) (__out : kayo_trim_endOut)
    (__h : runFuel kayo_trim_end_step __k (.call_trim_end s n) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_trim_end __v ∧ __kayo_fn_trim_end_fuel __k s n = .ok __v := by
  rw [trim_end_dispatch] at __h
  cases __r : __kayo_fn_trim_end_fuel __k s n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem trim_end_request_eval {ε : Type} (__k : Nat) (s : String) (n : UInt64) :
    KayoProg.eval (__kayo_req_trim_end (ε := ε) s n) (runFuel kayo_trim_end_step __k) =
      match __kayo_fn_trim_end_fuel __k s n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_trim_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, trim_end_dispatch]
  cases __kayo_fn_trim_end_fuel __k s n <;> rfl

theorem trim_end_request_run (__k : Nat) (s : String) (n : UInt64) :
    KayoProg.run (__kayo_req_trim_end (ε := Empty) s n) (runFuel kayo_trim_end_step __k) = __kayo_fn_trim_end_fuel __k s n := by
  unfold KayoProg.run
  rw [trim_end_request_eval]
  cases __kayo_fn_trim_end_fuel __k s n <;> rfl


theorem even_sum_zero (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_even_sum_fuel 0 r w fuel k t s = .timeout := rfl

theorem even_sum_raw_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_even_sum_step (__k + 1) (.call_even_sum r w fuel k t s) =
      tagOutcome kayo_even_sumOut.ret_even_sum (KayoProg.run (__kayo_body_even_sum r w fuel k t s) (runFuel kayo_even_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_even_sum r w fuel k t s) (runFuel kayo_even_sum_step __k) kayo_even_sumOut.ret_even_sum

theorem even_sum_succ (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    __kayo_fn_even_sum_fuel (__k + 1) r w fuel k t s = KayoProg.run (__kayo_body_even_sum r w fuel k t s) (runFuel kayo_even_sum_step __k) := by
  unfold __kayo_fn_even_sum_fuel
  rw [even_sum_raw_succ]
  cases KayoProg.run (__kayo_body_even_sum r w fuel k t s) (runFuel kayo_even_sum_step __k) <;> rfl

theorem even_sum_dispatch (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    runFuel kayo_even_sum_step __k (.call_even_sum r w fuel k t s) = tagOutcome kayo_even_sumOut.ret_even_sum (__kayo_fn_even_sum_fuel __k r w fuel k t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [even_sum_raw_succ, even_sum_succ]

theorem even_sum_return_tag (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) (__out : kayo_even_sumOut)
    (__h : runFuel kayo_even_sum_step __k (.call_even_sum r w fuel k t s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_even_sum __v ∧ __kayo_fn_even_sum_fuel __k r w fuel k t s = .ok __v := by
  rw [even_sum_dispatch] at __h
  cases __r : __kayo_fn_even_sum_fuel __k r w fuel k t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem even_sum_request_eval {ε : Type} (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.eval (__kayo_req_even_sum (ε := ε) r w fuel k t s) (runFuel kayo_even_sum_step __k) =
      match __kayo_fn_even_sum_fuel __k r w fuel k t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_even_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, even_sum_dispatch]
  cases __kayo_fn_even_sum_fuel __k r w fuel k t s <;> rfl

theorem even_sum_request_run (__k : Nat) (r : Int) (w : Int) (fuel : Int) (k : Int) (t : Int) (s : Int) :
    KayoProg.run (__kayo_req_even_sum (ε := Empty) r w fuel k t s) (runFuel kayo_even_sum_step __k) = __kayo_fn_even_sum_fuel __k r w fuel k t s := by
  unfold KayoProg.run
  rw [even_sum_request_eval]
  cases __kayo_fn_even_sum_fuel __k r w fuel k t s <;> rfl


end KayoSpec

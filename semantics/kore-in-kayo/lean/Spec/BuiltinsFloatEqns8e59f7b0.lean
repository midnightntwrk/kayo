module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem digits_reaching_zero (target : Int) (pw : Int) (d : Int) :
    __kayo_fn_digits_reaching_fuel 0 target pw d = .timeout := rfl

theorem digits_reaching_raw_succ (__k : Nat) (target : Int) (pw : Int) (d : Int) :
    runFuel kayo_digits_reaching_step (__k + 1) (.call_digits_reaching target pw d) =
      tagOutcome kayo_digits_reachingOut.ret_digits_reaching (KayoProg.run (__kayo_body_digits_reaching target pw d) (runFuel kayo_digits_reaching_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_digits_reaching target pw d) (runFuel kayo_digits_reaching_step __k) kayo_digits_reachingOut.ret_digits_reaching

theorem digits_reaching_succ (__k : Nat) (target : Int) (pw : Int) (d : Int) :
    __kayo_fn_digits_reaching_fuel (__k + 1) target pw d = KayoProg.run (__kayo_body_digits_reaching target pw d) (runFuel kayo_digits_reaching_step __k) := by
  unfold __kayo_fn_digits_reaching_fuel
  rw [digits_reaching_raw_succ]
  cases KayoProg.run (__kayo_body_digits_reaching target pw d) (runFuel kayo_digits_reaching_step __k) <;> rfl

theorem digits_reaching_dispatch (__k : Nat) (target : Int) (pw : Int) (d : Int) :
    runFuel kayo_digits_reaching_step __k (.call_digits_reaching target pw d) = tagOutcome kayo_digits_reachingOut.ret_digits_reaching (__kayo_fn_digits_reaching_fuel __k target pw d) := by
  cases __k with
  | zero => rfl
  | succ k => rw [digits_reaching_raw_succ, digits_reaching_succ]

theorem digits_reaching_return_tag (__k : Nat) (target : Int) (pw : Int) (d : Int) (__out : kayo_digits_reachingOut)
    (__h : runFuel kayo_digits_reaching_step __k (.call_digits_reaching target pw d) = .ok __out) :
    ∃ __v : Int, __out = .ret_digits_reaching __v ∧ __kayo_fn_digits_reaching_fuel __k target pw d = .ok __v := by
  rw [digits_reaching_dispatch] at __h
  cases __r : __kayo_fn_digits_reaching_fuel __k target pw d <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem digits_reaching_request_eval {ε : Type} (__k : Nat) (target : Int) (pw : Int) (d : Int) :
    KayoProg.eval (__kayo_req_digits_reaching (ε := ε) target pw d) (runFuel kayo_digits_reaching_step __k) =
      match __kayo_fn_digits_reaching_fuel __k target pw d with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_digits_reaching KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, digits_reaching_dispatch]
  cases __kayo_fn_digits_reaching_fuel __k target pw d <;> rfl

theorem digits_reaching_request_run (__k : Nat) (target : Int) (pw : Int) (d : Int) :
    KayoProg.run (__kayo_req_digits_reaching (ε := Empty) target pw d) (runFuel kayo_digits_reaching_step __k) = __kayo_fn_digits_reaching_fuel __k target pw d := by
  unfold KayoProg.run
  rw [digits_reaching_request_eval]
  cases __kayo_fn_digits_reaching_fuel __k target pw d <;> rfl


theorem ln2_sum_zero (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_ln2_sum_fuel 0 fuel k p s = .timeout := rfl

theorem ln2_sum_raw_succ (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_ln2_sum_step (__k + 1) (.call_ln2_sum fuel k p s) =
      tagOutcome kayo_ln2_sumOut.ret_ln2_sum (KayoProg.run (__kayo_body_ln2_sum fuel k p s) (runFuel kayo_ln2_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ln2_sum fuel k p s) (runFuel kayo_ln2_sum_step __k) kayo_ln2_sumOut.ret_ln2_sum

theorem ln2_sum_succ (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_ln2_sum_fuel (__k + 1) fuel k p s = KayoProg.run (__kayo_body_ln2_sum fuel k p s) (runFuel kayo_ln2_sum_step __k) := by
  unfold __kayo_fn_ln2_sum_fuel
  rw [ln2_sum_raw_succ]
  cases KayoProg.run (__kayo_body_ln2_sum fuel k p s) (runFuel kayo_ln2_sum_step __k) <;> rfl

theorem ln2_sum_dispatch (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_ln2_sum_step __k (.call_ln2_sum fuel k p s) = tagOutcome kayo_ln2_sumOut.ret_ln2_sum (__kayo_fn_ln2_sum_fuel __k fuel k p s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ln2_sum_raw_succ, ln2_sum_succ]

theorem ln2_sum_return_tag (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) (__out : kayo_ln2_sumOut)
    (__h : runFuel kayo_ln2_sum_step __k (.call_ln2_sum fuel k p s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_ln2_sum __v ∧ __kayo_fn_ln2_sum_fuel __k fuel k p s = .ok __v := by
  rw [ln2_sum_dispatch] at __h
  cases __r : __kayo_fn_ln2_sum_fuel __k fuel k p s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ln2_sum_request_eval {ε : Type} (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.eval (__kayo_req_ln2_sum (ε := ε) fuel k p s) (runFuel kayo_ln2_sum_step __k) =
      match __kayo_fn_ln2_sum_fuel __k fuel k p s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ln2_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ln2_sum_dispatch]
  cases __kayo_fn_ln2_sum_fuel __k fuel k p s <;> rfl

theorem ln2_sum_request_run (__k : Nat) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.run (__kayo_req_ln2_sum (ε := Empty) fuel k p s) (runFuel kayo_ln2_sum_step __k) = __kayo_fn_ln2_sum_fuel __k fuel k p s := by
  unfold KayoProg.run
  rw [ln2_sum_request_eval]
  cases __kayo_fn_ln2_sum_fuel __k fuel k p s <;> rfl


end KayoSpec

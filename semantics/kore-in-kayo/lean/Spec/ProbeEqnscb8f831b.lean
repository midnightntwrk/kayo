module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_rounded_zero_zero (a : Ask) (floats : (List String)) (p : KorePattern) :
    __kayo_fn_holds_rounded_zero_fuel 0 a floats p = .timeout := rfl

theorem holds_rounded_zero_raw_succ (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) :
    runFuel kayo_holds_rounded_zero_step (__k + 1) (.call_holds_rounded_zero a floats p) =
      tagOutcome kayo_holds_rounded_zeroOut.ret_holds_rounded_zero (KayoProg.run (__kayo_body_holds_rounded_zero a floats p) (runFuel kayo_holds_rounded_zero_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_rounded_zero a floats p) (runFuel kayo_holds_rounded_zero_step __k) kayo_holds_rounded_zeroOut.ret_holds_rounded_zero

theorem holds_rounded_zero_succ (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) :
    __kayo_fn_holds_rounded_zero_fuel (__k + 1) a floats p = KayoProg.run (__kayo_body_holds_rounded_zero a floats p) (runFuel kayo_holds_rounded_zero_step __k) := by
  unfold __kayo_fn_holds_rounded_zero_fuel
  rw [holds_rounded_zero_raw_succ]
  cases KayoProg.run (__kayo_body_holds_rounded_zero a floats p) (runFuel kayo_holds_rounded_zero_step __k) <;> rfl

theorem holds_rounded_zero_dispatch (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) :
    runFuel kayo_holds_rounded_zero_step __k (.call_holds_rounded_zero a floats p) = tagOutcome kayo_holds_rounded_zeroOut.ret_holds_rounded_zero (__kayo_fn_holds_rounded_zero_fuel __k a floats p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_rounded_zero_raw_succ, holds_rounded_zero_succ]

theorem holds_rounded_zero_return_tag (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) (__out : kayo_holds_rounded_zeroOut)
    (__h : runFuel kayo_holds_rounded_zero_step __k (.call_holds_rounded_zero a floats p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_rounded_zero __v ∧ __kayo_fn_holds_rounded_zero_fuel __k a floats p = .ok __v := by
  rw [holds_rounded_zero_dispatch] at __h
  cases __r : __kayo_fn_holds_rounded_zero_fuel __k a floats p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_rounded_zero_request_eval {ε : Type} (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_rounded_zero (ε := ε) a floats p) (runFuel kayo_holds_rounded_zero_step __k) =
      match __kayo_fn_holds_rounded_zero_fuel __k a floats p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_rounded_zero KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_rounded_zero_dispatch]
  cases __kayo_fn_holds_rounded_zero_fuel __k a floats p <;> rfl

theorem holds_rounded_zero_request_run (__k : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_rounded_zero (ε := Empty) a floats p) (runFuel kayo_holds_rounded_zero_step __k) = __kayo_fn_holds_rounded_zero_fuel __k a floats p := by
  unfold KayoProg.run
  rw [holds_rounded_zero_request_eval]
  cases __kayo_fn_holds_rounded_zero_fuel __k a floats p <;> rfl


theorem is_condition_zero (p : KorePattern) :
    __kayo_fn_is_condition_fuel 0 p = .timeout := rfl

theorem is_condition_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_condition_step (__k + 1) (.call_is_condition p) =
      tagOutcome kayo_is_conditionOut.ret_is_condition (KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) kayo_is_conditionOut.ret_is_condition

theorem is_condition_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_is_condition_fuel (__k + 1) p = KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) := by
  unfold __kayo_fn_is_condition_fuel
  rw [is_condition_raw_succ]
  cases KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) <;> rfl

theorem is_condition_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_condition_step __k (.call_is_condition p) = tagOutcome kayo_is_conditionOut.ret_is_condition (__kayo_fn_is_condition_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [is_condition_raw_succ, is_condition_succ]

theorem is_condition_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_is_conditionOut)
    (__h : runFuel kayo_is_condition_step __k (.call_is_condition p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_is_condition __v ∧ __kayo_fn_is_condition_fuel __k p = .ok __v := by
  rw [is_condition_dispatch] at __h
  cases __r : __kayo_fn_is_condition_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem is_condition_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_is_condition (ε := ε) p) (runFuel kayo_is_condition_step __k) =
      match __kayo_fn_is_condition_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_is_condition KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, is_condition_dispatch]
  cases __kayo_fn_is_condition_fuel __k p <;> rfl

theorem is_condition_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_is_condition (ε := Empty) p) (runFuel kayo_is_condition_step __k) = __kayo_fn_is_condition_fuel __k p := by
  unfold KayoProg.run
  rw [is_condition_request_eval]
  cases __kayo_fn_is_condition_fuel __k p <;> rfl


theorem occurrences_zero (p : KorePattern) (f : String) :
    __kayo_fn_occurrences_fuel 0 p f = .timeout := rfl

theorem occurrences_raw_succ (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_occurrences_step (__k + 1) (.call_occurrences p f) =
      tagOutcome kayo_occurrencesOut.ret_occurrences (KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) kayo_occurrencesOut.ret_occurrences

theorem occurrences_succ (__k : Nat) (p : KorePattern) (f : String) :
    __kayo_fn_occurrences_fuel (__k + 1) p f = KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) := by
  unfold __kayo_fn_occurrences_fuel
  rw [occurrences_raw_succ]
  cases KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) <;> rfl

theorem occurrences_dispatch (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_occurrences_step __k (.call_occurrences p f) = tagOutcome kayo_occurrencesOut.ret_occurrences (__kayo_fn_occurrences_fuel __k p f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurrences_raw_succ, occurrences_succ]

theorem occurrences_return_tag (__k : Nat) (p : KorePattern) (f : String) (__out : kayo_occurrencesOut)
    (__h : runFuel kayo_occurrences_step __k (.call_occurrences p f) = .ok __out) :
    ∃ __v : Int, __out = .ret_occurrences __v ∧ __kayo_fn_occurrences_fuel __k p f = .ok __v := by
  rw [occurrences_dispatch] at __h
  cases __r : __kayo_fn_occurrences_fuel __k p f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurrences_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.eval (__kayo_req_occurrences (ε := ε) p f) (runFuel kayo_occurrences_step __k) =
      match __kayo_fn_occurrences_fuel __k p f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurrences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurrences_dispatch]
  cases __kayo_fn_occurrences_fuel __k p f <;> rfl

theorem occurrences_request_run (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.run (__kayo_req_occurrences (ε := Empty) p f) (runFuel kayo_occurrences_step __k) = __kayo_fn_occurrences_fuel __k p f := by
  unfold KayoProg.run
  rw [occurrences_request_eval]
  cases __kayo_fn_occurrences_fuel __k p f <;> rfl


end KayoSpec

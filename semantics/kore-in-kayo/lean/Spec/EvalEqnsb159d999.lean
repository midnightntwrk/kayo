module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem calls_function_m4eval_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m4eval_fuel 0 th p = .timeout := rfl

theorem calls_function_m4eval_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m4eval_step (__k + 1) (.call_calls_function_m4eval th p) =
      tagOutcome kayo_calls_function_m4evalOut.ret_calls_function_m4eval (KayoProg.run (__kayo_body_calls_function_m4eval th p) (runFuel kayo_calls_function_m4eval_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_function_m4eval th p) (runFuel kayo_calls_function_m4eval_step __k) kayo_calls_function_m4evalOut.ret_calls_function_m4eval

theorem calls_function_m4eval_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m4eval_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls_function_m4eval th p) (runFuel kayo_calls_function_m4eval_step __k) := by
  unfold __kayo_fn_calls_function_m4eval_fuel
  rw [calls_function_m4eval_raw_succ]
  cases KayoProg.run (__kayo_body_calls_function_m4eval th p) (runFuel kayo_calls_function_m4eval_step __k) <;> rfl

theorem calls_function_m4eval_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m4eval_step __k (.call_calls_function_m4eval th p) = tagOutcome kayo_calls_function_m4evalOut.ret_calls_function_m4eval (__kayo_fn_calls_function_m4eval_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_function_m4eval_raw_succ, calls_function_m4eval_succ]

theorem calls_function_m4eval_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calls_function_m4evalOut)
    (__h : runFuel kayo_calls_function_m4eval_step __k (.call_calls_function_m4eval th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_function_m4eval __v ∧ __kayo_fn_calls_function_m4eval_fuel __k th p = .ok __v := by
  rw [calls_function_m4eval_dispatch] at __h
  cases __r : __kayo_fn_calls_function_m4eval_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_function_m4eval_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_function_m4eval (ε := ε) th p) (runFuel kayo_calls_function_m4eval_step __k) =
      match __kayo_fn_calls_function_m4eval_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_function_m4eval KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_function_m4eval_dispatch]
  cases __kayo_fn_calls_function_m4eval_fuel __k th p <;> rfl

theorem calls_function_m4eval_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_function_m4eval (ε := Empty) th p) (runFuel kayo_calls_function_m4eval_step __k) = __kayo_fn_calls_function_m4eval_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_function_m4eval_request_eval]
  cases __kayo_fn_calls_function_m4eval_fuel __k th p <;> rfl


theorem resorted_zero (s : KoreSort) (c : KorePattern) :
    __kayo_fn_resorted_fuel 0 s c = .timeout := rfl

theorem resorted_raw_succ (__k : Nat) (s : KoreSort) (c : KorePattern) :
    runFuel kayo_resorted_step (__k + 1) (.call_resorted s c) =
      tagOutcome kayo_resortedOut.ret_resorted (KayoProg.run (__kayo_body_resorted s c) (runFuel kayo_resorted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resorted s c) (runFuel kayo_resorted_step __k) kayo_resortedOut.ret_resorted

theorem resorted_succ (__k : Nat) (s : KoreSort) (c : KorePattern) :
    __kayo_fn_resorted_fuel (__k + 1) s c = KayoProg.run (__kayo_body_resorted s c) (runFuel kayo_resorted_step __k) := by
  unfold __kayo_fn_resorted_fuel
  rw [resorted_raw_succ]
  cases KayoProg.run (__kayo_body_resorted s c) (runFuel kayo_resorted_step __k) <;> rfl

theorem resorted_dispatch (__k : Nat) (s : KoreSort) (c : KorePattern) :
    runFuel kayo_resorted_step __k (.call_resorted s c) = tagOutcome kayo_resortedOut.ret_resorted (__kayo_fn_resorted_fuel __k s c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resorted_raw_succ, resorted_succ]

theorem resorted_return_tag (__k : Nat) (s : KoreSort) (c : KorePattern) (__out : kayo_resortedOut)
    (__h : runFuel kayo_resorted_step __k (.call_resorted s c) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_resorted __v ∧ __kayo_fn_resorted_fuel __k s c = .ok __v := by
  rw [resorted_dispatch] at __h
  cases __r : __kayo_fn_resorted_fuel __k s c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resorted_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (c : KorePattern) :
    KayoProg.eval (__kayo_req_resorted (ε := ε) s c) (runFuel kayo_resorted_step __k) =
      match __kayo_fn_resorted_fuel __k s c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resorted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resorted_dispatch]
  cases __kayo_fn_resorted_fuel __k s c <;> rfl

theorem resorted_request_run (__k : Nat) (s : KoreSort) (c : KorePattern) :
    KayoProg.run (__kayo_req_resorted (ε := Empty) s c) (runFuel kayo_resorted_step __k) = __kayo_fn_resorted_fuel __k s c := by
  unfold KayoProg.run
  rw [resorted_request_eval]
  cases __kayo_fn_resorted_fuel __k s c <;> rfl


theorem facts_hold_zero (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    __kayo_fn_facts_hold_fuel 0 th fuel facts = .timeout := rfl

theorem facts_hold_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    runFuel kayo_facts_hold_step (__k + 1) (.call_facts_hold th fuel facts) =
      tagOutcome kayo_facts_holdOut.ret_facts_hold (KayoProg.run (__kayo_body_facts_hold th fuel facts) (runFuel kayo_facts_hold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_facts_hold th fuel facts) (runFuel kayo_facts_hold_step __k) kayo_facts_holdOut.ret_facts_hold

theorem facts_hold_succ (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    __kayo_fn_facts_hold_fuel (__k + 1) th fuel facts = KayoProg.run (__kayo_body_facts_hold th fuel facts) (runFuel kayo_facts_hold_step __k) := by
  unfold __kayo_fn_facts_hold_fuel
  rw [facts_hold_raw_succ]
  cases KayoProg.run (__kayo_body_facts_hold th fuel facts) (runFuel kayo_facts_hold_step __k) <;> rfl

theorem facts_hold_dispatch (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    runFuel kayo_facts_hold_step __k (.call_facts_hold th fuel facts) = tagOutcome kayo_facts_holdOut.ret_facts_hold (__kayo_fn_facts_hold_fuel __k th fuel facts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [facts_hold_raw_succ, facts_hold_succ]

theorem facts_hold_return_tag (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) (__out : kayo_facts_holdOut)
    (__h : runFuel kayo_facts_hold_step __k (.call_facts_hold th fuel facts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_facts_hold __v ∧ __kayo_fn_facts_hold_fuel __k th fuel facts = .ok __v := by
  rw [facts_hold_dispatch] at __h
  cases __r : __kayo_fn_facts_hold_fuel __k th fuel facts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem facts_hold_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_facts_hold (ε := ε) th fuel facts) (runFuel kayo_facts_hold_step __k) =
      match __kayo_fn_facts_hold_fuel __k th fuel facts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_facts_hold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, facts_hold_dispatch]
  cases __kayo_fn_facts_hold_fuel __k th fuel facts <;> rfl

theorem facts_hold_request_run (__k : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) :
    KayoProg.run (__kayo_req_facts_hold (ε := Empty) th fuel facts) (runFuel kayo_facts_hold_step __k) = __kayo_fn_facts_hold_fuel __k th fuel facts := by
  unfold KayoProg.run
  rw [facts_hold_request_eval]
  cases __kayo_fn_facts_hold_fuel __k th fuel facts <;> rfl


end KayoSpec

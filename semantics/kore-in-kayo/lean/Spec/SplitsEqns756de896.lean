module
public import Spec.Splits

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem called_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_called_fuel 0 th p = .timeout := rfl

theorem called_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_called_step (__k + 1) (.call_called th p) =
      tagOutcome kayo_calledOut.ret_called (KayoProg.run (__kayo_body_called th p) (runFuel kayo_called_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_called th p) (runFuel kayo_called_step __k) kayo_calledOut.ret_called

theorem called_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_called_fuel (__k + 1) th p = KayoProg.run (__kayo_body_called th p) (runFuel kayo_called_step __k) := by
  unfold __kayo_fn_called_fuel
  rw [called_raw_succ]
  cases KayoProg.run (__kayo_body_called th p) (runFuel kayo_called_step __k) <;> rfl

theorem called_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_called_step __k (.call_called th p) = tagOutcome kayo_calledOut.ret_called (__kayo_fn_called_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [called_raw_succ, called_succ]

theorem called_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calledOut)
    (__h : runFuel kayo_called_step __k (.call_called th p) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_called __v ∧ __kayo_fn_called_fuel __k th p = .ok __v := by
  rw [called_dispatch] at __h
  cases __r : __kayo_fn_called_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem called_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_called (ε := ε) th p) (runFuel kayo_called_step __k) =
      match __kayo_fn_called_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_called KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, called_dispatch]
  cases __kayo_fn_called_fuel __k th p <;> rfl

theorem called_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_called (ε := Empty) th p) (runFuel kayo_called_step __k) = __kayo_fn_called_fuel __k th p := by
  unfold KayoProg.run
  rw [called_request_eval]
  cases __kayo_fn_called_fuel __k th p <;> rfl


theorem two_way_calls_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_two_way_calls_fuel 0 th p acc = .timeout := rfl

theorem two_way_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_two_way_calls_step (__k + 1) (.call_two_way_calls th p acc) =
      tagOutcome kayo_two_way_callsOut.ret_two_way_calls (KayoProg.run (__kayo_body_two_way_calls th p acc) (runFuel kayo_two_way_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_two_way_calls th p acc) (runFuel kayo_two_way_calls_step __k) kayo_two_way_callsOut.ret_two_way_calls

theorem two_way_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_two_way_calls_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_two_way_calls th p acc) (runFuel kayo_two_way_calls_step __k) := by
  unfold __kayo_fn_two_way_calls_fuel
  rw [two_way_calls_raw_succ]
  cases KayoProg.run (__kayo_body_two_way_calls th p acc) (runFuel kayo_two_way_calls_step __k) <;> rfl

theorem two_way_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_two_way_calls_step __k (.call_two_way_calls th p acc) = tagOutcome kayo_two_way_callsOut.ret_two_way_calls (__kayo_fn_two_way_calls_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [two_way_calls_raw_succ, two_way_calls_succ]

theorem two_way_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_two_way_callsOut)
    (__h : runFuel kayo_two_way_calls_step __k (.call_two_way_calls th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_two_way_calls __v ∧ __kayo_fn_two_way_calls_fuel __k th p acc = .ok __v := by
  rw [two_way_calls_dispatch] at __h
  cases __r : __kayo_fn_two_way_calls_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem two_way_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_two_way_calls (ε := ε) th p acc) (runFuel kayo_two_way_calls_step __k) =
      match __kayo_fn_two_way_calls_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_two_way_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, two_way_calls_dispatch]
  cases __kayo_fn_two_way_calls_fuel __k th p acc <;> rfl

theorem two_way_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_two_way_calls (ε := Empty) th p acc) (runFuel kayo_two_way_calls_step __k) = __kayo_fn_two_way_calls_fuel __k th p acc := by
  unfold KayoProg.run
  rw [two_way_calls_request_eval]
  cases __kayo_fn_two_way_calls_fuel __k th p acc <;> rfl


end KayoSpec

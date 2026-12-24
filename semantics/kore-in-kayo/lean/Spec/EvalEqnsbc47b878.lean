module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem stuck_function_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_stuck_function_fuel 0 th p = .timeout := rfl

theorem stuck_function_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stuck_function_step (__k + 1) (.call_stuck_function th p) =
      tagOutcome kayo_stuck_functionOut.ret_stuck_function (KayoProg.run (__kayo_body_stuck_function th p) (runFuel kayo_stuck_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stuck_function th p) (runFuel kayo_stuck_function_step __k) kayo_stuck_functionOut.ret_stuck_function

theorem stuck_function_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_stuck_function_fuel (__k + 1) th p = KayoProg.run (__kayo_body_stuck_function th p) (runFuel kayo_stuck_function_step __k) := by
  unfold __kayo_fn_stuck_function_fuel
  rw [stuck_function_raw_succ]
  cases KayoProg.run (__kayo_body_stuck_function th p) (runFuel kayo_stuck_function_step __k) <;> rfl

theorem stuck_function_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stuck_function_step __k (.call_stuck_function th p) = tagOutcome kayo_stuck_functionOut.ret_stuck_function (__kayo_fn_stuck_function_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stuck_function_raw_succ, stuck_function_succ]

theorem stuck_function_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_stuck_functionOut)
    (__h : runFuel kayo_stuck_function_step __k (.call_stuck_function th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stuck_function __v ∧ __kayo_fn_stuck_function_fuel __k th p = .ok __v := by
  rw [stuck_function_dispatch] at __h
  cases __r : __kayo_fn_stuck_function_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stuck_function_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stuck_function (ε := ε) th p) (runFuel kayo_stuck_function_step __k) =
      match __kayo_fn_stuck_function_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stuck_function KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stuck_function_dispatch]
  cases __kayo_fn_stuck_function_fuel __k th p <;> rfl

theorem stuck_function_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_stuck_function (ε := Empty) th p) (runFuel kayo_stuck_function_step __k) = __kayo_fn_stuck_function_fuel __k th p := by
  unfold KayoProg.run
  rw [stuck_function_request_eval]
  cases __kayo_fn_stuck_function_fuel __k th p <;> rfl


theorem var_keys_zero (p : KorePattern) (acc : (List String)) :
    __kayo_fn_var_keys_fuel 0 p acc = .timeout := rfl

theorem var_keys_raw_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_var_keys_step (__k + 1) (.call_var_keys p acc) =
      tagOutcome kayo_var_keysOut.ret_var_keys (KayoProg.run (__kayo_body_var_keys p acc) (runFuel kayo_var_keys_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_var_keys p acc) (runFuel kayo_var_keys_step __k) kayo_var_keysOut.ret_var_keys

theorem var_keys_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_var_keys_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_var_keys p acc) (runFuel kayo_var_keys_step __k) := by
  unfold __kayo_fn_var_keys_fuel
  rw [var_keys_raw_succ]
  cases KayoProg.run (__kayo_body_var_keys p acc) (runFuel kayo_var_keys_step __k) <;> rfl

theorem var_keys_dispatch (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_var_keys_step __k (.call_var_keys p acc) = tagOutcome kayo_var_keysOut.ret_var_keys (__kayo_fn_var_keys_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [var_keys_raw_succ, var_keys_succ]

theorem var_keys_return_tag (__k : Nat) (p : KorePattern) (acc : (List String)) (__out : kayo_var_keysOut)
    (__h : runFuel kayo_var_keys_step __k (.call_var_keys p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_var_keys __v ∧ __kayo_fn_var_keys_fuel __k p acc = .ok __v := by
  rw [var_keys_dispatch] at __h
  cases __r : __kayo_fn_var_keys_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem var_keys_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_var_keys (ε := ε) p acc) (runFuel kayo_var_keys_step __k) =
      match __kayo_fn_var_keys_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_var_keys KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, var_keys_dispatch]
  cases __kayo_fn_var_keys_fuel __k p acc <;> rfl

theorem var_keys_request_run (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_var_keys (ε := Empty) p acc) (runFuel kayo_var_keys_step __k) = __kayo_fn_var_keys_fuel __k p acc := by
  unfold KayoProg.run
  rw [var_keys_request_eval]
  cases __kayo_fn_var_keys_fuel __k p acc <;> rfl


end KayoSpec

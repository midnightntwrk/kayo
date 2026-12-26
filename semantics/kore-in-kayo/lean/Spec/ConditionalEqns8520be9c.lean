module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem unsure_calls_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_calls_fuel 0 th p = .timeout := rfl

theorem unsure_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_calls_step (__k + 1) (.call_unsure_calls th p) =
      tagOutcome kayo_unsure_callsOut.ret_unsure_calls (KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) kayo_unsure_callsOut.ret_unsure_calls

theorem unsure_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_calls_fuel (__k + 1) th p = KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) := by
  unfold __kayo_fn_unsure_calls_fuel
  rw [unsure_calls_raw_succ]
  cases KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) <;> rfl

theorem unsure_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_calls_step __k (.call_unsure_calls th p) = tagOutcome kayo_unsure_callsOut.ret_unsure_calls (__kayo_fn_unsure_calls_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsure_calls_raw_succ, unsure_calls_succ]

theorem unsure_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_unsure_callsOut)
    (__h : runFuel kayo_unsure_calls_step __k (.call_unsure_calls th p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_unsure_calls __v ∧ __kayo_fn_unsure_calls_fuel __k th p = .ok __v := by
  rw [unsure_calls_dispatch] at __h
  cases __r : __kayo_fn_unsure_calls_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsure_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unsure_calls (ε := ε) th p) (runFuel kayo_unsure_calls_step __k) =
      match __kayo_fn_unsure_calls_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsure_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsure_calls_dispatch]
  cases __kayo_fn_unsure_calls_fuel __k th p <;> rfl

theorem unsure_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_unsure_calls (ε := Empty) th p) (runFuel kayo_unsure_calls_step __k) = __kayo_fn_unsure_calls_fuel __k th p := by
  unfold KayoProg.run
  rw [unsure_calls_request_eval]
  cases __kayo_fn_unsure_calls_fuel __k th p <;> rfl


theorem calls_function_m11conditional_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m11conditional_fuel 0 th p = .timeout := rfl

theorem calls_function_m11conditional_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m11conditional_step (__k + 1) (.call_calls_function_m11conditional th p) =
      tagOutcome kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional (KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional

theorem calls_function_m11conditional_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_function_m11conditional_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) := by
  unfold __kayo_fn_calls_function_m11conditional_fuel
  rw [calls_function_m11conditional_raw_succ]
  cases KayoProg.run (__kayo_body_calls_function_m11conditional th p) (runFuel kayo_calls_function_m11conditional_step __k) <;> rfl

theorem calls_function_m11conditional_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_function_m11conditional_step __k (.call_calls_function_m11conditional th p) = tagOutcome kayo_calls_function_m11conditionalOut.ret_calls_function_m11conditional (__kayo_fn_calls_function_m11conditional_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_function_m11conditional_raw_succ, calls_function_m11conditional_succ]

theorem calls_function_m11conditional_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calls_function_m11conditionalOut)
    (__h : runFuel kayo_calls_function_m11conditional_step __k (.call_calls_function_m11conditional th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_function_m11conditional __v ∧ __kayo_fn_calls_function_m11conditional_fuel __k th p = .ok __v := by
  rw [calls_function_m11conditional_dispatch] at __h
  cases __r : __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_function_m11conditional_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_function_m11conditional (ε := ε) th p) (runFuel kayo_calls_function_m11conditional_step __k) =
      match __kayo_fn_calls_function_m11conditional_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_function_m11conditional KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_function_m11conditional_dispatch]
  cases __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rfl

theorem calls_function_m11conditional_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_function_m11conditional (ε := Empty) th p) (runFuel kayo_calls_function_m11conditional_step __k) = __kayo_fn_calls_function_m11conditional_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_function_m11conditional_request_eval]
  cases __kayo_fn_calls_function_m11conditional_fuel __k th p <;> rfl


theorem cn_chain_zero (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_cn_chain_fuel 0 s xs = .timeout := rfl

theorem cn_chain_raw_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_cn_chain_step (__k + 1) (.call_cn_chain s xs) =
      tagOutcome kayo_cn_chainOut.ret_cn_chain (KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) kayo_cn_chainOut.ret_cn_chain

theorem cn_chain_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_cn_chain_fuel (__k + 1) s xs = KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) := by
  unfold __kayo_fn_cn_chain_fuel
  rw [cn_chain_raw_succ]
  cases KayoProg.run (__kayo_body_cn_chain s xs) (runFuel kayo_cn_chain_step __k) <;> rfl

theorem cn_chain_dispatch (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_cn_chain_step __k (.call_cn_chain s xs) = tagOutcome kayo_cn_chainOut.ret_cn_chain (__kayo_fn_cn_chain_fuel __k s xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_chain_raw_succ, cn_chain_succ]

theorem cn_chain_return_tag (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) (__out : kayo_cn_chainOut)
    (__h : runFuel kayo_cn_chain_step __k (.call_cn_chain s xs) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_cn_chain __v ∧ __kayo_fn_cn_chain_fuel __k s xs = .ok __v := by
  rw [cn_chain_dispatch] at __h
  cases __r : __kayo_fn_cn_chain_fuel __k s xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_chain_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_cn_chain (ε := ε) s xs) (runFuel kayo_cn_chain_step __k) =
      match __kayo_fn_cn_chain_fuel __k s xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_chain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_chain_dispatch]
  cases __kayo_fn_cn_chain_fuel __k s xs <;> rfl

theorem cn_chain_request_run (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_cn_chain (ε := Empty) s xs) (runFuel kayo_cn_chain_step __k) = __kayo_fn_cn_chain_fuel __k s xs := by
  unfold KayoProg.run
  rw [cn_chain_request_eval]
  cases __kayo_fn_cn_chain_fuel __k s xs <;> rfl


theorem bool_test_zero (th : Theory) (c : KorePattern) :
    __kayo_fn_bool_test_fuel 0 th c = .timeout := rfl

theorem bool_test_raw_succ (__k : Nat) (th : Theory) (c : KorePattern) :
    runFuel kayo_bool_test_step (__k + 1) (.call_bool_test th c) =
      tagOutcome kayo_bool_testOut.ret_bool_test (KayoProg.run (__kayo_body_bool_test th c) (runFuel kayo_bool_test_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bool_test th c) (runFuel kayo_bool_test_step __k) kayo_bool_testOut.ret_bool_test

theorem bool_test_succ (__k : Nat) (th : Theory) (c : KorePattern) :
    __kayo_fn_bool_test_fuel (__k + 1) th c = KayoProg.run (__kayo_body_bool_test th c) (runFuel kayo_bool_test_step __k) := by
  unfold __kayo_fn_bool_test_fuel
  rw [bool_test_raw_succ]
  cases KayoProg.run (__kayo_body_bool_test th c) (runFuel kayo_bool_test_step __k) <;> rfl

theorem bool_test_dispatch (__k : Nat) (th : Theory) (c : KorePattern) :
    runFuel kayo_bool_test_step __k (.call_bool_test th c) = tagOutcome kayo_bool_testOut.ret_bool_test (__kayo_fn_bool_test_fuel __k th c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bool_test_raw_succ, bool_test_succ]

theorem bool_test_return_tag (__k : Nat) (th : Theory) (c : KorePattern) (__out : kayo_bool_testOut)
    (__h : runFuel kayo_bool_test_step __k (.call_bool_test th c) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_bool_test __v ∧ __kayo_fn_bool_test_fuel __k th c = .ok __v := by
  rw [bool_test_dispatch] at __h
  cases __r : __kayo_fn_bool_test_fuel __k th c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bool_test_request_eval {ε : Type} (__k : Nat) (th : Theory) (c : KorePattern) :
    KayoProg.eval (__kayo_req_bool_test (ε := ε) th c) (runFuel kayo_bool_test_step __k) =
      match __kayo_fn_bool_test_fuel __k th c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bool_test KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bool_test_dispatch]
  cases __kayo_fn_bool_test_fuel __k th c <;> rfl

theorem bool_test_request_run (__k : Nat) (th : Theory) (c : KorePattern) :
    KayoProg.run (__kayo_req_bool_test (ε := Empty) th c) (runFuel kayo_bool_test_step __k) = __kayo_fn_bool_test_fuel __k th c := by
  unfold KayoProg.run
  rw [bool_test_request_eval]
  cases __kayo_fn_bool_test_fuel __k th c <;> rfl


theorem cn_all_vars_zero (p : KorePattern) :
    __kayo_fn_cn_all_vars_fuel 0 p = .timeout := rfl

theorem cn_all_vars_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_cn_all_vars_step (__k + 1) (.call_cn_all_vars p) =
      tagOutcome kayo_cn_all_varsOut.ret_cn_all_vars (KayoProg.run (__kayo_body_cn_all_vars p) (runFuel kayo_cn_all_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_all_vars p) (runFuel kayo_cn_all_vars_step __k) kayo_cn_all_varsOut.ret_cn_all_vars

theorem cn_all_vars_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_cn_all_vars_fuel (__k + 1) p = KayoProg.run (__kayo_body_cn_all_vars p) (runFuel kayo_cn_all_vars_step __k) := by
  unfold __kayo_fn_cn_all_vars_fuel
  rw [cn_all_vars_raw_succ]
  cases KayoProg.run (__kayo_body_cn_all_vars p) (runFuel kayo_cn_all_vars_step __k) <;> rfl

theorem cn_all_vars_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_cn_all_vars_step __k (.call_cn_all_vars p) = tagOutcome kayo_cn_all_varsOut.ret_cn_all_vars (__kayo_fn_cn_all_vars_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_all_vars_raw_succ, cn_all_vars_succ]

theorem cn_all_vars_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_cn_all_varsOut)
    (__h : runFuel kayo_cn_all_vars_step __k (.call_cn_all_vars p) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_cn_all_vars __v ∧ __kayo_fn_cn_all_vars_fuel __k p = .ok __v := by
  rw [cn_all_vars_dispatch] at __h
  cases __r : __kayo_fn_cn_all_vars_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_all_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_all_vars (ε := ε) p) (runFuel kayo_cn_all_vars_step __k) =
      match __kayo_fn_cn_all_vars_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_all_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_all_vars_dispatch]
  cases __kayo_fn_cn_all_vars_fuel __k p <;> rfl

theorem cn_all_vars_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_all_vars (ε := Empty) p) (runFuel kayo_cn_all_vars_step __k) = __kayo_fn_cn_all_vars_fuel __k p := by
  unfold KayoProg.run
  rw [cn_all_vars_request_eval]
  cases __kayo_fn_cn_all_vars_fuel __k p <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_tests_zero (tests : (List KTestDecl)) :
    __kayo_fn_try_ok_tests_fuel 0 tests = .timeout := rfl

theorem try_ok_tests_raw_succ (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_try_ok_tests_step (__k + 1) (.call_try_ok_tests tests) =
      tagOutcome kayo_try_ok_testsOut.ret_try_ok_tests (KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) kayo_try_ok_testsOut.ret_try_ok_tests

theorem try_ok_tests_succ (__k : Nat) (tests : (List KTestDecl)) :
    __kayo_fn_try_ok_tests_fuel (__k + 1) tests = KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) := by
  unfold __kayo_fn_try_ok_tests_fuel
  rw [try_ok_tests_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) <;> rfl

theorem try_ok_tests_dispatch (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_try_ok_tests_step __k (.call_try_ok_tests tests) = tagOutcome kayo_try_ok_testsOut.ret_try_ok_tests (__kayo_fn_try_ok_tests_fuel __k tests) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tests_raw_succ, try_ok_tests_succ]

theorem try_ok_tests_return_tag (__k : Nat) (tests : (List KTestDecl)) (__out : kayo_try_ok_testsOut)
    (__h : runFuel kayo_try_ok_tests_step __k (.call_try_ok_tests tests) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tests __v ∧ __kayo_fn_try_ok_tests_fuel __k tests = .ok __v := by
  rw [try_ok_tests_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tests_fuel __k tests <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tests_request_eval {ε : Type} (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.eval (__kayo_req_try_ok_tests (ε := ε) tests) (runFuel kayo_try_ok_tests_step __k) =
      match __kayo_fn_try_ok_tests_fuel __k tests with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tests_dispatch]
  cases __kayo_fn_try_ok_tests_fuel __k tests <;> rfl

theorem try_ok_tests_request_run (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.run (__kayo_req_try_ok_tests (ε := Empty) tests) (runFuel kayo_try_ok_tests_step __k) = __kayo_fn_try_ok_tests_fuel __k tests := by
  unfold KayoProg.run
  rw [try_ok_tests_request_eval]
  cases __kayo_fn_try_ok_tests_fuel __k tests <;> rfl


theorem v2_args_match_zero (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    __kayo_fn_v2_args_match_fuel 0 ps args consts = .timeout := rfl

theorem v2_args_match_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    runFuel kayo_v2_args_match_step (__k + 1) (.call_v2_args_match ps args consts) =
      tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) kayo_v2_args_matchOut.ret_v2_args_match

theorem v2_args_match_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    __kayo_fn_v2_args_match_fuel (__k + 1) ps args consts = KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) := by
  unfold __kayo_fn_v2_args_match_fuel
  rw [v2_args_match_raw_succ]
  cases KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) <;> rfl

theorem v2_args_match_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (__kayo_fn_v2_args_match_fuel __k ps args consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_args_match_raw_succ, v2_args_match_succ]

theorem v2_args_match_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) (__out : kayo_v2_args_matchOut)
    (__h : runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_args_match __v ∧ __kayo_fn_v2_args_match_fuel __k ps args consts = .ok __v := by
  rw [v2_args_match_dispatch] at __h
  cases __r : __kayo_fn_v2_args_match_fuel __k ps args consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_args_match_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_args_match (ε := ε) ps args consts) (runFuel kayo_v2_args_match_step __k) =
      match __kayo_fn_v2_args_match_fuel __k ps args consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_args_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_args_match_dispatch]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl

theorem v2_args_match_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_args_match (ε := Empty) ps args consts) (runFuel kayo_v2_args_match_step __k) = __kayo_fn_v2_args_match_fuel __k ps args consts := by
  unfold KayoProg.run
  rw [v2_args_match_request_eval]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl


end KayoSpec

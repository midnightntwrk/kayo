module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lower_tests_zero (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel 0 ts base = .timeout := rfl

theorem lower_tests_raw_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step (__k + 1) (.call_lower_tests ts base) =
      tagOutcome kayo_lower_testsOut.ret_lower_tests (KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) kayo_lower_testsOut.ret_lower_tests

theorem lower_tests_succ (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    __kayo_fn_lower_tests_fuel (__k + 1) ts base = KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) := by
  unfold __kayo_fn_lower_tests_fuel
  rw [lower_tests_raw_succ]
  cases KayoProg.run (__kayo_body_lower_tests ts base) (runFuel kayo_lower_tests_step __k) <;> rfl

theorem lower_tests_dispatch (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = tagOutcome kayo_lower_testsOut.ret_lower_tests (__kayo_fn_lower_tests_fuel __k ts base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_tests_raw_succ, lower_tests_succ]

theorem lower_tests_return_tag (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) (__out : kayo_lower_testsOut)
    (__h : runFuel kayo_lower_tests_step __k (.call_lower_tests ts base) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_lower_tests __v ∧ __kayo_fn_lower_tests_fuel __k ts base = .ok __v := by
  rw [lower_tests_dispatch] at __h
  cases __r : __kayo_fn_lower_tests_fuel __k ts base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_tests_request_eval {ε : Type} (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_tests (ε := ε) ts base) (runFuel kayo_lower_tests_step __k) =
      match __kayo_fn_lower_tests_fuel __k ts base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_tests_dispatch]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl

theorem lower_tests_request_run (__k : Nat) (ts : (List KTestDecl)) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_tests (ε := Empty) ts base) (runFuel kayo_lower_tests_step __k) = __kayo_fn_lower_tests_fuel __k ts base := by
  unfold KayoProg.run
  rw [lower_tests_request_eval]
  cases __kayo_fn_lower_tests_fuel __k ts base <;> rfl


end KayoSpec

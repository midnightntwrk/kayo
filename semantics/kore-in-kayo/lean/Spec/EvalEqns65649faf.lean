module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem stray_zero (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel 0 env keys p = .timeout := rfl

theorem stray_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step (__k + 1) (.call_stray env keys p) =
      tagOutcome kayo_strayOut.ret_stray (KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) kayo_strayOut.ret_stray

theorem stray_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel (__k + 1) env keys p = KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) := by
  unfold __kayo_fn_stray_fuel
  rw [stray_raw_succ]
  cases KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) <;> rfl

theorem stray_dispatch (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step __k (.call_stray env keys p) = tagOutcome kayo_strayOut.ret_stray (__kayo_fn_stray_fuel __k env keys p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stray_raw_succ, stray_succ]

theorem stray_return_tag (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) (__out : kayo_strayOut)
    (__h : runFuel kayo_stray_step __k (.call_stray env keys p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stray __v ∧ __kayo_fn_stray_fuel __k env keys p = .ok __v := by
  rw [stray_dispatch] at __h
  cases __r : __kayo_fn_stray_fuel __k env keys p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stray_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stray (ε := ε) env keys p) (runFuel kayo_stray_step __k) =
      match __kayo_fn_stray_fuel __k env keys p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stray KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stray_dispatch]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl

theorem stray_request_run (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_stray (ε := Empty) env keys p) (runFuel kayo_stray_step __k) = __kayo_fn_stray_fuel __k env keys p := by
  unfold KayoProg.run
  rw [stray_request_eval]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl


end KayoSpec

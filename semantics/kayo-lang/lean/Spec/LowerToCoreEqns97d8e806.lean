module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem defaulted_zero (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_defaulted_fuel 0 ps args env = .timeout := rfl

theorem defaulted_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_defaulted_step (__k + 1) (.call_defaulted ps args env) =
      tagOutcome kayo_defaultedOut.ret_defaulted (KayoProg.run (__kayo_body_defaulted ps args env) (runFuel kayo_defaulted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_defaulted ps args env) (runFuel kayo_defaulted_step __k) kayo_defaultedOut.ret_defaulted

theorem defaulted_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_defaulted_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_defaulted ps args env) (runFuel kayo_defaulted_step __k) := by
  unfold __kayo_fn_defaulted_fuel
  rw [defaulted_raw_succ]
  cases KayoProg.run (__kayo_body_defaulted ps args env) (runFuel kayo_defaulted_step __k) <;> rfl

theorem defaulted_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_defaulted_step __k (.call_defaulted ps args env) = tagOutcome kayo_defaultedOut.ret_defaulted (__kayo_fn_defaulted_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [defaulted_raw_succ, defaulted_succ]

theorem defaulted_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) (__out : kayo_defaultedOut)
    (__h : runFuel kayo_defaulted_step __k (.call_defaulted ps args env) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_defaulted __v ∧ __kayo_fn_defaulted_fuel __k ps args env = .ok __v := by
  rw [defaulted_dispatch] at __h
  cases __r : __kayo_fn_defaulted_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem defaulted_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_defaulted (ε := ε) ps args env) (runFuel kayo_defaulted_step __k) =
      match __kayo_fn_defaulted_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_defaulted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, defaulted_dispatch]
  cases __kayo_fn_defaulted_fuel __k ps args env <;> rfl

theorem defaulted_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_defaulted (ε := Empty) ps args env) (runFuel kayo_defaulted_step __k) = __kayo_fn_defaulted_fuel __k ps args env := by
  unfold KayoProg.run
  rw [defaulted_request_eval]
  cases __kayo_fn_defaulted_fuel __k ps args env <;> rfl


end KayoSpec

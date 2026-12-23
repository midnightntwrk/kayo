module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem params_zero (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel 0 ps args env = .timeout := rfl

theorem params_raw_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step (__k + 1) (.call_params ps args env) =
      tagOutcome kayo_paramsOut.ret_params (KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_params ps args env) (runFuel kayo_params_step __k) kayo_paramsOut.ret_params

theorem params_succ (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    __kayo_fn_params_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) := by
  unfold __kayo_fn_params_fuel
  rw [params_raw_succ]
  cases KayoProg.run (__kayo_body_params ps args env) (runFuel kayo_params_step __k) <;> rfl

theorem params_dispatch (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    runFuel kayo_params_step __k (.call_params ps args env) = tagOutcome kayo_paramsOut.ret_params (__kayo_fn_params_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [params_raw_succ, params_succ]

theorem params_return_tag (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) (__out : kayo_paramsOut)
    (__h : runFuel kayo_params_step __k (.call_params ps args env) = .ok __out) :
    ∃ __v : (Except Exit Env), __out = .ret_params __v ∧ __kayo_fn_params_fuel __k ps args env = .ok __v := by
  rw [params_dispatch] at __h
  cases __r : __kayo_fn_params_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem params_request_eval {ε : Type} (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.eval (__kayo_req_params (ε := ε) ps args env) (runFuel kayo_params_step __k) =
      match __kayo_fn_params_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, params_dispatch]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl

theorem params_request_run (__k : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) :
    KayoProg.run (__kayo_req_params (ε := Empty) ps args env) (runFuel kayo_params_step __k) = __kayo_fn_params_fuel __k ps args env := by
  unfold KayoProg.run
  rw [params_request_eval]
  cases __kayo_fn_params_fuel __k ps args env <;> rfl


end KayoSpec.IrSpec

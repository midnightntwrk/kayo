module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_closure_params_zero (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_bind_closure_params_fuel 0 ps args env = .timeout := rfl

theorem bind_closure_params_raw_succ (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_bind_closure_params_step (__k + 1) (.call_bind_closure_params ps args env) =
      tagOutcome kayo_bind_closure_paramsOut.ret_bind_closure_params (KayoProg.run (__kayo_body_bind_closure_params ps args env) (runFuel kayo_bind_closure_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_closure_params ps args env) (runFuel kayo_bind_closure_params_step __k) kayo_bind_closure_paramsOut.ret_bind_closure_params

theorem bind_closure_params_succ (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_bind_closure_params_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_bind_closure_params ps args env) (runFuel kayo_bind_closure_params_step __k) := by
  unfold __kayo_fn_bind_closure_params_fuel
  rw [bind_closure_params_raw_succ]
  cases KayoProg.run (__kayo_body_bind_closure_params ps args env) (runFuel kayo_bind_closure_params_step __k) <;> rfl

theorem bind_closure_params_dispatch (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_bind_closure_params_step __k (.call_bind_closure_params ps args env) = tagOutcome kayo_bind_closure_paramsOut.ret_bind_closure_params (__kayo_fn_bind_closure_params_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_closure_params_raw_succ, bind_closure_params_succ]

theorem bind_closure_params_return_tag (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) (__out : kayo_bind_closure_paramsOut)
    (__h : runFuel kayo_bind_closure_params_step __k (.call_bind_closure_params ps args env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_bind_closure_params __v ∧ __kayo_fn_bind_closure_params_fuel __k ps args env = .ok __v := by
  rw [bind_closure_params_dispatch] at __h
  cases __r : __kayo_fn_bind_closure_params_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_closure_params_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_bind_closure_params (ε := ε) ps args env) (runFuel kayo_bind_closure_params_step __k) =
      match __kayo_fn_bind_closure_params_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_closure_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_closure_params_dispatch]
  cases __kayo_fn_bind_closure_params_fuel __k ps args env <;> rfl

theorem bind_closure_params_request_run (__k : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_bind_closure_params (ε := Empty) ps args env) (runFuel kayo_bind_closure_params_step __k) = __kayo_fn_bind_closure_params_fuel __k ps args env := by
  unfold KayoProg.run
  rw [bind_closure_params_request_eval]
  cases __kayo_fn_bind_closure_params_fuel __k ps args env <;> rfl


end KayoSpec

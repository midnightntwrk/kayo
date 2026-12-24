module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem nat_equations_zero (formals : (List KType)) (actuals : (List KType)) :
    __kayo_fn_nat_equations_fuel 0 formals actuals = .timeout := rfl

theorem nat_equations_raw_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    runFuel kayo_nat_equations_step (__k + 1) (.call_nat_equations formals actuals) =
      tagOutcome kayo_nat_equationsOut.ret_nat_equations (KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) kayo_nat_equationsOut.ret_nat_equations

theorem nat_equations_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    __kayo_fn_nat_equations_fuel (__k + 1) formals actuals = KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) := by
  unfold __kayo_fn_nat_equations_fuel
  rw [nat_equations_raw_succ]
  cases KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) <;> rfl

theorem nat_equations_dispatch (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    runFuel kayo_nat_equations_step __k (.call_nat_equations formals actuals) = tagOutcome kayo_nat_equationsOut.ret_nat_equations (__kayo_fn_nat_equations_fuel __k formals actuals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [nat_equations_raw_succ, nat_equations_succ]

theorem nat_equations_return_tag (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (__out : kayo_nat_equationsOut)
    (__h : runFuel kayo_nat_equations_step __k (.call_nat_equations formals actuals) = .ok __out) :
    ∃ __v : (List (KType × KType)), __out = .ret_nat_equations __v ∧ __kayo_fn_nat_equations_fuel __k formals actuals = .ok __v := by
  rw [nat_equations_dispatch] at __h
  cases __r : __kayo_fn_nat_equations_fuel __k formals actuals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem nat_equations_request_eval {ε : Type} (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    KayoProg.eval (__kayo_req_nat_equations (ε := ε) formals actuals) (runFuel kayo_nat_equations_step __k) =
      match __kayo_fn_nat_equations_fuel __k formals actuals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_nat_equations KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, nat_equations_dispatch]
  cases __kayo_fn_nat_equations_fuel __k formals actuals <;> rfl

theorem nat_equations_request_run (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    KayoProg.run (__kayo_req_nat_equations (ε := Empty) formals actuals) (runFuel kayo_nat_equations_step __k) = __kayo_fn_nat_equations_fuel __k formals actuals := by
  unfold KayoProg.run
  rw [nat_equations_request_eval]
  cases __kayo_fn_nat_equations_fuel __k formals actuals <;> rfl


theorem desugar_hook_binds_pipes_zero (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel 0 hbs = .timeout := rfl

theorem desugar_hook_binds_pipes_raw_succ (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step (__k + 1) (.call_desugar_hook_binds_pipes hbs) =
      tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes

theorem desugar_hook_binds_pipes_succ (__k : Nat) (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel (__k + 1) hbs = KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_binds_pipes_fuel
  rw [desugar_hook_binds_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) <;> rfl

theorem desugar_hook_binds_pipes_dispatch (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (__kayo_fn_desugar_hook_binds_pipes_fuel __k hbs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_binds_pipes_raw_succ, desugar_hook_binds_pipes_succ]

theorem desugar_hook_binds_pipes_return_tag (__k : Nat) (hbs : (List KHookBind)) (__out : kayo_desugar_hook_binds_pipesOut)
    (__h : runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = .ok __out) :
    ∃ __v : (Except String (List KHookBind)), __out = .ret_desugar_hook_binds_pipes __v ∧ __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs = .ok __v := by
  rw [desugar_hook_binds_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_binds_pipes_request_eval {ε : Type} (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.eval (__kayo_req_desugar_hook_binds_pipes (ε := ε) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) =
      match __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_binds_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_binds_pipes_dispatch]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl

theorem desugar_hook_binds_pipes_request_run (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.run (__kayo_req_desugar_hook_binds_pipes (ε := Empty) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) = __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs := by
  unfold KayoProg.run
  rw [desugar_hook_binds_pipes_request_eval]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl


theorem resolve_state_typed_zero (s : KStateExpr) (env : CheckEnv) :
    __kayo_fn_resolve_state_typed_fuel 0 s env = .timeout := rfl

theorem resolve_state_typed_raw_succ (__k : Nat) (s : KStateExpr) (env : CheckEnv) :
    runFuel kayo_resolve_state_typed_step (__k + 1) (.call_resolve_state_typed s env) =
      tagOutcome kayo_resolve_state_typedOut.ret_resolve_state_typed (KayoProg.run (__kayo_body_resolve_state_typed s env) (runFuel kayo_resolve_state_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_state_typed s env) (runFuel kayo_resolve_state_typed_step __k) kayo_resolve_state_typedOut.ret_resolve_state_typed

theorem resolve_state_typed_succ (__k : Nat) (s : KStateExpr) (env : CheckEnv) :
    __kayo_fn_resolve_state_typed_fuel (__k + 1) s env = KayoProg.run (__kayo_body_resolve_state_typed s env) (runFuel kayo_resolve_state_typed_step __k) := by
  unfold __kayo_fn_resolve_state_typed_fuel
  rw [resolve_state_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_state_typed s env) (runFuel kayo_resolve_state_typed_step __k) <;> rfl

theorem resolve_state_typed_dispatch (__k : Nat) (s : KStateExpr) (env : CheckEnv) :
    runFuel kayo_resolve_state_typed_step __k (.call_resolve_state_typed s env) = tagOutcome kayo_resolve_state_typedOut.ret_resolve_state_typed (__kayo_fn_resolve_state_typed_fuel __k s env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_state_typed_raw_succ, resolve_state_typed_succ]

theorem resolve_state_typed_return_tag (__k : Nat) (s : KStateExpr) (env : CheckEnv) (__out : kayo_resolve_state_typedOut)
    (__h : runFuel kayo_resolve_state_typed_step __k (.call_resolve_state_typed s env) = .ok __out) :
    ∃ __v : KStateExpr, __out = .ret_resolve_state_typed __v ∧ __kayo_fn_resolve_state_typed_fuel __k s env = .ok __v := by
  rw [resolve_state_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_state_typed_fuel __k s env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_state_typed_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_state_typed (ε := ε) s env) (runFuel kayo_resolve_state_typed_step __k) =
      match __kayo_fn_resolve_state_typed_fuel __k s env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_state_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_state_typed_dispatch]
  cases __kayo_fn_resolve_state_typed_fuel __k s env <;> rfl

theorem resolve_state_typed_request_run (__k : Nat) (s : KStateExpr) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_state_typed (ε := Empty) s env) (runFuel kayo_resolve_state_typed_step __k) = __kayo_fn_resolve_state_typed_fuel __k s env := by
  unfold KayoProg.run
  rw [resolve_state_typed_request_eval]
  cases __kayo_fn_resolve_state_typed_fuel __k s env <;> rfl


end KayoSpec

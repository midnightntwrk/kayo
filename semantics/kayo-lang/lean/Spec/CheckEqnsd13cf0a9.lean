module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_arguments_elems_zero (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_arguments_elems_fuel 0 args types env = .timeout := rfl

theorem check_arguments_elems_raw_succ (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_arguments_elems_step (__k + 1) (.call_check_arguments_elems args types env) =
      tagOutcome kayo_check_arguments_elemsOut.ret_check_arguments_elems (KayoProg.run (__kayo_body_check_arguments_elems args types env) (runFuel kayo_check_arguments_elems_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_arguments_elems args types env) (runFuel kayo_check_arguments_elems_step __k) kayo_check_arguments_elemsOut.ret_check_arguments_elems

theorem check_arguments_elems_succ (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_arguments_elems_fuel (__k + 1) args types env = KayoProg.run (__kayo_body_check_arguments_elems args types env) (runFuel kayo_check_arguments_elems_step __k) := by
  unfold __kayo_fn_check_arguments_elems_fuel
  rw [check_arguments_elems_raw_succ]
  cases KayoProg.run (__kayo_body_check_arguments_elems args types env) (runFuel kayo_check_arguments_elems_step __k) <;> rfl

theorem check_arguments_elems_dispatch (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_arguments_elems_step __k (.call_check_arguments_elems args types env) = tagOutcome kayo_check_arguments_elemsOut.ret_check_arguments_elems (__kayo_fn_check_arguments_elems_fuel __k args types env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_arguments_elems_raw_succ, check_arguments_elems_succ]

theorem check_arguments_elems_return_tag (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) (__out : kayo_check_arguments_elemsOut)
    (__h : runFuel kayo_check_arguments_elems_step __k (.call_check_arguments_elems args types env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_arguments_elems __v ∧ __kayo_fn_check_arguments_elems_fuel __k args types env = .ok __v := by
  rw [check_arguments_elems_dispatch] at __h
  cases __r : __kayo_fn_check_arguments_elems_fuel __k args types env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_arguments_elems_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_arguments_elems (ε := ε) args types env) (runFuel kayo_check_arguments_elems_step __k) =
      match __kayo_fn_check_arguments_elems_fuel __k args types env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_arguments_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_arguments_elems_dispatch]
  cases __kayo_fn_check_arguments_elems_fuel __k args types env <;> rfl

theorem check_arguments_elems_request_run (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_arguments_elems (ε := Empty) args types env) (runFuel kayo_check_arguments_elems_step __k) = __kayo_fn_check_arguments_elems_fuel __k args types env := by
  unfold KayoProg.run
  rw [check_arguments_elems_request_eval]
  cases __kayo_fn_check_arguments_elems_fuel __k args types env <;> rfl


theorem solve_types_zero (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_solve_types_fuel 0 formals actuals inferred = .timeout := rfl

theorem solve_types_raw_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_solve_types_step (__k + 1) (.call_solve_types formals actuals inferred) =
      tagOutcome kayo_solve_typesOut.ret_solve_types (KayoProg.run (__kayo_body_solve_types formals actuals inferred) (runFuel kayo_solve_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve_types formals actuals inferred) (runFuel kayo_solve_types_step __k) kayo_solve_typesOut.ret_solve_types

theorem solve_types_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_solve_types_fuel (__k + 1) formals actuals inferred = KayoProg.run (__kayo_body_solve_types formals actuals inferred) (runFuel kayo_solve_types_step __k) := by
  unfold __kayo_fn_solve_types_fuel
  rw [solve_types_raw_succ]
  cases KayoProg.run (__kayo_body_solve_types formals actuals inferred) (runFuel kayo_solve_types_step __k) <;> rfl

theorem solve_types_dispatch (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_solve_types_step __k (.call_solve_types formals actuals inferred) = tagOutcome kayo_solve_typesOut.ret_solve_types (__kayo_fn_solve_types_fuel __k formals actuals inferred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_types_raw_succ, solve_types_succ]

theorem solve_types_return_tag (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (__out : kayo_solve_typesOut)
    (__h : runFuel kayo_solve_types_step __k (.call_solve_types formals actuals inferred) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_solve_types __v ∧ __kayo_fn_solve_types_fuel __k formals actuals inferred = .ok __v := by
  rw [solve_types_dispatch] at __h
  cases __r : __kayo_fn_solve_types_fuel __k formals actuals inferred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_types_request_eval {ε : Type} (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_solve_types (ε := ε) formals actuals inferred) (runFuel kayo_solve_types_step __k) =
      match __kayo_fn_solve_types_fuel __k formals actuals inferred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_types_dispatch]
  cases __kayo_fn_solve_types_fuel __k formals actuals inferred <;> rfl

theorem solve_types_request_run (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_solve_types (ε := Empty) formals actuals inferred) (runFuel kayo_solve_types_step __k) = __kayo_fn_solve_types_fuel __k formals actuals inferred := by
  unfold KayoProg.run
  rw [solve_types_request_eval]
  cases __kayo_fn_solve_types_fuel __k formals actuals inferred <;> rfl


end KayoSpec

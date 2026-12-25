module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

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


theorem visible_args_zero (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel 0 ps args env = .timeout := rfl

theorem visible_args_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_args ps args env) =
      tagOutcome kayo_visible_argsOut.ret_visible_args (KayoProg.run (__kayo_body_visible_args ps args env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_args ps args env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_args

theorem visible_args_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_visible_args ps args env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_args_fuel
  rw [visible_args_raw_succ]
  cases KayoProg.run (__kayo_body_visible_args ps args env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_args_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_args ps args env) = tagOutcome kayo_visible_argsOut.ret_visible_args (__kayo_fn_visible_args_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_args_raw_succ, visible_args_succ]

theorem visible_args_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_args ps args env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_args __v ∧ __kayo_fn_visible_args_fuel __k ps args env = .ok __v := by
  rw [visible_args_dispatch] at __h
  cases __r : __kayo_fn_visible_args_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_args_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_args (ε := ε) ps args env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_args_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_args_dispatch]
  cases __kayo_fn_visible_args_fuel __k ps args env <;> rfl

theorem visible_args_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_args (ε := Empty) ps args env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_args_fuel __k ps args env := by
  unfold KayoProg.run
  rw [visible_args_request_eval]
  cases __kayo_fn_visible_args_fuel __k ps args env <;> rfl


theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_argsOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_argsOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


end KayoSpec

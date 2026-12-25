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

theorem check_params_least_zero (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_params_least_fuel 0 ps args env = .timeout := rfl

theorem check_params_least_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_params_least_step (__k + 1) (.call_check_params_least ps args env) =
      tagOutcome kayo_check_params_leastOut.ret_check_params_least (KayoProg.run (__kayo_body_check_params_least ps args env) (runFuel kayo_check_params_least_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_params_least ps args env) (runFuel kayo_check_params_least_step __k) kayo_check_params_leastOut.ret_check_params_least

theorem check_params_least_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_params_least_fuel (__k + 1) ps args env = KayoProg.run (__kayo_body_check_params_least ps args env) (runFuel kayo_check_params_least_step __k) := by
  unfold __kayo_fn_check_params_least_fuel
  rw [check_params_least_raw_succ]
  cases KayoProg.run (__kayo_body_check_params_least ps args env) (runFuel kayo_check_params_least_step __k) <;> rfl

theorem check_params_least_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_params_least_step __k (.call_check_params_least ps args env) = tagOutcome kayo_check_params_leastOut.ret_check_params_least (__kayo_fn_check_params_least_fuel __k ps args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_params_least_raw_succ, check_params_least_succ]

theorem check_params_least_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) (__out : kayo_check_params_leastOut)
    (__h : runFuel kayo_check_params_least_step __k (.call_check_params_least ps args env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_params_least __v ∧ __kayo_fn_check_params_least_fuel __k ps args env = .ok __v := by
  rw [check_params_least_dispatch] at __h
  cases __r : __kayo_fn_check_params_least_fuel __k ps args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_params_least_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_params_least (ε := ε) ps args env) (runFuel kayo_check_params_least_step __k) =
      match __kayo_fn_check_params_least_fuel __k ps args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_params_least KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_params_least_dispatch]
  cases __kayo_fn_check_params_least_fuel __k ps args env <;> rfl

theorem check_params_least_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_params_least (ε := Empty) ps args env) (runFuel kayo_check_params_least_step __k) = __kayo_fn_check_params_least_fuel __k ps args env := by
  unfold KayoProg.run
  rw [check_params_least_request_eval]
  cases __kayo_fn_check_params_least_fuel __k ps args env <;> rfl


theorem check_types_least_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_types_least_fuel 0 ts env = .timeout := rfl

theorem check_types_least_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_params_least_step (__k + 1) (.call_check_types_least ts env) =
      tagOutcome kayo_check_params_leastOut.ret_check_types_least (KayoProg.run (__kayo_body_check_types_least ts env) (runFuel kayo_check_params_least_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_types_least ts env) (runFuel kayo_check_params_least_step __k) kayo_check_params_leastOut.ret_check_types_least

theorem check_types_least_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_types_least_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_check_types_least ts env) (runFuel kayo_check_params_least_step __k) := by
  unfold __kayo_fn_check_types_least_fuel
  rw [check_types_least_raw_succ]
  cases KayoProg.run (__kayo_body_check_types_least ts env) (runFuel kayo_check_params_least_step __k) <;> rfl

theorem check_types_least_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_params_least_step __k (.call_check_types_least ts env) = tagOutcome kayo_check_params_leastOut.ret_check_types_least (__kayo_fn_check_types_least_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_types_least_raw_succ, check_types_least_succ]

theorem check_types_least_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_check_params_leastOut)
    (__h : runFuel kayo_check_params_least_step __k (.call_check_types_least ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_types_least __v ∧ __kayo_fn_check_types_least_fuel __k ts env = .ok __v := by
  rw [check_types_least_dispatch] at __h
  cases __r : __kayo_fn_check_types_least_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_types_least_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_types_least (ε := ε) ts env) (runFuel kayo_check_params_least_step __k) =
      match __kayo_fn_check_types_least_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_types_least KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_types_least_dispatch]
  cases __kayo_fn_check_types_least_fuel __k ts env <;> rfl

theorem check_types_least_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_types_least (ε := Empty) ts env) (runFuel kayo_check_params_least_step __k) = __kayo_fn_check_types_least_fuel __k ts env := by
  unfold KayoProg.run
  rw [check_types_least_request_eval]
  cases __kayo_fn_check_types_least_fuel __k ts env <;> rfl


theorem tape_sub_shape_zero (ty : KType) (env : CheckEnv) :
    __kayo_fn_tape_sub_shape_fuel 0 ty env = .timeout := rfl

theorem tape_sub_shape_raw_succ (__k : Nat) (ty : KType) (env : CheckEnv) :
    runFuel kayo_tape_sub_shape_step (__k + 1) (.call_tape_sub_shape ty env) =
      tagOutcome kayo_tape_sub_shapeOut.ret_tape_sub_shape (KayoProg.run (__kayo_body_tape_sub_shape ty env) (runFuel kayo_tape_sub_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tape_sub_shape ty env) (runFuel kayo_tape_sub_shape_step __k) kayo_tape_sub_shapeOut.ret_tape_sub_shape

theorem tape_sub_shape_succ (__k : Nat) (ty : KType) (env : CheckEnv) :
    __kayo_fn_tape_sub_shape_fuel (__k + 1) ty env = KayoProg.run (__kayo_body_tape_sub_shape ty env) (runFuel kayo_tape_sub_shape_step __k) := by
  unfold __kayo_fn_tape_sub_shape_fuel
  rw [tape_sub_shape_raw_succ]
  cases KayoProg.run (__kayo_body_tape_sub_shape ty env) (runFuel kayo_tape_sub_shape_step __k) <;> rfl

theorem tape_sub_shape_dispatch (__k : Nat) (ty : KType) (env : CheckEnv) :
    runFuel kayo_tape_sub_shape_step __k (.call_tape_sub_shape ty env) = tagOutcome kayo_tape_sub_shapeOut.ret_tape_sub_shape (__kayo_fn_tape_sub_shape_fuel __k ty env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tape_sub_shape_raw_succ, tape_sub_shape_succ]

theorem tape_sub_shape_return_tag (__k : Nat) (ty : KType) (env : CheckEnv) (__out : kayo_tape_sub_shapeOut)
    (__h : runFuel kayo_tape_sub_shape_step __k (.call_tape_sub_shape ty env) = .ok __out) :
    ∃ __v : SubValShape, __out = .ret_tape_sub_shape __v ∧ __kayo_fn_tape_sub_shape_fuel __k ty env = .ok __v := by
  rw [tape_sub_shape_dispatch] at __h
  cases __r : __kayo_fn_tape_sub_shape_fuel __k ty env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tape_sub_shape_request_eval {ε : Type} (__k : Nat) (ty : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_tape_sub_shape (ε := ε) ty env) (runFuel kayo_tape_sub_shape_step __k) =
      match __kayo_fn_tape_sub_shape_fuel __k ty env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tape_sub_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tape_sub_shape_dispatch]
  cases __kayo_fn_tape_sub_shape_fuel __k ty env <;> rfl

theorem tape_sub_shape_request_run (__k : Nat) (ty : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_tape_sub_shape (ε := Empty) ty env) (runFuel kayo_tape_sub_shape_step __k) = __kayo_fn_tape_sub_shape_fuel __k ty env := by
  unfold KayoProg.run
  rw [tape_sub_shape_request_eval]
  cases __kayo_fn_tape_sub_shape_fuel __k ty env <;> rfl


end KayoSpec

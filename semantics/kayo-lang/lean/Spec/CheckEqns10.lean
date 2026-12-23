module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem type_lists_compatible_zero (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel 0 xs ys env = .timeout := rfl

theorem type_lists_compatible_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_type_lists_compatible xs ys env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_type_lists_compatible

theorem type_lists_compatible_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel (__k + 1) xs ys env = KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_type_lists_compatible_fuel
  rw [type_lists_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem type_lists_compatible_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (__kayo_fn_type_lists_compatible_fuel __k xs ys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_lists_compatible_raw_succ, type_lists_compatible_succ]

theorem type_lists_compatible_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_type_lists_compatible __v ∧ __kayo_fn_type_lists_compatible_fuel __k xs ys env = .ok __v := by
  rw [type_lists_compatible_dispatch] at __h
  cases __r : __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_lists_compatible_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_type_lists_compatible (ε := ε) xs ys env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_type_lists_compatible_fuel __k xs ys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_lists_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_lists_compatible_dispatch]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl

theorem type_lists_compatible_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_type_lists_compatible (ε := Empty) xs ys env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_type_lists_compatible_fuel __k xs ys env := by
  unfold KayoProg.run
  rw [type_lists_compatible_request_eval]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl


theorem types_compatible_zero (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel 0 expected actual env = .timeout := rfl

theorem types_compatible_raw_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_types_compatible expected actual env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_types_compatible

theorem types_compatible_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel (__k + 1) expected actual env = KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_types_compatible_fuel
  rw [types_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem types_compatible_dispatch (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (__kayo_fn_types_compatible_fuel __k expected actual env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_compatible_raw_succ, types_compatible_succ]

theorem types_compatible_return_tag (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_types_compatible __v ∧ __kayo_fn_types_compatible_fuel __k expected actual env = .ok __v := by
  rw [types_compatible_dispatch] at __h
  cases __r : __kayo_fn_types_compatible_fuel __k expected actual env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_compatible_request_eval {ε : Type} (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_types_compatible (ε := ε) expected actual env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_types_compatible_fuel __k expected actual env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_compatible_dispatch]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl

theorem types_compatible_request_run (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_types_compatible (ε := Empty) expected actual env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_types_compatible_fuel __k expected actual env := by
  unfold KayoProg.run
  rw [types_compatible_request_eval]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl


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


theorem check_builtin_type_arities_zero (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel 0 ts = .timeout := rfl

theorem check_builtin_type_arities_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step (__k + 1) (.call_check_builtin_type_arities ts) =
      tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities

theorem check_builtin_type_arities_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel (__k + 1) ts = KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) := by
  unfold __kayo_fn_check_builtin_type_arities_fuel
  rw [check_builtin_type_arities_raw_succ]
  cases KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) <;> rfl

theorem check_builtin_type_arities_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (__kayo_fn_check_builtin_type_arities_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_builtin_type_arities_raw_succ, check_builtin_type_arities_succ]

theorem check_builtin_type_arities_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_check_builtin_type_aritiesOut)
    (__h : runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_builtin_type_arities __v ∧ __kayo_fn_check_builtin_type_arities_fuel __k ts = .ok __v := by
  rw [check_builtin_type_arities_dispatch] at __h
  cases __r : __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_builtin_type_arities_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_check_builtin_type_arities (ε := ε) ts) (runFuel kayo_check_builtin_type_arities_step __k) =
      match __kayo_fn_check_builtin_type_arities_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_builtin_type_arities KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_builtin_type_arities_dispatch]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl

theorem check_builtin_type_arities_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_check_builtin_type_arities (ε := Empty) ts) (runFuel kayo_check_builtin_type_arities_step __k) = __kayo_fn_check_builtin_type_arities_fuel __k ts := by
  unfold KayoProg.run
  rw [check_builtin_type_arities_request_eval]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl


end KayoSpec

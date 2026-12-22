module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem refinement_incompatible_zero (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel 0 m base env = .timeout := rfl

theorem refinement_incompatible_raw_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step (__k + 1) (.call_refinement_incompatible m base env) =
      tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) kayo_refinement_incompatibleOut.ret_refinement_incompatible

theorem refinement_incompatible_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel (__k + 1) m base env = KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) := by
  unfold __kayo_fn_refinement_incompatible_fuel
  rw [refinement_incompatible_raw_succ]
  cases KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) <;> rfl

theorem refinement_incompatible_dispatch (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (__kayo_fn_refinement_incompatible_fuel __k m base env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refinement_incompatible_raw_succ, refinement_incompatible_succ]

theorem refinement_incompatible_return_tag (__k : Nat) (m : String) (base : String) (env : CheckEnv) (__out : kayo_refinement_incompatibleOut)
    (__h : runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_refinement_incompatible __v ∧ __kayo_fn_refinement_incompatible_fuel __k m base env = .ok __v := by
  rw [refinement_incompatible_dispatch] at __h
  cases __r : __kayo_fn_refinement_incompatible_fuel __k m base env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refinement_incompatible_request_eval {ε : Type} (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_refinement_incompatible (ε := ε) m base env) (runFuel kayo_refinement_incompatible_step __k) =
      match __kayo_fn_refinement_incompatible_fuel __k m base env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refinement_incompatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refinement_incompatible_dispatch]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl

theorem refinement_incompatible_request_run (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.run (__kayo_req_refinement_incompatible (ε := Empty) m base env) (runFuel kayo_refinement_incompatible_step __k) = __kayo_fn_refinement_incompatible_fuel __k m base env := by
  unfold KayoProg.run
  rw [refinement_incompatible_request_eval]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl


theorem machine_subsumes_loop_zero (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel 0 cur sup env fuel = .timeout := rfl

theorem machine_subsumes_loop_raw_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step (__k + 1) (.call_machine_subsumes_loop cur sup env fuel) =
      tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop

theorem machine_subsumes_loop_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel (__k + 1) cur sup env fuel = KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) := by
  unfold __kayo_fn_machine_subsumes_loop_fuel
  rw [machine_subsumes_loop_raw_succ]
  cases KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) <;> rfl

theorem machine_subsumes_loop_dispatch (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (__kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [machine_subsumes_loop_raw_succ, machine_subsumes_loop_succ]

theorem machine_subsumes_loop_return_tag (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_machine_subsumes_loopOut)
    (__h : runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = .ok __out) :
    ∃ __v : Bool, __out = .ret_machine_subsumes_loop __v ∧ __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel = .ok __v := by
  rw [machine_subsumes_loop_dispatch] at __h
  cases __r : __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem machine_subsumes_loop_request_eval {ε : Type} (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_machine_subsumes_loop (ε := ε) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) =
      match __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_machine_subsumes_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, machine_subsumes_loop_dispatch]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl

theorem machine_subsumes_loop_request_run (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_machine_subsumes_loop (ε := Empty) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) = __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel := by
  unfold KayoProg.run
  rw [machine_subsumes_loop_request_eval]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl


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


end KayoSpec

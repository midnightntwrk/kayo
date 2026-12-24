module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_submachine_zero (t : KType) (env : CheckEnv) :
    __kayo_fn_holds_submachine_fuel 0 t env = .timeout := rfl

theorem holds_submachine_raw_succ (__k : Nat) (t : KType) (env : CheckEnv) :
    runFuel kayo_holds_submachine_step (__k + 1) (.call_holds_submachine t env) =
      tagOutcome kayo_holds_submachineOut.ret_holds_submachine (KayoProg.run (__kayo_body_holds_submachine t env) (runFuel kayo_holds_submachine_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_submachine t env) (runFuel kayo_holds_submachine_step __k) kayo_holds_submachineOut.ret_holds_submachine

theorem holds_submachine_succ (__k : Nat) (t : KType) (env : CheckEnv) :
    __kayo_fn_holds_submachine_fuel (__k + 1) t env = KayoProg.run (__kayo_body_holds_submachine t env) (runFuel kayo_holds_submachine_step __k) := by
  unfold __kayo_fn_holds_submachine_fuel
  rw [holds_submachine_raw_succ]
  cases KayoProg.run (__kayo_body_holds_submachine t env) (runFuel kayo_holds_submachine_step __k) <;> rfl

theorem holds_submachine_dispatch (__k : Nat) (t : KType) (env : CheckEnv) :
    runFuel kayo_holds_submachine_step __k (.call_holds_submachine t env) = tagOutcome kayo_holds_submachineOut.ret_holds_submachine (__kayo_fn_holds_submachine_fuel __k t env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_submachine_raw_succ, holds_submachine_succ]

theorem holds_submachine_return_tag (__k : Nat) (t : KType) (env : CheckEnv) (__out : kayo_holds_submachineOut)
    (__h : runFuel kayo_holds_submachine_step __k (.call_holds_submachine t env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_submachine __v ∧ __kayo_fn_holds_submachine_fuel __k t env = .ok __v := by
  rw [holds_submachine_dispatch] at __h
  cases __r : __kayo_fn_holds_submachine_fuel __k t env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_submachine_request_eval {ε : Type} (__k : Nat) (t : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_holds_submachine (ε := ε) t env) (runFuel kayo_holds_submachine_step __k) =
      match __kayo_fn_holds_submachine_fuel __k t env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_submachine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_submachine_dispatch]
  cases __kayo_fn_holds_submachine_fuel __k t env <;> rfl

theorem holds_submachine_request_run (__k : Nat) (t : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_holds_submachine (ε := Empty) t env) (runFuel kayo_holds_submachine_step __k) = __kayo_fn_holds_submachine_fuel __k t env := by
  unfold KayoProg.run
  rw [holds_submachine_request_eval]
  cases __kayo_fn_holds_submachine_fuel __k t env <;> rfl


theorem v2_args_at_least_zero (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_args_at_least_fuel 0 ps args bounds = .timeout := rfl

theorem v2_args_at_least_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_args_at_least_step (__k + 1) (.call_v2_args_at_least ps args bounds) =
      tagOutcome kayo_v2_args_at_leastOut.ret_v2_args_at_least (KayoProg.run (__kayo_body_v2_args_at_least ps args bounds) (runFuel kayo_v2_args_at_least_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_args_at_least ps args bounds) (runFuel kayo_v2_args_at_least_step __k) kayo_v2_args_at_leastOut.ret_v2_args_at_least

theorem v2_args_at_least_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_args_at_least_fuel (__k + 1) ps args bounds = KayoProg.run (__kayo_body_v2_args_at_least ps args bounds) (runFuel kayo_v2_args_at_least_step __k) := by
  unfold __kayo_fn_v2_args_at_least_fuel
  rw [v2_args_at_least_raw_succ]
  cases KayoProg.run (__kayo_body_v2_args_at_least ps args bounds) (runFuel kayo_v2_args_at_least_step __k) <;> rfl

theorem v2_args_at_least_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_args_at_least_step __k (.call_v2_args_at_least ps args bounds) = tagOutcome kayo_v2_args_at_leastOut.ret_v2_args_at_least (__kayo_fn_v2_args_at_least_fuel __k ps args bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_args_at_least_raw_succ, v2_args_at_least_succ]

theorem v2_args_at_least_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) (__out : kayo_v2_args_at_leastOut)
    (__h : runFuel kayo_v2_args_at_least_step __k (.call_v2_args_at_least ps args bounds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_args_at_least __v ∧ __kayo_fn_v2_args_at_least_fuel __k ps args bounds = .ok __v := by
  rw [v2_args_at_least_dispatch] at __h
  cases __r : __kayo_fn_v2_args_at_least_fuel __k ps args bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_args_at_least_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_args_at_least (ε := ε) ps args bounds) (runFuel kayo_v2_args_at_least_step __k) =
      match __kayo_fn_v2_args_at_least_fuel __k ps args bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_args_at_least KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_args_at_least_dispatch]
  cases __kayo_fn_v2_args_at_least_fuel __k ps args bounds <;> rfl

theorem v2_args_at_least_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_args_at_least (ε := Empty) ps args bounds) (runFuel kayo_v2_args_at_least_step __k) = __kayo_fn_v2_args_at_least_fuel __k ps args bounds := by
  unfold KayoProg.run
  rw [v2_args_at_least_request_eval]
  cases __kayo_fn_v2_args_at_least_fuel __k ps args bounds <;> rfl


theorem v2_test_names_zero (t : KTestDecl) :
    __kayo_fn_v2_test_names_fuel 0 t = .timeout := rfl

theorem v2_test_names_raw_succ (__k : Nat) (t : KTestDecl) :
    runFuel kayo_v2_test_names_step (__k + 1) (.call_v2_test_names t) =
      tagOutcome kayo_v2_test_namesOut.ret_v2_test_names (KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) kayo_v2_test_namesOut.ret_v2_test_names

theorem v2_test_names_succ (__k : Nat) (t : KTestDecl) :
    __kayo_fn_v2_test_names_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) := by
  unfold __kayo_fn_v2_test_names_fuel
  rw [v2_test_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) <;> rfl

theorem v2_test_names_dispatch (__k : Nat) (t : KTestDecl) :
    runFuel kayo_v2_test_names_step __k (.call_v2_test_names t) = tagOutcome kayo_v2_test_namesOut.ret_v2_test_names (__kayo_fn_v2_test_names_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_test_names_raw_succ, v2_test_names_succ]

theorem v2_test_names_return_tag (__k : Nat) (t : KTestDecl) (__out : kayo_v2_test_namesOut)
    (__h : runFuel kayo_v2_test_names_step __k (.call_v2_test_names t) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_test_names __v ∧ __kayo_fn_v2_test_names_fuel __k t = .ok __v := by
  rw [v2_test_names_dispatch] at __h
  cases __r : __kayo_fn_v2_test_names_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_test_names_request_eval {ε : Type} (__k : Nat) (t : KTestDecl) :
    KayoProg.eval (__kayo_req_v2_test_names (ε := ε) t) (runFuel kayo_v2_test_names_step __k) =
      match __kayo_fn_v2_test_names_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_test_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_test_names_dispatch]
  cases __kayo_fn_v2_test_names_fuel __k t <;> rfl

theorem v2_test_names_request_run (__k : Nat) (t : KTestDecl) :
    KayoProg.run (__kayo_req_v2_test_names (ε := Empty) t) (runFuel kayo_v2_test_names_step __k) = __kayo_fn_v2_test_names_fuel __k t := by
  unfold KayoProg.run
  rw [v2_test_names_request_eval]
  cases __kayo_fn_v2_test_names_fuel __k t <;> rfl


end KayoSpec

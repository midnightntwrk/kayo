module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem diff_scope_zero (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel 0 ds env = .timeout := rfl

theorem diff_scope_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step (__k + 1) (.call_diff_scope ds env) =
      tagOutcome kayo_diff_scopeOut.ret_diff_scope (KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) kayo_diff_scopeOut.ret_diff_scope

theorem diff_scope_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) := by
  unfold __kayo_fn_diff_scope_fuel
  rw [diff_scope_raw_succ]
  cases KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) <;> rfl

theorem diff_scope_dispatch (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = tagOutcome kayo_diff_scopeOut.ret_diff_scope (__kayo_fn_diff_scope_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [diff_scope_raw_succ, diff_scope_succ]

theorem diff_scope_return_tag (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) (__out : kayo_diff_scopeOut)
    (__h : runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_diff_scope __v ∧ __kayo_fn_diff_scope_fuel __k ds env = .ok __v := by
  rw [diff_scope_dispatch] at __h
  cases __r : __kayo_fn_diff_scope_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem diff_scope_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_diff_scope (ε := ε) ds env) (runFuel kayo_diff_scope_step __k) =
      match __kayo_fn_diff_scope_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_diff_scope KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, diff_scope_dispatch]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl

theorem diff_scope_request_run (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_diff_scope (ε := Empty) ds env) (runFuel kayo_diff_scope_step __k) = __kayo_fn_diff_scope_fuel __k ds env := by
  unfold KayoProg.run
  rw [diff_scope_request_eval]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl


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


theorem v2_type_apps_zero (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel 0 t acc = .timeout := rfl

theorem v2_type_apps_raw_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step (__k + 1) (.call_v2_type_apps t acc) =
      tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) kayo_v2_type_appsOut.ret_v2_type_apps

theorem v2_type_apps_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) := by
  unfold __kayo_fn_v2_type_apps_fuel
  rw [v2_type_apps_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) <;> rfl

theorem v2_type_apps_dispatch (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (__kayo_fn_v2_type_apps_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_apps_raw_succ, v2_type_apps_succ]

theorem v2_type_apps_return_tag (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) (__out : kayo_v2_type_appsOut)
    (__h : runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = .ok __out) :
    ∃ __v : (List (String × (List KType))), __out = .ret_v2_type_apps __v ∧ __kayo_fn_v2_type_apps_fuel __k t acc = .ok __v := by
  rw [v2_type_apps_dispatch] at __h
  cases __r : __kayo_fn_v2_type_apps_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_apps_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_type_apps (ε := ε) t acc) (runFuel kayo_v2_type_apps_step __k) =
      match __kayo_fn_v2_type_apps_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_apps KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_apps_dispatch]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl

theorem v2_type_apps_request_run (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_type_apps (ε := Empty) t acc) (runFuel kayo_v2_type_apps_step __k) = __kayo_fn_v2_type_apps_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_apps_request_eval]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl


end KayoSpec

module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem closed_arg_zero (t : KType) (args : (KayoMap String KType)) :
    __kayo_fn_closed_arg_fuel 0 t args = .timeout := rfl

theorem closed_arg_raw_succ (__k : Nat) (t : KType) (args : (KayoMap String KType)) :
    runFuel kayo_closed_arg_step (__k + 1) (.call_closed_arg t args) =
      tagOutcome kayo_closed_argOut.ret_closed_arg (KayoProg.run (__kayo_body_closed_arg t args) (runFuel kayo_closed_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_closed_arg t args) (runFuel kayo_closed_arg_step __k) kayo_closed_argOut.ret_closed_arg

theorem closed_arg_succ (__k : Nat) (t : KType) (args : (KayoMap String KType)) :
    __kayo_fn_closed_arg_fuel (__k + 1) t args = KayoProg.run (__kayo_body_closed_arg t args) (runFuel kayo_closed_arg_step __k) := by
  unfold __kayo_fn_closed_arg_fuel
  rw [closed_arg_raw_succ]
  cases KayoProg.run (__kayo_body_closed_arg t args) (runFuel kayo_closed_arg_step __k) <;> rfl

theorem closed_arg_dispatch (__k : Nat) (t : KType) (args : (KayoMap String KType)) :
    runFuel kayo_closed_arg_step __k (.call_closed_arg t args) = tagOutcome kayo_closed_argOut.ret_closed_arg (__kayo_fn_closed_arg_fuel __k t args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [closed_arg_raw_succ, closed_arg_succ]

theorem closed_arg_return_tag (__k : Nat) (t : KType) (args : (KayoMap String KType)) (__out : kayo_closed_argOut)
    (__h : runFuel kayo_closed_arg_step __k (.call_closed_arg t args) = .ok __out) :
    ∃ __v : KType, __out = .ret_closed_arg __v ∧ __kayo_fn_closed_arg_fuel __k t args = .ok __v := by
  rw [closed_arg_dispatch] at __h
  cases __r : __kayo_fn_closed_arg_fuel __k t args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem closed_arg_request_eval {ε : Type} (__k : Nat) (t : KType) (args : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_closed_arg (ε := ε) t args) (runFuel kayo_closed_arg_step __k) =
      match __kayo_fn_closed_arg_fuel __k t args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_closed_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, closed_arg_dispatch]
  cases __kayo_fn_closed_arg_fuel __k t args <;> rfl

theorem closed_arg_request_run (__k : Nat) (t : KType) (args : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_closed_arg (ε := Empty) t args) (runFuel kayo_closed_arg_step __k) = __kayo_fn_closed_arg_fuel __k t args := by
  unfold KayoProg.run
  rw [closed_arg_request_eval]
  cases __kayo_fn_closed_arg_fuel __k t args <;> rfl


theorem closed_args_zero (ts : KTypeList) (args : (KayoMap String KType)) :
    __kayo_fn_closed_args_fuel 0 ts args = .timeout := rfl

theorem closed_args_raw_succ (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) :
    runFuel kayo_closed_arg_step (__k + 1) (.call_closed_args ts args) =
      tagOutcome kayo_closed_argOut.ret_closed_args (KayoProg.run (__kayo_body_closed_args ts args) (runFuel kayo_closed_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_closed_args ts args) (runFuel kayo_closed_arg_step __k) kayo_closed_argOut.ret_closed_args

theorem closed_args_succ (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) :
    __kayo_fn_closed_args_fuel (__k + 1) ts args = KayoProg.run (__kayo_body_closed_args ts args) (runFuel kayo_closed_arg_step __k) := by
  unfold __kayo_fn_closed_args_fuel
  rw [closed_args_raw_succ]
  cases KayoProg.run (__kayo_body_closed_args ts args) (runFuel kayo_closed_arg_step __k) <;> rfl

theorem closed_args_dispatch (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) :
    runFuel kayo_closed_arg_step __k (.call_closed_args ts args) = tagOutcome kayo_closed_argOut.ret_closed_args (__kayo_fn_closed_args_fuel __k ts args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [closed_args_raw_succ, closed_args_succ]

theorem closed_args_return_tag (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) (__out : kayo_closed_argOut)
    (__h : runFuel kayo_closed_arg_step __k (.call_closed_args ts args) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_closed_args __v ∧ __kayo_fn_closed_args_fuel __k ts args = .ok __v := by
  rw [closed_args_dispatch] at __h
  cases __r : __kayo_fn_closed_args_fuel __k ts args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem closed_args_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_closed_args (ε := ε) ts args) (runFuel kayo_closed_arg_step __k) =
      match __kayo_fn_closed_args_fuel __k ts args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_closed_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, closed_args_dispatch]
  cases __kayo_fn_closed_args_fuel __k ts args <;> rfl

theorem closed_args_request_run (__k : Nat) (ts : KTypeList) (args : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_closed_args (ε := Empty) ts args) (runFuel kayo_closed_arg_step __k) = __kayo_fn_closed_args_fuel __k ts args := by
  unfold KayoProg.run
  rw [closed_args_request_eval]
  cases __kayo_fn_closed_args_fuel __k ts args <;> rfl


theorem config_zero (v : KVal) :
    __kayo_fn_config_fuel 0 v = .timeout := rfl

theorem config_raw_succ (__k : Nat) (v : KVal) :
    runFuel kayo_config_step (__k + 1) (.call_config v) =
      tagOutcome kayo_configOut.ret_config (KayoProg.run (__kayo_body_config v) (runFuel kayo_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_config v) (runFuel kayo_config_step __k) kayo_configOut.ret_config

theorem config_succ (__k : Nat) (v : KVal) :
    __kayo_fn_config_fuel (__k + 1) v = KayoProg.run (__kayo_body_config v) (runFuel kayo_config_step __k) := by
  unfold __kayo_fn_config_fuel
  rw [config_raw_succ]
  cases KayoProg.run (__kayo_body_config v) (runFuel kayo_config_step __k) <;> rfl

theorem config_dispatch (__k : Nat) (v : KVal) :
    runFuel kayo_config_step __k (.call_config v) = tagOutcome kayo_configOut.ret_config (__kayo_fn_config_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [config_raw_succ, config_succ]

theorem config_return_tag (__k : Nat) (v : KVal) (__out : kayo_configOut)
    (__h : runFuel kayo_config_step __k (.call_config v) = .ok __out) :
    ∃ __v : KVal, __out = .ret_config __v ∧ __kayo_fn_config_fuel __k v = .ok __v := by
  rw [config_dispatch] at __h
  cases __r : __kayo_fn_config_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem config_request_eval {ε : Type} (__k : Nat) (v : KVal) :
    KayoProg.eval (__kayo_req_config (ε := ε) v) (runFuel kayo_config_step __k) =
      match __kayo_fn_config_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_config KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, config_dispatch]
  cases __kayo_fn_config_fuel __k v <;> rfl

theorem config_request_run (__k : Nat) (v : KVal) :
    KayoProg.run (__kayo_req_config (ε := Empty) v) (runFuel kayo_config_step __k) = __kayo_fn_config_fuel __k v := by
  unfold KayoProg.run
  rw [config_request_eval]
  cases __kayo_fn_config_fuel __k v <;> rfl


theorem configs_zero (m : (KayoMap String KVal)) :
    __kayo_fn_configs_fuel 0 m = .timeout := rfl

theorem configs_raw_succ (__k : Nat) (m : (KayoMap String KVal)) :
    runFuel kayo_config_step (__k + 1) (.call_configs m) =
      tagOutcome kayo_configOut.ret_configs (KayoProg.run (__kayo_body_configs m) (runFuel kayo_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_configs m) (runFuel kayo_config_step __k) kayo_configOut.ret_configs

theorem configs_succ (__k : Nat) (m : (KayoMap String KVal)) :
    __kayo_fn_configs_fuel (__k + 1) m = KayoProg.run (__kayo_body_configs m) (runFuel kayo_config_step __k) := by
  unfold __kayo_fn_configs_fuel
  rw [configs_raw_succ]
  cases KayoProg.run (__kayo_body_configs m) (runFuel kayo_config_step __k) <;> rfl

theorem configs_dispatch (__k : Nat) (m : (KayoMap String KVal)) :
    runFuel kayo_config_step __k (.call_configs m) = tagOutcome kayo_configOut.ret_configs (__kayo_fn_configs_fuel __k m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [configs_raw_succ, configs_succ]

theorem configs_return_tag (__k : Nat) (m : (KayoMap String KVal)) (__out : kayo_configOut)
    (__h : runFuel kayo_config_step __k (.call_configs m) = .ok __out) :
    ∃ __v : (KayoMap String KVal), __out = .ret_configs __v ∧ __kayo_fn_configs_fuel __k m = .ok __v := by
  rw [configs_dispatch] at __h
  cases __r : __kayo_fn_configs_fuel __k m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem configs_request_eval {ε : Type} (__k : Nat) (m : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_configs (ε := ε) m) (runFuel kayo_config_step __k) =
      match __kayo_fn_configs_fuel __k m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_configs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, configs_dispatch]
  cases __kayo_fn_configs_fuel __k m <;> rfl

theorem configs_request_run (__k : Nat) (m : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_configs (ε := Empty) m) (runFuel kayo_config_step __k) = __kayo_fn_configs_fuel __k m := by
  unfold KayoProg.run
  rw [configs_request_eval]
  cases __kayo_fn_configs_fuel __k m <;> rfl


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

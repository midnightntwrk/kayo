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


theorem v2_is_nat_form_zero (t : KType) (consts : (KayoSet String)) :
    __kayo_fn_v2_is_nat_form_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_form_raw_succ (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    runFuel kayo_v2_is_nat_form_step (__k + 1) (.call_v2_is_nat_form t consts) =
      tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) kayo_v2_is_nat_formOut.ret_v2_is_nat_form

theorem v2_is_nat_form_succ (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    __kayo_fn_v2_is_nat_form_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) := by
  unfold __kayo_fn_v2_is_nat_form_fuel
  rw [v2_is_nat_form_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) <;> rfl

theorem v2_is_nat_form_dispatch (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (__kayo_fn_v2_is_nat_form_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_form_raw_succ, v2_is_nat_form_succ]

theorem v2_is_nat_form_return_tag (__k : Nat) (t : KType) (consts : (KayoSet String)) (__out : kayo_v2_is_nat_formOut)
    (__h : runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_form __v ∧ __kayo_fn_v2_is_nat_form_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_form_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_form_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_is_nat_form (ε := ε) t consts) (runFuel kayo_v2_is_nat_form_step __k) =
      match __kayo_fn_v2_is_nat_form_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_form KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_form_dispatch]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl

theorem v2_is_nat_form_request_run (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_is_nat_form (ε := Empty) t consts) (runFuel kayo_v2_is_nat_form_step __k) = __kayo_fn_v2_is_nat_form_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_form_request_eval]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl


theorem state_match_arms_targets_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_targets_fuel 0 arms = .timeout := rfl

theorem state_match_arms_targets_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_targets_step (__k + 1) (.call_state_match_arms_targets arms) =
      tagOutcome kayo_state_match_arms_targetsOut.ret_state_match_arms_targets (KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) kayo_state_match_arms_targetsOut.ret_state_match_arms_targets

theorem state_match_arms_targets_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_targets_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) := by
  unfold __kayo_fn_state_match_arms_targets_fuel
  rw [state_match_arms_targets_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) <;> rfl

theorem state_match_arms_targets_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_targets_step __k (.call_state_match_arms_targets arms) = tagOutcome kayo_state_match_arms_targetsOut.ret_state_match_arms_targets (__kayo_fn_state_match_arms_targets_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_targets_raw_succ, state_match_arms_targets_succ]

theorem state_match_arms_targets_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_targetsOut)
    (__h : runFuel kayo_state_match_arms_targets_step __k (.call_state_match_arms_targets arms) = .ok __out) :
    ∃ __v : (List String), __out = .ret_state_match_arms_targets __v ∧ __kayo_fn_state_match_arms_targets_fuel __k arms = .ok __v := by
  rw [state_match_arms_targets_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_targets_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_targets_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_targets (ε := ε) arms) (runFuel kayo_state_match_arms_targets_step __k) =
      match __kayo_fn_state_match_arms_targets_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_targets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_targets_dispatch]
  cases __kayo_fn_state_match_arms_targets_fuel __k arms <;> rfl

theorem state_match_arms_targets_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_targets (ε := Empty) arms) (runFuel kayo_state_match_arms_targets_step __k) = __kayo_fn_state_match_arms_targets_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_targets_request_eval]
  cases __kayo_fn_state_match_arms_targets_fuel __k arms <;> rfl


theorem state_expr_targets_zero (se : KStateExpr) :
    __kayo_fn_state_expr_targets_fuel 0 se = .timeout := rfl

theorem state_expr_targets_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_state_match_arms_targets_step (__k + 1) (.call_state_expr_targets se) =
      tagOutcome kayo_state_match_arms_targetsOut.ret_state_expr_targets (KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) kayo_state_match_arms_targetsOut.ret_state_expr_targets

theorem state_expr_targets_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_state_expr_targets_fuel (__k + 1) se = KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) := by
  unfold __kayo_fn_state_expr_targets_fuel
  rw [state_expr_targets_raw_succ]
  cases KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) <;> rfl

theorem state_expr_targets_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_state_match_arms_targets_step __k (.call_state_expr_targets se) = tagOutcome kayo_state_match_arms_targetsOut.ret_state_expr_targets (__kayo_fn_state_expr_targets_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_expr_targets_raw_succ, state_expr_targets_succ]

theorem state_expr_targets_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_state_match_arms_targetsOut)
    (__h : runFuel kayo_state_match_arms_targets_step __k (.call_state_expr_targets se) = .ok __out) :
    ∃ __v : (List String), __out = .ret_state_expr_targets __v ∧ __kayo_fn_state_expr_targets_fuel __k se = .ok __v := by
  rw [state_expr_targets_dispatch] at __h
  cases __r : __kayo_fn_state_expr_targets_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_expr_targets_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_state_expr_targets (ε := ε) se) (runFuel kayo_state_match_arms_targets_step __k) =
      match __kayo_fn_state_expr_targets_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_expr_targets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_expr_targets_dispatch]
  cases __kayo_fn_state_expr_targets_fuel __k se <;> rfl

theorem state_expr_targets_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_state_expr_targets (ε := Empty) se) (runFuel kayo_state_match_arms_targets_step __k) = __kayo_fn_state_expr_targets_fuel __k se := by
  unfold KayoProg.run
  rw [state_expr_targets_request_eval]
  cases __kayo_fn_state_expr_targets_fuel __k se <;> rfl


theorem v2_reach_zero (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel 0 todo g seen = .timeout := rfl

theorem v2_reach_raw_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step (__k + 1) (.call_v2_reach todo g seen) =
      tagOutcome kayo_v2_reachOut.ret_v2_reach (KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) kayo_v2_reachOut.ret_v2_reach

theorem v2_reach_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) := by
  unfold __kayo_fn_v2_reach_fuel
  rw [v2_reach_raw_succ]
  cases KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) <;> rfl

theorem v2_reach_dispatch (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = tagOutcome kayo_v2_reachOut.ret_v2_reach (__kayo_fn_v2_reach_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_reach_raw_succ, v2_reach_succ]

theorem v2_reach_return_tag (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) (__out : kayo_v2_reachOut)
    (__h : runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_reach __v ∧ __kayo_fn_v2_reach_fuel __k todo g seen = .ok __v := by
  rw [v2_reach_dispatch] at __h
  cases __r : __kayo_fn_v2_reach_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_reach_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_reach (ε := ε) todo g seen) (runFuel kayo_v2_reach_step __k) =
      match __kayo_fn_v2_reach_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_reach_dispatch]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl

theorem v2_reach_request_run (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_reach (ε := Empty) todo g seen) (runFuel kayo_v2_reach_step __k) = __kayo_fn_v2_reach_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_reach_request_eval]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_hier_state_arms_zero (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel 0 arms env vars = .timeout := rfl

theorem check_hier_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step (__k + 1) (.call_check_hier_state_arms arms env vars) =
      tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) kayo_check_hier_state_armsOut.ret_check_hier_state_arms

theorem check_hier_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel (__k + 1) arms env vars = KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) := by
  unfold __kayo_fn_check_hier_state_arms_fuel
  rw [check_hier_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) <;> rfl

theorem check_hier_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms env vars) = tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (__kayo_fn_check_hier_state_arms_fuel __k arms env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_state_arms_raw_succ, check_hier_state_arms_succ]

theorem check_hier_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_state_armsOut)
    (__h : runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_state_arms __v ∧ __kayo_fn_check_hier_state_arms_fuel __k arms env vars = .ok __v := by
  rw [check_hier_state_arms_dispatch] at __h
  cases __r : __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_state_arms (ε := ε) arms env vars) (runFuel kayo_check_hier_state_arms_step __k) =
      match __kayo_fn_check_hier_state_arms_fuel __k arms env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_state_arms_dispatch]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rfl

theorem check_hier_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_state_arms (ε := Empty) arms env vars) (runFuel kayo_check_hier_state_arms_step __k) = __kayo_fn_check_hier_state_arms_fuel __k arms env vars := by
  unfold KayoProg.run
  rw [check_hier_state_arms_request_eval]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rfl


theorem check_hier_state_expr_zero (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_expr_fuel 0 se env vars = .timeout := rfl

theorem check_hier_state_expr_raw_succ (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step (__k + 1) (.call_check_hier_state_expr se env vars) =
      tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_expr (KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) kayo_check_hier_state_armsOut.ret_check_hier_state_expr

theorem check_hier_state_expr_succ (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_expr_fuel (__k + 1) se env vars = KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) := by
  unfold __kayo_fn_check_hier_state_expr_fuel
  rw [check_hier_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) <;> rfl

theorem check_hier_state_expr_dispatch (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_expr se env vars) = tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_expr (__kayo_fn_check_hier_state_expr_fuel __k se env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_state_expr_raw_succ, check_hier_state_expr_succ]

theorem check_hier_state_expr_return_tag (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_state_armsOut)
    (__h : runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_expr se env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_state_expr __v ∧ __kayo_fn_check_hier_state_expr_fuel __k se env vars = .ok __v := by
  rw [check_hier_state_expr_dispatch] at __h
  cases __r : __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_state_expr (ε := ε) se env vars) (runFuel kayo_check_hier_state_arms_step __k) =
      match __kayo_fn_check_hier_state_expr_fuel __k se env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_state_expr_dispatch]
  cases __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rfl

theorem check_hier_state_expr_request_run (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_state_expr (ε := Empty) se env vars) (runFuel kayo_check_hier_state_arms_step __k) = __kayo_fn_check_hier_state_expr_fuel __k se env vars := by
  unfold KayoProg.run
  rw [check_hier_state_expr_request_eval]
  cases __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rfl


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


theorem check_hier_fixpoint_zero (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel 0 rls tps env ts_by_state iters = .timeout := rfl

theorem check_hier_fixpoint_raw_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step (__k + 1) (.call_check_hier_fixpoint rls tps env ts_by_state iters) =
      tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) kayo_check_hier_fixpointOut.ret_check_hier_fixpoint

theorem check_hier_fixpoint_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel (__k + 1) rls tps env ts_by_state iters = KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) := by
  unfold __kayo_fn_check_hier_fixpoint_fuel
  rw [check_hier_fixpoint_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) <;> rfl

theorem check_hier_fixpoint_dispatch (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (__kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_fixpoint_raw_succ, check_hier_fixpoint_succ]

theorem check_hier_fixpoint_return_tag (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) (__out : kayo_check_hier_fixpointOut)
    (__h : runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_fixpoint __v ∧ __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters = .ok __v := by
  rw [check_hier_fixpoint_dispatch] at __h
  cases __r : __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_fixpoint_request_eval {ε : Type} (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.eval (__kayo_req_check_hier_fixpoint (ε := ε) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) =
      match __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_fixpoint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_fixpoint_dispatch]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl

theorem check_hier_fixpoint_request_run (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.run (__kayo_req_check_hier_fixpoint (ε := Empty) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) = __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters := by
  unfold KayoProg.run
  rw [check_hier_fixpoint_request_eval]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl


end KayoSpec

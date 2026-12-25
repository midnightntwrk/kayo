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

theorem desugar_attrs_pipes_zero (attrs : (List KAttr)) (cs : NatScope) :
    __kayo_fn_desugar_attrs_pipes_fuel 0 attrs cs = .timeout := rfl

theorem desugar_attrs_pipes_raw_succ (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    runFuel kayo_desugar_attrs_pipes_step (__k + 1) (.call_desugar_attrs_pipes attrs cs) =
      tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes

theorem desugar_attrs_pipes_succ (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    __kayo_fn_desugar_attrs_pipes_fuel (__k + 1) attrs cs = KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) := by
  unfold __kayo_fn_desugar_attrs_pipes_fuel
  rw [desugar_attrs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) <;> rfl

theorem desugar_attrs_pipes_dispatch (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs cs) = tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (__kayo_fn_desugar_attrs_pipes_fuel __k attrs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_attrs_pipes_raw_succ, desugar_attrs_pipes_succ]

theorem desugar_attrs_pipes_return_tag (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) (__out : kayo_desugar_attrs_pipesOut)
    (__h : runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs cs) = .ok __out) :
    ∃ __v : (Except String (List KAttr)), __out = .ret_desugar_attrs_pipes __v ∧ __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs = .ok __v := by
  rw [desugar_attrs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_attrs_pipes_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_attrs_pipes (ε := ε) attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) =
      match __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_attrs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_attrs_pipes_dispatch]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rfl

theorem desugar_attrs_pipes_request_run (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_attrs_pipes (ε := Empty) attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) = __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs := by
  unfold KayoProg.run
  rw [desugar_attrs_pipes_request_eval]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rfl


theorem check_hier_state_arms_zero (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel 0 arms scr_var scr_sh env vars = .timeout := rfl

theorem check_hier_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step (__k + 1) (.call_check_hier_state_arms arms scr_var scr_sh env vars) =
      tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (KayoProg.run (__kayo_body_check_hier_state_arms arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_state_arms arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k) kayo_check_hier_state_armsOut.ret_check_hier_state_arms

theorem check_hier_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel (__k + 1) arms scr_var scr_sh env vars = KayoProg.run (__kayo_body_check_hier_state_arms arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k) := by
  unfold __kayo_fn_check_hier_state_arms_fuel
  rw [check_hier_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_state_arms arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k) <;> rfl

theorem check_hier_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms scr_var scr_sh env vars) = tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (__kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_state_arms_raw_succ, check_hier_state_arms_succ]

theorem check_hier_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_state_armsOut)
    (__h : runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms scr_var scr_sh env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_state_arms __v ∧ __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars = .ok __v := by
  rw [check_hier_state_arms_dispatch] at __h
  cases __r : __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_state_arms (ε := ε) arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k) =
      match __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_state_arms_dispatch]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars <;> rfl

theorem check_hier_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_state_arms (ε := Empty) arms scr_var scr_sh env vars) (runFuel kayo_check_hier_state_arms_step __k) = __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars := by
  unfold KayoProg.run
  rw [check_hier_state_arms_request_eval]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms scr_var scr_sh env vars <;> rfl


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


end KayoSpec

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

theorem v2_check_written_nats_zero (ts : (List KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_check_written_nats_fuel 0 ts bounds = .timeout := rfl

theorem v2_check_written_nats_raw_succ (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_check_written_nats_step (__k + 1) (.call_v2_check_written_nats ts bounds) =
      tagOutcome kayo_v2_check_written_natsOut.ret_v2_check_written_nats (KayoProg.run (__kayo_body_v2_check_written_nats ts bounds) (runFuel kayo_v2_check_written_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_check_written_nats ts bounds) (runFuel kayo_v2_check_written_nats_step __k) kayo_v2_check_written_natsOut.ret_v2_check_written_nats

theorem v2_check_written_nats_succ (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_check_written_nats_fuel (__k + 1) ts bounds = KayoProg.run (__kayo_body_v2_check_written_nats ts bounds) (runFuel kayo_v2_check_written_nats_step __k) := by
  unfold __kayo_fn_v2_check_written_nats_fuel
  rw [v2_check_written_nats_raw_succ]
  cases KayoProg.run (__kayo_body_v2_check_written_nats ts bounds) (runFuel kayo_v2_check_written_nats_step __k) <;> rfl

theorem v2_check_written_nats_dispatch (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_check_written_nats_step __k (.call_v2_check_written_nats ts bounds) = tagOutcome kayo_v2_check_written_natsOut.ret_v2_check_written_nats (__kayo_fn_v2_check_written_nats_fuel __k ts bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_check_written_nats_raw_succ, v2_check_written_nats_succ]

theorem v2_check_written_nats_return_tag (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) (__out : kayo_v2_check_written_natsOut)
    (__h : runFuel kayo_v2_check_written_nats_step __k (.call_v2_check_written_nats ts bounds) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_check_written_nats __v ∧ __kayo_fn_v2_check_written_nats_fuel __k ts bounds = .ok __v := by
  rw [v2_check_written_nats_dispatch] at __h
  cases __r : __kayo_fn_v2_check_written_nats_fuel __k ts bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_check_written_nats_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_check_written_nats (ε := ε) ts bounds) (runFuel kayo_v2_check_written_nats_step __k) =
      match __kayo_fn_v2_check_written_nats_fuel __k ts bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_check_written_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_check_written_nats_dispatch]
  cases __kayo_fn_v2_check_written_nats_fuel __k ts bounds <;> rfl

theorem v2_check_written_nats_request_run (__k : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_check_written_nats (ε := Empty) ts bounds) (runFuel kayo_v2_check_written_nats_step __k) = __kayo_fn_v2_check_written_nats_fuel __k ts bounds := by
  unfold KayoProg.run
  rw [v2_check_written_nats_request_eval]
  cases __kayo_fn_v2_check_written_nats_fuel __k ts bounds <;> rfl


theorem try_ok_state_arms_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel 0 arms = .timeout := rfl

theorem try_ok_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_arms_step (__k + 1) (.call_try_ok_state_arms arms) =
      tagOutcome kayo_try_ok_state_armsOut.ret_try_ok_state_arms (KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_arms_step __k) kayo_try_ok_state_armsOut.ret_try_ok_state_arms

theorem try_ok_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel (__k + 1) arms = KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_arms_step __k) := by
  unfold __kayo_fn_try_ok_state_arms_fuel
  rw [try_ok_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_arms_step __k) <;> rfl

theorem try_ok_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_arms_step __k (.call_try_ok_state_arms arms) = tagOutcome kayo_try_ok_state_armsOut.ret_try_ok_state_arms (__kayo_fn_try_ok_state_arms_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_arms_raw_succ, try_ok_state_arms_succ]

theorem try_ok_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_try_ok_state_armsOut)
    (__h : runFuel kayo_try_ok_state_arms_step __k (.call_try_ok_state_arms arms) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_arms __v ∧ __kayo_fn_try_ok_state_arms_fuel __k arms = .ok __v := by
  rw [try_ok_state_arms_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_arms_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_try_ok_state_arms (ε := ε) arms) (runFuel kayo_try_ok_state_arms_step __k) =
      match __kayo_fn_try_ok_state_arms_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_arms_dispatch]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl

theorem try_ok_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_try_ok_state_arms (ε := Empty) arms) (runFuel kayo_try_ok_state_arms_step __k) = __kayo_fn_try_ok_state_arms_fuel __k arms := by
  unfold KayoProg.run
  rw [try_ok_state_arms_request_eval]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl


theorem try_ok_state_expr_zero (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel 0 se = .timeout := rfl

theorem try_ok_state_expr_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_arms_step (__k + 1) (.call_try_ok_state_expr se) =
      tagOutcome kayo_try_ok_state_armsOut.ret_try_ok_state_expr (KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_arms_step __k) kayo_try_ok_state_armsOut.ret_try_ok_state_expr

theorem try_ok_state_expr_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel (__k + 1) se = KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_arms_step __k) := by
  unfold __kayo_fn_try_ok_state_expr_fuel
  rw [try_ok_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_arms_step __k) <;> rfl

theorem try_ok_state_expr_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_arms_step __k (.call_try_ok_state_expr se) = tagOutcome kayo_try_ok_state_armsOut.ret_try_ok_state_expr (__kayo_fn_try_ok_state_expr_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_expr_raw_succ, try_ok_state_expr_succ]

theorem try_ok_state_expr_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_try_ok_state_armsOut)
    (__h : runFuel kayo_try_ok_state_arms_step __k (.call_try_ok_state_expr se) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_expr __v ∧ __kayo_fn_try_ok_state_expr_fuel __k se = .ok __v := by
  rw [try_ok_state_expr_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_expr_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_try_ok_state_expr (ε := ε) se) (runFuel kayo_try_ok_state_arms_step __k) =
      match __kayo_fn_try_ok_state_expr_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_expr_dispatch]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl

theorem try_ok_state_expr_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_try_ok_state_expr (ε := Empty) se) (runFuel kayo_try_ok_state_arms_step __k) = __kayo_fn_try_ok_state_expr_fuel __k se := by
  unfold KayoProg.run
  rw [try_ok_state_expr_request_eval]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl


end KayoSpec

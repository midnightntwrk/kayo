module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_diffs_zero (ds : (List KTapeDiff)) (s : Elab) :
    __kayo_fn_settle_diffs_fuel 0 ds s = .timeout := rfl

theorem settle_diffs_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) :
    runFuel kayo_settle_diffs_step (__k + 1) (.call_settle_diffs ds s) =
      tagOutcome kayo_settle_diffsOut.ret_settle_diffs (KayoProg.run (__kayo_body_settle_diffs ds s) (runFuel kayo_settle_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_diffs ds s) (runFuel kayo_settle_diffs_step __k) kayo_settle_diffsOut.ret_settle_diffs

theorem settle_diffs_succ (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) :
    __kayo_fn_settle_diffs_fuel (__k + 1) ds s = KayoProg.run (__kayo_body_settle_diffs ds s) (runFuel kayo_settle_diffs_step __k) := by
  unfold __kayo_fn_settle_diffs_fuel
  rw [settle_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_settle_diffs ds s) (runFuel kayo_settle_diffs_step __k) <;> rfl

theorem settle_diffs_dispatch (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) :
    runFuel kayo_settle_diffs_step __k (.call_settle_diffs ds s) = tagOutcome kayo_settle_diffsOut.ret_settle_diffs (__kayo_fn_settle_diffs_fuel __k ds s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_diffs_raw_succ, settle_diffs_succ]

theorem settle_diffs_return_tag (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) (__out : kayo_settle_diffsOut)
    (__h : runFuel kayo_settle_diffs_step __k (.call_settle_diffs ds s) = .ok __out) :
    ∃ __v : (List KTapeDiff), __out = .ret_settle_diffs __v ∧ __kayo_fn_settle_diffs_fuel __k ds s = .ok __v := by
  rw [settle_diffs_dispatch] at __h
  cases __r : __kayo_fn_settle_diffs_fuel __k ds s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_diffs_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_diffs (ε := ε) ds s) (runFuel kayo_settle_diffs_step __k) =
      match __kayo_fn_settle_diffs_fuel __k ds s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_diffs_dispatch]
  cases __kayo_fn_settle_diffs_fuel __k ds s <;> rfl

theorem settle_diffs_request_run (__k : Nat) (ds : (List KTapeDiff)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_diffs (ε := Empty) ds s) (runFuel kayo_settle_diffs_step __k) = __kayo_fn_settle_diffs_fuel __k ds s := by
  unfold KayoProg.run
  rw [settle_diffs_request_eval]
  cases __kayo_fn_settle_diffs_fuel __k ds s <;> rfl


theorem elab_state_zero (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    __kayo_fn_elab_state_fuel 0 env m st s = .timeout := rfl

theorem elab_state_raw_succ (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    runFuel kayo_elab_state_step (__k + 1) (.call_elab_state env m st s) =
      tagOutcome kayo_elab_stateOut.ret_elab_state (KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) kayo_elab_stateOut.ret_elab_state

theorem elab_state_succ (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    __kayo_fn_elab_state_fuel (__k + 1) env m st s = KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) := by
  unfold __kayo_fn_elab_state_fuel
  rw [elab_state_raw_succ]
  cases KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) <;> rfl

theorem elab_state_dispatch (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    runFuel kayo_elab_state_step __k (.call_elab_state env m st s) = tagOutcome kayo_elab_stateOut.ret_elab_state (__kayo_fn_elab_state_fuel __k env m st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_state_raw_succ, elab_state_succ]

theorem elab_state_return_tag (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) (__out : kayo_elab_stateOut)
    (__h : runFuel kayo_elab_state_step __k (.call_elab_state env m st s) = .ok __out) :
    ∃ __v : (Except String (KStateExpr × Elab)), __out = .ret_elab_state __v ∧ __kayo_fn_elab_state_fuel __k env m st s = .ok __v := by
  rw [elab_state_dispatch] at __h
  cases __r : __kayo_fn_elab_state_fuel __k env m st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_state_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_state (ε := ε) env m st s) (runFuel kayo_elab_state_step __k) =
      match __kayo_fn_elab_state_fuel __k env m st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_state KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_state_dispatch]
  cases __kayo_fn_elab_state_fuel __k env m st s <;> rfl

theorem elab_state_request_run (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    KayoProg.run (__kayo_req_elab_state (ε := Empty) env m st s) (runFuel kayo_elab_state_step __k) = __kayo_fn_elab_state_fuel __k env m st s := by
  unfold KayoProg.run
  rw [elab_state_request_eval]
  cases __kayo_fn_elab_state_fuel __k env m st s <;> rfl


theorem elab_state_arms_zero (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    __kayo_fn_elab_state_arms_fuel 0 env m arms t s = .timeout := rfl

theorem elab_state_arms_raw_succ (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    runFuel kayo_elab_state_step (__k + 1) (.call_elab_state_arms env m arms t s) =
      tagOutcome kayo_elab_stateOut.ret_elab_state_arms (KayoProg.run (__kayo_body_elab_state_arms env m arms t s) (runFuel kayo_elab_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_state_arms env m arms t s) (runFuel kayo_elab_state_step __k) kayo_elab_stateOut.ret_elab_state_arms

theorem elab_state_arms_succ (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    __kayo_fn_elab_state_arms_fuel (__k + 1) env m arms t s = KayoProg.run (__kayo_body_elab_state_arms env m arms t s) (runFuel kayo_elab_state_step __k) := by
  unfold __kayo_fn_elab_state_arms_fuel
  rw [elab_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_elab_state_arms env m arms t s) (runFuel kayo_elab_state_step __k) <;> rfl

theorem elab_state_arms_dispatch (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    runFuel kayo_elab_state_step __k (.call_elab_state_arms env m arms t s) = tagOutcome kayo_elab_stateOut.ret_elab_state_arms (__kayo_fn_elab_state_arms_fuel __k env m arms t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_state_arms_raw_succ, elab_state_arms_succ]

theorem elab_state_arms_return_tag (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) (__out : kayo_elab_stateOut)
    (__h : runFuel kayo_elab_state_step __k (.call_elab_state_arms env m arms t s) = .ok __out) :
    ∃ __v : (Except String ((List KStateMatchArm) × Elab)), __out = .ret_elab_state_arms __v ∧ __kayo_fn_elab_state_arms_fuel __k env m arms t s = .ok __v := by
  rw [elab_state_arms_dispatch] at __h
  cases __r : __kayo_fn_elab_state_arms_fuel __k env m arms t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_state_arms_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_state_arms (ε := ε) env m arms t s) (runFuel kayo_elab_state_step __k) =
      match __kayo_fn_elab_state_arms_fuel __k env m arms t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_state_arms_dispatch]
  cases __kayo_fn_elab_state_arms_fuel __k env m arms t s <;> rfl

theorem elab_state_arms_request_run (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (t : KType) (s : Elab) :
    KayoProg.run (__kayo_req_elab_state_arms (ε := Empty) env m arms t s) (runFuel kayo_elab_state_step __k) = __kayo_fn_elab_state_arms_fuel __k env m arms t s := by
  unfold KayoProg.run
  rw [elab_state_arms_request_eval]
  cases __kayo_fn_elab_state_arms_fuel __k env m arms t s <;> rfl


end KayoSpec

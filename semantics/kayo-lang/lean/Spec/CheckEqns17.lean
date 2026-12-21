module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem expand_tapes_zero (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    __kayo_fn_expand_tapes_fuel 0 ts env acc check_pools = .timeout := rfl

theorem expand_tapes_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    runFuel kayo_expand_tapes_step (__k + 1) (.call_expand_tapes ts env acc check_pools) =
      tagOutcome kayo_expand_tapesOut.ret_expand_tapes (KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) kayo_expand_tapesOut.ret_expand_tapes

theorem expand_tapes_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    __kayo_fn_expand_tapes_fuel (__k + 1) ts env acc check_pools = KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) := by
  unfold __kayo_fn_expand_tapes_fuel
  rw [expand_tapes_raw_succ]
  cases KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) <;> rfl

theorem expand_tapes_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    runFuel kayo_expand_tapes_step __k (.call_expand_tapes ts env acc check_pools) = tagOutcome kayo_expand_tapesOut.ret_expand_tapes (__kayo_fn_expand_tapes_fuel __k ts env acc check_pools) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_tapes_raw_succ, expand_tapes_succ]

theorem expand_tapes_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (__out : kayo_expand_tapesOut)
    (__h : runFuel kayo_expand_tapes_step __k (.call_expand_tapes ts env acc check_pools) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (Bool × KType))), __out = .ret_expand_tapes __v ∧ __kayo_fn_expand_tapes_fuel __k ts env acc check_pools = .ok __v := by
  rw [expand_tapes_dispatch] at __h
  cases __r : __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_tapes_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    KayoProg.eval (__kayo_req_expand_tapes (ε := ε) ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) =
      match __kayo_fn_expand_tapes_fuel __k ts env acc check_pools with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_tapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_tapes_dispatch]
  cases __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rfl

theorem expand_tapes_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    KayoProg.run (__kayo_req_expand_tapes (ε := Empty) ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) = __kayo_fn_expand_tapes_fuel __k ts env acc check_pools := by
  unfold KayoProg.run
  rw [expand_tapes_request_eval]
  cases __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rfl


theorem state_match_arms_value_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel 0 arms = .timeout := rfl

theorem state_match_arms_value_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_match_arms_value arms) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_match_arms_value

theorem state_match_arms_value_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_match_arms_value_fuel
  rw [state_match_arms_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_match_arms_value_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (__kayo_fn_state_match_arms_value_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_value_raw_succ, state_match_arms_value_succ]

theorem state_match_arms_value_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = .ok __out) :
    ∃ __v : (List KMatchArm), __out = .ret_state_match_arms_value __v ∧ __kayo_fn_state_match_arms_value_fuel __k arms = .ok __v := by
  rw [state_match_arms_value_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_value_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_value_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_value (ε := ε) arms) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_match_arms_value_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_value_dispatch]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl

theorem state_match_arms_value_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_value (ε := Empty) arms) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_match_arms_value_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_value_request_eval]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl


theorem state_value_zero (s : KStateExpr) :
    __kayo_fn_state_value_fuel 0 s = .timeout := rfl

theorem state_value_raw_succ (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_value s) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_value (KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_value

theorem state_value_succ (__k : Nat) (s : KStateExpr) :
    __kayo_fn_state_value_fuel (__k + 1) s = KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_value_fuel
  rw [state_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_value_dispatch (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = tagOutcome kayo_state_match_arms_valueOut.ret_state_value (__kayo_fn_state_value_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_value_raw_succ, state_value_succ]

theorem state_value_return_tag (__k : Nat) (s : KStateExpr) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_state_value __v ∧ __kayo_fn_state_value_fuel __k s = .ok __v := by
  rw [state_value_dispatch] at __h
  cases __r : __kayo_fn_state_value_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_value_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) :
    KayoProg.eval (__kayo_req_state_value (ε := ε) s) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_value_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_value_dispatch]
  cases __kayo_fn_state_value_fuel __k s <;> rfl

theorem state_value_request_run (__k : Nat) (s : KStateExpr) :
    KayoProg.run (__kayo_req_state_value (ε := Empty) s) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_value_fuel __k s := by
  unfold KayoProg.run
  rw [state_value_request_eval]
  cases __kayo_fn_state_value_fuel __k s <;> rfl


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


theorem check_world2_zero (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel 0 todo env = .timeout := rfl

theorem check_world2_raw_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step (__k + 1) (.call_check_world2 todo env) =
      tagOutcome kayo_check_world2Out.ret_check_world2 (KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) kayo_check_world2Out.ret_check_world2

theorem check_world2_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel (__k + 1) todo env = KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) := by
  unfold __kayo_fn_check_world2_fuel
  rw [check_world2_raw_succ]
  cases KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) <;> rfl

theorem check_world2_dispatch (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = tagOutcome kayo_check_world2Out.ret_check_world2 (__kayo_fn_check_world2_fuel __k todo env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_world2_raw_succ, check_world2_succ]

theorem check_world2_return_tag (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) (__out : kayo_check_world2Out)
    (__h : runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_world2 __v ∧ __kayo_fn_check_world2_fuel __k todo env = .ok __v := by
  rw [check_world2_dispatch] at __h
  cases __r : __kayo_fn_check_world2_fuel __k todo env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_world2_request_eval {ε : Type} (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_world2 (ε := ε) todo env) (runFuel kayo_check_world2_step __k) =
      match __kayo_fn_check_world2_fuel __k todo env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_world2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_world2_dispatch]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl

theorem check_world2_request_run (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_world2 (ε := Empty) todo env) (runFuel kayo_check_world2_step __k) = __kayo_fn_check_world2_fuel __k todo env := by
  unfold KayoProg.run
  rw [check_world2_request_eval]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl


end KayoSpec

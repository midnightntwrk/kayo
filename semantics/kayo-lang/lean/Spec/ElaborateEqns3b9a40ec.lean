module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_state_zero (st : KStateExpr) (s : Elab) :
    __kayo_fn_settle_state_fuel 0 st s = .timeout := rfl

theorem settle_state_raw_succ (__k : Nat) (st : KStateExpr) (s : Elab) :
    runFuel kayo_settle_state_step (__k + 1) (.call_settle_state st s) =
      tagOutcome kayo_settle_stateOut.ret_settle_state (KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) kayo_settle_stateOut.ret_settle_state

theorem settle_state_succ (__k : Nat) (st : KStateExpr) (s : Elab) :
    __kayo_fn_settle_state_fuel (__k + 1) st s = KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) := by
  unfold __kayo_fn_settle_state_fuel
  rw [settle_state_raw_succ]
  cases KayoProg.run (__kayo_body_settle_state st s) (runFuel kayo_settle_state_step __k) <;> rfl

theorem settle_state_dispatch (__k : Nat) (st : KStateExpr) (s : Elab) :
    runFuel kayo_settle_state_step __k (.call_settle_state st s) = tagOutcome kayo_settle_stateOut.ret_settle_state (__kayo_fn_settle_state_fuel __k st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_state_raw_succ, settle_state_succ]

theorem settle_state_return_tag (__k : Nat) (st : KStateExpr) (s : Elab) (__out : kayo_settle_stateOut)
    (__h : runFuel kayo_settle_state_step __k (.call_settle_state st s) = .ok __out) :
    ∃ __v : KStateExpr, __out = .ret_settle_state __v ∧ __kayo_fn_settle_state_fuel __k st s = .ok __v := by
  rw [settle_state_dispatch] at __h
  cases __r : __kayo_fn_settle_state_fuel __k st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_state_request_eval {ε : Type} (__k : Nat) (st : KStateExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_state (ε := ε) st s) (runFuel kayo_settle_state_step __k) =
      match __kayo_fn_settle_state_fuel __k st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_state KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_state_dispatch]
  cases __kayo_fn_settle_state_fuel __k st s <;> rfl

theorem settle_state_request_run (__k : Nat) (st : KStateExpr) (s : Elab) :
    KayoProg.run (__kayo_req_settle_state (ε := Empty) st s) (runFuel kayo_settle_state_step __k) = __kayo_fn_settle_state_fuel __k st s := by
  unfold KayoProg.run
  rw [settle_state_request_eval]
  cases __kayo_fn_settle_state_fuel __k st s <;> rfl


theorem block_stmts_zero (b : KBlock) :
    __kayo_fn_block_stmts_fuel 0 b = .timeout := rfl

theorem block_stmts_raw_succ (__k : Nat) (b : KBlock) :
    runFuel kayo_block_stmts_step (__k + 1) (.call_block_stmts b) =
      tagOutcome kayo_block_stmtsOut.ret_block_stmts (KayoProg.run (__kayo_body_block_stmts b) (runFuel kayo_block_stmts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_block_stmts b) (runFuel kayo_block_stmts_step __k) kayo_block_stmtsOut.ret_block_stmts

theorem block_stmts_succ (__k : Nat) (b : KBlock) :
    __kayo_fn_block_stmts_fuel (__k + 1) b = KayoProg.run (__kayo_body_block_stmts b) (runFuel kayo_block_stmts_step __k) := by
  unfold __kayo_fn_block_stmts_fuel
  rw [block_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_block_stmts b) (runFuel kayo_block_stmts_step __k) <;> rfl

theorem block_stmts_dispatch (__k : Nat) (b : KBlock) :
    runFuel kayo_block_stmts_step __k (.call_block_stmts b) = tagOutcome kayo_block_stmtsOut.ret_block_stmts (__kayo_fn_block_stmts_fuel __k b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [block_stmts_raw_succ, block_stmts_succ]

theorem block_stmts_return_tag (__k : Nat) (b : KBlock) (__out : kayo_block_stmtsOut)
    (__h : runFuel kayo_block_stmts_step __k (.call_block_stmts b) = .ok __out) :
    ∃ __v : (List KStmt), __out = .ret_block_stmts __v ∧ __kayo_fn_block_stmts_fuel __k b = .ok __v := by
  rw [block_stmts_dispatch] at __h
  cases __r : __kayo_fn_block_stmts_fuel __k b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem block_stmts_request_eval {ε : Type} (__k : Nat) (b : KBlock) :
    KayoProg.eval (__kayo_req_block_stmts (ε := ε) b) (runFuel kayo_block_stmts_step __k) =
      match __kayo_fn_block_stmts_fuel __k b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_block_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, block_stmts_dispatch]
  cases __kayo_fn_block_stmts_fuel __k b <;> rfl

theorem block_stmts_request_run (__k : Nat) (b : KBlock) :
    KayoProg.run (__kayo_req_block_stmts (ε := Empty) b) (runFuel kayo_block_stmts_step __k) = __kayo_fn_block_stmts_fuel __k b := by
  unfold KayoProg.run
  rw [block_stmts_request_eval]
  cases __kayo_fn_block_stmts_fuel __k b <;> rfl


theorem elab_binds_zero (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    __kayo_fn_elab_binds_fuel 0 env bs s = .timeout := rfl

theorem elab_binds_raw_succ (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    runFuel kayo_elab_binds_step (__k + 1) (.call_elab_binds env bs s) =
      tagOutcome kayo_elab_bindsOut.ret_elab_binds (KayoProg.run (__kayo_body_elab_binds env bs s) (runFuel kayo_elab_binds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_binds env bs s) (runFuel kayo_elab_binds_step __k) kayo_elab_bindsOut.ret_elab_binds

theorem elab_binds_succ (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    __kayo_fn_elab_binds_fuel (__k + 1) env bs s = KayoProg.run (__kayo_body_elab_binds env bs s) (runFuel kayo_elab_binds_step __k) := by
  unfold __kayo_fn_elab_binds_fuel
  rw [elab_binds_raw_succ]
  cases KayoProg.run (__kayo_body_elab_binds env bs s) (runFuel kayo_elab_binds_step __k) <;> rfl

theorem elab_binds_dispatch (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    runFuel kayo_elab_binds_step __k (.call_elab_binds env bs s) = tagOutcome kayo_elab_bindsOut.ret_elab_binds (__kayo_fn_elab_binds_fuel __k env bs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_binds_raw_succ, elab_binds_succ]

theorem elab_binds_return_tag (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) (__out : kayo_elab_bindsOut)
    (__h : runFuel kayo_elab_binds_step __k (.call_elab_binds env bs s) = .ok __out) :
    ∃ __v : (Except String ((List KHookBind) × Elab)), __out = .ret_elab_binds __v ∧ __kayo_fn_elab_binds_fuel __k env bs s = .ok __v := by
  rw [elab_binds_dispatch] at __h
  cases __r : __kayo_fn_elab_binds_fuel __k env bs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_binds_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_binds (ε := ε) env bs s) (runFuel kayo_elab_binds_step __k) =
      match __kayo_fn_elab_binds_fuel __k env bs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_binds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_binds_dispatch]
  cases __kayo_fn_elab_binds_fuel __k env bs s <;> rfl

theorem elab_binds_request_run (__k : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_binds (ε := Empty) env bs s) (runFuel kayo_elab_binds_step __k) = __kayo_fn_elab_binds_fuel __k env bs s := by
  unfold KayoProg.run
  rw [elab_binds_request_eval]
  cases __kayo_fn_elab_binds_fuel __k env bs s <;> rfl


end KayoSpec

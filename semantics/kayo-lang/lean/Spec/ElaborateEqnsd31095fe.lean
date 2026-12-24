module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem settle_zero (e : KExpr) (s : Elab) :
    __kayo_fn_settle_fuel 0 e s = .timeout := rfl

theorem settle_raw_succ (__k : Nat) (e : KExpr) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle e s) =
      tagOutcome kayo_settleOut.ret_settle (KayoProg.run (__kayo_body_settle e s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle e s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle

theorem settle_succ (__k : Nat) (e : KExpr) (s : Elab) :
    __kayo_fn_settle_fuel (__k + 1) e s = KayoProg.run (__kayo_body_settle e s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_fuel
  rw [settle_raw_succ]
  cases KayoProg.run (__kayo_body_settle e s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_dispatch (__k : Nat) (e : KExpr) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle e s) = tagOutcome kayo_settleOut.ret_settle (__kayo_fn_settle_fuel __k e s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_raw_succ, settle_succ]

theorem settle_return_tag (__k : Nat) (e : KExpr) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle e s) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_settle __v ∧ __kayo_fn_settle_fuel __k e s = .ok __v := by
  rw [settle_dispatch] at __h
  cases __r : __kayo_fn_settle_fuel __k e s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_request_eval {ε : Type} (__k : Nat) (e : KExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_settle (ε := ε) e s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_fuel __k e s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_dispatch]
  cases __kayo_fn_settle_fuel __k e s <;> rfl

theorem settle_request_run (__k : Nat) (e : KExpr) (s : Elab) :
    KayoProg.run (__kayo_req_settle (ε := Empty) e s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_fuel __k e s := by
  unfold KayoProg.run
  rw [settle_request_eval]
  cases __kayo_fn_settle_fuel __k e s <;> rfl


theorem settle_all_zero (es : (List KExpr)) (s : Elab) :
    __kayo_fn_settle_all_fuel 0 es s = .timeout := rfl

theorem settle_all_raw_succ (__k : Nat) (es : (List KExpr)) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_all es s) =
      tagOutcome kayo_settleOut.ret_settle_all (KayoProg.run (__kayo_body_settle_all es s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_all es s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_all

theorem settle_all_succ (__k : Nat) (es : (List KExpr)) (s : Elab) :
    __kayo_fn_settle_all_fuel (__k + 1) es s = KayoProg.run (__kayo_body_settle_all es s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_all_fuel
  rw [settle_all_raw_succ]
  cases KayoProg.run (__kayo_body_settle_all es s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_all_dispatch (__k : Nat) (es : (List KExpr)) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_all es s) = tagOutcome kayo_settleOut.ret_settle_all (__kayo_fn_settle_all_fuel __k es s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_all_raw_succ, settle_all_succ]

theorem settle_all_return_tag (__k : Nat) (es : (List KExpr)) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_all es s) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_settle_all __v ∧ __kayo_fn_settle_all_fuel __k es s = .ok __v := by
  rw [settle_all_dispatch] at __h
  cases __r : __kayo_fn_settle_all_fuel __k es s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_all_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_all (ε := ε) es s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_all_fuel __k es s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_all_dispatch]
  cases __kayo_fn_settle_all_fuel __k es s <;> rfl

theorem settle_all_request_run (__k : Nat) (es : (List KExpr)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_all (ε := Empty) es s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_all_fuel __k es s := by
  unfold KayoProg.run
  rw [settle_all_request_eval]
  cases __kayo_fn_settle_all_fuel __k es s <;> rfl


theorem settle_block_zero (b : KBlock) (s : Elab) :
    __kayo_fn_settle_block_fuel 0 b s = .timeout := rfl

theorem settle_block_raw_succ (__k : Nat) (b : KBlock) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_block b s) =
      tagOutcome kayo_settleOut.ret_settle_block (KayoProg.run (__kayo_body_settle_block b s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_block b s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_block

theorem settle_block_succ (__k : Nat) (b : KBlock) (s : Elab) :
    __kayo_fn_settle_block_fuel (__k + 1) b s = KayoProg.run (__kayo_body_settle_block b s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_block_fuel
  rw [settle_block_raw_succ]
  cases KayoProg.run (__kayo_body_settle_block b s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_block_dispatch (__k : Nat) (b : KBlock) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_block b s) = tagOutcome kayo_settleOut.ret_settle_block (__kayo_fn_settle_block_fuel __k b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_block_raw_succ, settle_block_succ]

theorem settle_block_return_tag (__k : Nat) (b : KBlock) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_block b s) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_settle_block __v ∧ __kayo_fn_settle_block_fuel __k b s = .ok __v := by
  rw [settle_block_dispatch] at __h
  cases __r : __kayo_fn_settle_block_fuel __k b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_block (ε := ε) b s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_block_fuel __k b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_block_dispatch]
  cases __kayo_fn_settle_block_fuel __k b s <;> rfl

theorem settle_block_request_run (__k : Nat) (b : KBlock) (s : Elab) :
    KayoProg.run (__kayo_req_settle_block (ε := Empty) b s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_block_fuel __k b s := by
  unfold KayoProg.run
  rw [settle_block_request_eval]
  cases __kayo_fn_settle_block_fuel __k b s <;> rfl


theorem settle_inits_zero (fs : (List KFieldInit)) (s : Elab) :
    __kayo_fn_settle_inits_fuel 0 fs s = .timeout := rfl

theorem settle_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_inits fs s) =
      tagOutcome kayo_settleOut.ret_settle_inits (KayoProg.run (__kayo_body_settle_inits fs s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_inits fs s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_inits

theorem settle_inits_succ (__k : Nat) (fs : (List KFieldInit)) (s : Elab) :
    __kayo_fn_settle_inits_fuel (__k + 1) fs s = KayoProg.run (__kayo_body_settle_inits fs s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_inits_fuel
  rw [settle_inits_raw_succ]
  cases KayoProg.run (__kayo_body_settle_inits fs s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_inits fs s) = tagOutcome kayo_settleOut.ret_settle_inits (__kayo_fn_settle_inits_fuel __k fs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_inits_raw_succ, settle_inits_succ]

theorem settle_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_inits fs s) = .ok __out) :
    ∃ __v : (List KFieldInit), __out = .ret_settle_inits __v ∧ __kayo_fn_settle_inits_fuel __k fs s = .ok __v := by
  rw [settle_inits_dispatch] at __h
  cases __r : __kayo_fn_settle_inits_fuel __k fs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_inits (ε := ε) fs s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_inits_fuel __k fs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_inits_dispatch]
  cases __kayo_fn_settle_inits_fuel __k fs s <;> rfl

theorem settle_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_inits (ε := Empty) fs s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_inits_fuel __k fs s := by
  unfold KayoProg.run
  rw [settle_inits_request_eval]
  cases __kayo_fn_settle_inits_fuel __k fs s <;> rfl


theorem settle_opt_zero (e : (Option KExpr)) (s : Elab) :
    __kayo_fn_settle_opt_fuel 0 e s = .timeout := rfl

theorem settle_opt_raw_succ (__k : Nat) (e : (Option KExpr)) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_opt e s) =
      tagOutcome kayo_settleOut.ret_settle_opt (KayoProg.run (__kayo_body_settle_opt e s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_opt e s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_opt

theorem settle_opt_succ (__k : Nat) (e : (Option KExpr)) (s : Elab) :
    __kayo_fn_settle_opt_fuel (__k + 1) e s = KayoProg.run (__kayo_body_settle_opt e s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_opt_fuel
  rw [settle_opt_raw_succ]
  cases KayoProg.run (__kayo_body_settle_opt e s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_opt_dispatch (__k : Nat) (e : (Option KExpr)) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_opt e s) = tagOutcome kayo_settleOut.ret_settle_opt (__kayo_fn_settle_opt_fuel __k e s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_opt_raw_succ, settle_opt_succ]

theorem settle_opt_return_tag (__k : Nat) (e : (Option KExpr)) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_opt e s) = .ok __out) :
    ∃ __v : (Option KExpr), __out = .ret_settle_opt __v ∧ __kayo_fn_settle_opt_fuel __k e s = .ok __v := by
  rw [settle_opt_dispatch] at __h
  cases __r : __kayo_fn_settle_opt_fuel __k e s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_opt_request_eval {ε : Type} (__k : Nat) (e : (Option KExpr)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_opt (ε := ε) e s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_opt_fuel __k e s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_opt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_opt_dispatch]
  cases __kayo_fn_settle_opt_fuel __k e s <;> rfl

theorem settle_opt_request_run (__k : Nat) (e : (Option KExpr)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_opt (ε := Empty) e s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_opt_fuel __k e s := by
  unfold KayoProg.run
  rw [settle_opt_request_eval]
  cases __kayo_fn_settle_opt_fuel __k e s <;> rfl


theorem settle_opt_block_zero (b : (Option KBlock)) (s : Elab) :
    __kayo_fn_settle_opt_block_fuel 0 b s = .timeout := rfl

theorem settle_opt_block_raw_succ (__k : Nat) (b : (Option KBlock)) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_opt_block b s) =
      tagOutcome kayo_settleOut.ret_settle_opt_block (KayoProg.run (__kayo_body_settle_opt_block b s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_opt_block b s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_opt_block

theorem settle_opt_block_succ (__k : Nat) (b : (Option KBlock)) (s : Elab) :
    __kayo_fn_settle_opt_block_fuel (__k + 1) b s = KayoProg.run (__kayo_body_settle_opt_block b s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_opt_block_fuel
  rw [settle_opt_block_raw_succ]
  cases KayoProg.run (__kayo_body_settle_opt_block b s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_opt_block_dispatch (__k : Nat) (b : (Option KBlock)) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_opt_block b s) = tagOutcome kayo_settleOut.ret_settle_opt_block (__kayo_fn_settle_opt_block_fuel __k b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_opt_block_raw_succ, settle_opt_block_succ]

theorem settle_opt_block_return_tag (__k : Nat) (b : (Option KBlock)) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_opt_block b s) = .ok __out) :
    ∃ __v : (Option KBlock), __out = .ret_settle_opt_block __v ∧ __kayo_fn_settle_opt_block_fuel __k b s = .ok __v := by
  rw [settle_opt_block_dispatch] at __h
  cases __r : __kayo_fn_settle_opt_block_fuel __k b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_opt_block_request_eval {ε : Type} (__k : Nat) (b : (Option KBlock)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_opt_block (ε := ε) b s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_opt_block_fuel __k b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_opt_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_opt_block_dispatch]
  cases __kayo_fn_settle_opt_block_fuel __k b s <;> rfl

theorem settle_opt_block_request_run (__k : Nat) (b : (Option KBlock)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_opt_block (ε := Empty) b s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_opt_block_fuel __k b s := by
  unfold KayoProg.run
  rw [settle_opt_block_request_eval]
  cases __kayo_fn_settle_opt_block_fuel __k b s <;> rfl


theorem settle_stmt_zero (st : KStmt) (s : Elab) :
    __kayo_fn_settle_stmt_fuel 0 st s = .timeout := rfl

theorem settle_stmt_raw_succ (__k : Nat) (st : KStmt) (s : Elab) :
    runFuel kayo_settle_step (__k + 1) (.call_settle_stmt st s) =
      tagOutcome kayo_settleOut.ret_settle_stmt (KayoProg.run (__kayo_body_settle_stmt st s) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_stmt st s) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle_stmt

theorem settle_stmt_succ (__k : Nat) (st : KStmt) (s : Elab) :
    __kayo_fn_settle_stmt_fuel (__k + 1) st s = KayoProg.run (__kayo_body_settle_stmt st s) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_stmt_fuel
  rw [settle_stmt_raw_succ]
  cases KayoProg.run (__kayo_body_settle_stmt st s) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_stmt_dispatch (__k : Nat) (st : KStmt) (s : Elab) :
    runFuel kayo_settle_step __k (.call_settle_stmt st s) = tagOutcome kayo_settleOut.ret_settle_stmt (__kayo_fn_settle_stmt_fuel __k st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_stmt_raw_succ, settle_stmt_succ]

theorem settle_stmt_return_tag (__k : Nat) (st : KStmt) (s : Elab) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle_stmt st s) = .ok __out) :
    ∃ __v : KStmt, __out = .ret_settle_stmt __v ∧ __kayo_fn_settle_stmt_fuel __k st s = .ok __v := by
  rw [settle_stmt_dispatch] at __h
  cases __r : __kayo_fn_settle_stmt_fuel __k st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_stmt_request_eval {ε : Type} (__k : Nat) (st : KStmt) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_stmt (ε := ε) st s) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_stmt_fuel __k st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_stmt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_stmt_dispatch]
  cases __kayo_fn_settle_stmt_fuel __k st s <;> rfl

theorem settle_stmt_request_run (__k : Nat) (st : KStmt) (s : Elab) :
    KayoProg.run (__kayo_req_settle_stmt (ε := Empty) st s) (runFuel kayo_settle_step __k) = __kayo_fn_settle_stmt_fuel __k st s := by
  unfold KayoProg.run
  rw [settle_stmt_request_eval]
  cases __kayo_fn_settle_stmt_fuel __k st s <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_match_arms_parity_zero (arms : (List KMatchArm)) :
    __kayo_fn_check_match_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_match_arms_parity_raw_succ (__k : Nat) (arms : (List KMatchArm)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_match_arms_parity arms) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_match_arms_parity (KayoProg.run (__kayo_body_check_match_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_match_arms_parity

theorem check_match_arms_parity_succ (__k : Nat) (arms : (List KMatchArm)) :
    __kayo_fn_check_match_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_match_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_match_arms_parity_fuel
  rw [check_match_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_match_arms_parity_dispatch (__k : Nat) (arms : (List KMatchArm)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_match_arms_parity arms) = tagOutcome kayo_check_match_arms_parityOut.ret_check_match_arms_parity (__kayo_fn_check_match_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_parity_raw_succ, check_match_arms_parity_succ]

theorem check_match_arms_parity_return_tag (__k : Nat) (arms : (List KMatchArm)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_match_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_match_arms_parity __v ∧ __kayo_fn_check_match_arms_parity_fuel __k arms = .ok __v := by
  rw [check_match_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) :
    KayoProg.eval (__kayo_req_check_match_arms_parity (ε := ε) arms) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_match_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_parity_dispatch]
  cases __kayo_fn_check_match_arms_parity_fuel __k arms <;> rfl

theorem check_match_arms_parity_request_run (__k : Nat) (arms : (List KMatchArm)) :
    KayoProg.run (__kayo_req_check_match_arms_parity (ε := Empty) arms) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_match_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_match_arms_parity_request_eval]
  cases __kayo_fn_check_match_arms_parity_fuel __k arms <;> rfl


theorem check_list_elems_parity_zero (es : (List KListElem)) :
    __kayo_fn_check_list_elems_parity_fuel 0 es = .timeout := rfl

theorem check_list_elems_parity_raw_succ (__k : Nat) (es : (List KListElem)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_list_elems_parity es) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_list_elems_parity (KayoProg.run (__kayo_body_check_list_elems_parity es) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_list_elems_parity es) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_list_elems_parity

theorem check_list_elems_parity_succ (__k : Nat) (es : (List KListElem)) :
    __kayo_fn_check_list_elems_parity_fuel (__k + 1) es = KayoProg.run (__kayo_body_check_list_elems_parity es) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_list_elems_parity_fuel
  rw [check_list_elems_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_list_elems_parity es) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_list_elems_parity_dispatch (__k : Nat) (es : (List KListElem)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_list_elems_parity es) = tagOutcome kayo_check_match_arms_parityOut.ret_check_list_elems_parity (__kayo_fn_check_list_elems_parity_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_list_elems_parity_raw_succ, check_list_elems_parity_succ]

theorem check_list_elems_parity_return_tag (__k : Nat) (es : (List KListElem)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_list_elems_parity es) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_list_elems_parity __v ∧ __kayo_fn_check_list_elems_parity_fuel __k es = .ok __v := by
  rw [check_list_elems_parity_dispatch] at __h
  cases __r : __kayo_fn_check_list_elems_parity_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_list_elems_parity_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) :
    KayoProg.eval (__kayo_req_check_list_elems_parity (ε := ε) es) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_list_elems_parity_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_list_elems_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_list_elems_parity_dispatch]
  cases __kayo_fn_check_list_elems_parity_fuel __k es <;> rfl

theorem check_list_elems_parity_request_run (__k : Nat) (es : (List KListElem)) :
    KayoProg.run (__kayo_req_check_list_elems_parity (ε := Empty) es) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_list_elems_parity_fuel __k es := by
  unfold KayoProg.run
  rw [check_list_elems_parity_request_eval]
  cases __kayo_fn_check_list_elems_parity_fuel __k es <;> rfl


theorem check_handle_arms_parity_zero (arms : (List KHandleArm)) :
    __kayo_fn_check_handle_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_handle_arms_parity_raw_succ (__k : Nat) (arms : (List KHandleArm)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_handle_arms_parity arms) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_handle_arms_parity (KayoProg.run (__kayo_body_check_handle_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_handle_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_handle_arms_parity

theorem check_handle_arms_parity_succ (__k : Nat) (arms : (List KHandleArm)) :
    __kayo_fn_check_handle_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_handle_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_handle_arms_parity_fuel
  rw [check_handle_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_handle_arms_parity arms) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_handle_arms_parity_dispatch (__k : Nat) (arms : (List KHandleArm)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_handle_arms_parity arms) = tagOutcome kayo_check_match_arms_parityOut.ret_check_handle_arms_parity (__kayo_fn_check_handle_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_handle_arms_parity_raw_succ, check_handle_arms_parity_succ]

theorem check_handle_arms_parity_return_tag (__k : Nat) (arms : (List KHandleArm)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_handle_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_handle_arms_parity __v ∧ __kayo_fn_check_handle_arms_parity_fuel __k arms = .ok __v := by
  rw [check_handle_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_handle_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_handle_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) :
    KayoProg.eval (__kayo_req_check_handle_arms_parity (ε := ε) arms) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_handle_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_handle_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_handle_arms_parity_dispatch]
  cases __kayo_fn_check_handle_arms_parity_fuel __k arms <;> rfl

theorem check_handle_arms_parity_request_run (__k : Nat) (arms : (List KHandleArm)) :
    KayoProg.run (__kayo_req_check_handle_arms_parity (ε := Empty) arms) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_handle_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_handle_arms_parity_request_eval]
  cases __kayo_fn_check_handle_arms_parity_fuel __k arms <;> rfl


theorem check_field_inits_parity_zero (fs : (List KFieldInit)) :
    __kayo_fn_check_field_inits_parity_fuel 0 fs = .timeout := rfl

theorem check_field_inits_parity_raw_succ (__k : Nat) (fs : (List KFieldInit)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_field_inits_parity fs) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_field_inits_parity (KayoProg.run (__kayo_body_check_field_inits_parity fs) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_inits_parity fs) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_field_inits_parity

theorem check_field_inits_parity_succ (__k : Nat) (fs : (List KFieldInit)) :
    __kayo_fn_check_field_inits_parity_fuel (__k + 1) fs = KayoProg.run (__kayo_body_check_field_inits_parity fs) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_field_inits_parity_fuel
  rw [check_field_inits_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_inits_parity fs) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_field_inits_parity_dispatch (__k : Nat) (fs : (List KFieldInit)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_field_inits_parity fs) = tagOutcome kayo_check_match_arms_parityOut.ret_check_field_inits_parity (__kayo_fn_check_field_inits_parity_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_inits_parity_raw_succ, check_field_inits_parity_succ]

theorem check_field_inits_parity_return_tag (__k : Nat) (fs : (List KFieldInit)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_field_inits_parity fs) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_inits_parity __v ∧ __kayo_fn_check_field_inits_parity_fuel __k fs = .ok __v := by
  rw [check_field_inits_parity_dispatch] at __h
  cases __r : __kayo_fn_check_field_inits_parity_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_inits_parity_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) :
    KayoProg.eval (__kayo_req_check_field_inits_parity (ε := ε) fs) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_field_inits_parity_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_inits_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_inits_parity_dispatch]
  cases __kayo_fn_check_field_inits_parity_fuel __k fs <;> rfl

theorem check_field_inits_parity_request_run (__k : Nat) (fs : (List KFieldInit)) :
    KayoProg.run (__kayo_req_check_field_inits_parity (ε := Empty) fs) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_field_inits_parity_fuel __k fs := by
  unfold KayoProg.run
  rw [check_field_inits_parity_request_eval]
  cases __kayo_fn_check_field_inits_parity_fuel __k fs <;> rfl


theorem check_expr_list_parity_zero (es : (List KExpr)) :
    __kayo_fn_check_expr_list_parity_fuel 0 es = .timeout := rfl

theorem check_expr_list_parity_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_expr_list_parity es) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_expr_list_parity (KayoProg.run (__kayo_body_check_expr_list_parity es) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_expr_list_parity es) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_expr_list_parity

theorem check_expr_list_parity_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_check_expr_list_parity_fuel (__k + 1) es = KayoProg.run (__kayo_body_check_expr_list_parity es) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_expr_list_parity_fuel
  rw [check_expr_list_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_expr_list_parity es) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_expr_list_parity_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_expr_list_parity es) = tagOutcome kayo_check_match_arms_parityOut.ret_check_expr_list_parity (__kayo_fn_check_expr_list_parity_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_expr_list_parity_raw_succ, check_expr_list_parity_succ]

theorem check_expr_list_parity_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_expr_list_parity es) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_expr_list_parity __v ∧ __kayo_fn_check_expr_list_parity_fuel __k es = .ok __v := by
  rw [check_expr_list_parity_dispatch] at __h
  cases __r : __kayo_fn_check_expr_list_parity_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_expr_list_parity_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_check_expr_list_parity (ε := ε) es) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_expr_list_parity_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_expr_list_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_expr_list_parity_dispatch]
  cases __kayo_fn_check_expr_list_parity_fuel __k es <;> rfl

theorem check_expr_list_parity_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_check_expr_list_parity (ε := Empty) es) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_expr_list_parity_fuel __k es := by
  unfold KayoProg.run
  rw [check_expr_list_parity_request_eval]
  cases __kayo_fn_check_expr_list_parity_fuel __k es <;> rfl


theorem check_stmts_parity_zero (ss : (List KStmt)) :
    __kayo_fn_check_stmts_parity_fuel 0 ss = .timeout := rfl

theorem check_stmts_parity_raw_succ (__k : Nat) (ss : (List KStmt)) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_stmts_parity ss) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_stmts_parity (KayoProg.run (__kayo_body_check_stmts_parity ss) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_stmts_parity ss) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_stmts_parity

theorem check_stmts_parity_succ (__k : Nat) (ss : (List KStmt)) :
    __kayo_fn_check_stmts_parity_fuel (__k + 1) ss = KayoProg.run (__kayo_body_check_stmts_parity ss) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_stmts_parity_fuel
  rw [check_stmts_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_stmts_parity ss) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_stmts_parity_dispatch (__k : Nat) (ss : (List KStmt)) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_stmts_parity ss) = tagOutcome kayo_check_match_arms_parityOut.ret_check_stmts_parity (__kayo_fn_check_stmts_parity_fuel __k ss) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_stmts_parity_raw_succ, check_stmts_parity_succ]

theorem check_stmts_parity_return_tag (__k : Nat) (ss : (List KStmt)) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_stmts_parity ss) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_stmts_parity __v ∧ __kayo_fn_check_stmts_parity_fuel __k ss = .ok __v := by
  rw [check_stmts_parity_dispatch] at __h
  cases __r : __kayo_fn_check_stmts_parity_fuel __k ss <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_stmts_parity_request_eval {ε : Type} (__k : Nat) (ss : (List KStmt)) :
    KayoProg.eval (__kayo_req_check_stmts_parity (ε := ε) ss) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_stmts_parity_fuel __k ss with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_stmts_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_stmts_parity_dispatch]
  cases __kayo_fn_check_stmts_parity_fuel __k ss <;> rfl

theorem check_stmts_parity_request_run (__k : Nat) (ss : (List KStmt)) :
    KayoProg.run (__kayo_req_check_stmts_parity (ε := Empty) ss) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_stmts_parity_fuel __k ss := by
  unfold KayoProg.run
  rw [check_stmts_parity_request_eval]
  cases __kayo_fn_check_stmts_parity_fuel __k ss <;> rfl


theorem check_block_parity_zero (b : KBlock) :
    __kayo_fn_check_block_parity_fuel 0 b = .timeout := rfl

theorem check_block_parity_raw_succ (__k : Nat) (b : KBlock) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_block_parity b) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_block_parity (KayoProg.run (__kayo_body_check_block_parity b) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_parity b) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_block_parity

theorem check_block_parity_succ (__k : Nat) (b : KBlock) :
    __kayo_fn_check_block_parity_fuel (__k + 1) b = KayoProg.run (__kayo_body_check_block_parity b) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_block_parity_fuel
  rw [check_block_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_parity b) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_block_parity_dispatch (__k : Nat) (b : KBlock) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_block_parity b) = tagOutcome kayo_check_match_arms_parityOut.ret_check_block_parity (__kayo_fn_check_block_parity_fuel __k b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_parity_raw_succ, check_block_parity_succ]

theorem check_block_parity_return_tag (__k : Nat) (b : KBlock) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_block_parity b) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_block_parity __v ∧ __kayo_fn_check_block_parity_fuel __k b = .ok __v := by
  rw [check_block_parity_dispatch] at __h
  cases __r : __kayo_fn_check_block_parity_fuel __k b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_parity_request_eval {ε : Type} (__k : Nat) (b : KBlock) :
    KayoProg.eval (__kayo_req_check_block_parity (ε := ε) b) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_block_parity_fuel __k b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_parity_dispatch]
  cases __kayo_fn_check_block_parity_fuel __k b <;> rfl

theorem check_block_parity_request_run (__k : Nat) (b : KBlock) :
    KayoProg.run (__kayo_req_check_block_parity (ε := Empty) b) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_block_parity_fuel __k b := by
  unfold KayoProg.run
  rw [check_block_parity_request_eval]
  cases __kayo_fn_check_block_parity_fuel __k b <;> rfl


theorem check_expr_parity_zero (e : KExpr) :
    __kayo_fn_check_expr_parity_fuel 0 e = .timeout := rfl

theorem check_expr_parity_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_check_match_arms_parity_step (__k + 1) (.call_check_expr_parity e) =
      tagOutcome kayo_check_match_arms_parityOut.ret_check_expr_parity (KayoProg.run (__kayo_body_check_expr_parity e) (runFuel kayo_check_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_expr_parity e) (runFuel kayo_check_match_arms_parity_step __k) kayo_check_match_arms_parityOut.ret_check_expr_parity

theorem check_expr_parity_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_check_expr_parity_fuel (__k + 1) e = KayoProg.run (__kayo_body_check_expr_parity e) (runFuel kayo_check_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_expr_parity_fuel
  rw [check_expr_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_expr_parity e) (runFuel kayo_check_match_arms_parity_step __k) <;> rfl

theorem check_expr_parity_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_check_match_arms_parity_step __k (.call_check_expr_parity e) = tagOutcome kayo_check_match_arms_parityOut.ret_check_expr_parity (__kayo_fn_check_expr_parity_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_expr_parity_raw_succ, check_expr_parity_succ]

theorem check_expr_parity_return_tag (__k : Nat) (e : KExpr) (__out : kayo_check_match_arms_parityOut)
    (__h : runFuel kayo_check_match_arms_parity_step __k (.call_check_expr_parity e) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_expr_parity __v ∧ __kayo_fn_check_expr_parity_fuel __k e = .ok __v := by
  rw [check_expr_parity_dispatch] at __h
  cases __r : __kayo_fn_check_expr_parity_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_expr_parity_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_check_expr_parity (ε := ε) e) (runFuel kayo_check_match_arms_parity_step __k) =
      match __kayo_fn_check_expr_parity_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_expr_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_expr_parity_dispatch]
  cases __kayo_fn_check_expr_parity_fuel __k e <;> rfl

theorem check_expr_parity_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_check_expr_parity (ε := Empty) e) (runFuel kayo_check_match_arms_parity_step __k) = __kayo_fn_check_expr_parity_fuel __k e := by
  unfold KayoProg.run
  rw [check_expr_parity_request_eval]
  cases __kayo_fn_check_expr_parity_fuel __k e <;> rfl


end KayoSpec

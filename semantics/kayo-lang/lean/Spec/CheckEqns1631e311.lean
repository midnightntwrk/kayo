module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_block_pipes_zero (b : KBlock) :
    __kayo_fn_desugar_block_pipes_fuel 0 b = .timeout := rfl

theorem desugar_block_pipes_raw_succ (__k : Nat) (b : KBlock) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_block_pipes b) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_block_pipes (KayoProg.run (__kayo_body_desugar_block_pipes b) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_block_pipes b) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_block_pipes

theorem desugar_block_pipes_succ (__k : Nat) (b : KBlock) :
    __kayo_fn_desugar_block_pipes_fuel (__k + 1) b = KayoProg.run (__kayo_body_desugar_block_pipes b) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_block_pipes_fuel
  rw [desugar_block_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_block_pipes b) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_block_pipes_dispatch (__k : Nat) (b : KBlock) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_block_pipes b) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_block_pipes (__kayo_fn_desugar_block_pipes_fuel __k b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_block_pipes_raw_succ, desugar_block_pipes_succ]

theorem desugar_block_pipes_return_tag (__k : Nat) (b : KBlock) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_block_pipes b) = .ok __out) :
    ∃ __v : (Except String KBlock), __out = .ret_desugar_block_pipes __v ∧ __kayo_fn_desugar_block_pipes_fuel __k b = .ok __v := by
  rw [desugar_block_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_block_pipes_fuel __k b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_block_pipes_request_eval {ε : Type} (__k : Nat) (b : KBlock) :
    KayoProg.eval (__kayo_req_desugar_block_pipes (ε := ε) b) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_block_pipes_fuel __k b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_block_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_block_pipes_dispatch]
  cases __kayo_fn_desugar_block_pipes_fuel __k b <;> rfl

theorem desugar_block_pipes_request_run (__k : Nat) (b : KBlock) :
    KayoProg.run (__kayo_req_desugar_block_pipes (ε := Empty) b) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_block_pipes_fuel __k b := by
  unfold KayoProg.run
  rw [desugar_block_pipes_request_eval]
  cases __kayo_fn_desugar_block_pipes_fuel __k b <;> rfl


theorem desugar_expr_list_pipes_zero (es : (List KExpr)) :
    __kayo_fn_desugar_expr_list_pipes_fuel 0 es = .timeout := rfl

theorem desugar_expr_list_pipes_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_expr_list_pipes es) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes (KayoProg.run (__kayo_body_desugar_expr_list_pipes es) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_expr_list_pipes es) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes

theorem desugar_expr_list_pipes_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_desugar_expr_list_pipes_fuel (__k + 1) es = KayoProg.run (__kayo_body_desugar_expr_list_pipes es) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_expr_list_pipes_fuel
  rw [desugar_expr_list_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_expr_list_pipes es) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_expr_list_pipes_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_list_pipes es) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes (__kayo_fn_desugar_expr_list_pipes_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_expr_list_pipes_raw_succ, desugar_expr_list_pipes_succ]

theorem desugar_expr_list_pipes_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_list_pipes es) = .ok __out) :
    ∃ __v : (Except String (List KExpr)), __out = .ret_desugar_expr_list_pipes __v ∧ __kayo_fn_desugar_expr_list_pipes_fuel __k es = .ok __v := by
  rw [desugar_expr_list_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_expr_list_pipes_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_expr_list_pipes_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_desugar_expr_list_pipes (ε := ε) es) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_expr_list_pipes_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_expr_list_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_expr_list_pipes_dispatch]
  cases __kayo_fn_desugar_expr_list_pipes_fuel __k es <;> rfl

theorem desugar_expr_list_pipes_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_desugar_expr_list_pipes (ε := Empty) es) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_expr_list_pipes_fuel __k es := by
  unfold KayoProg.run
  rw [desugar_expr_list_pipes_request_eval]
  cases __kayo_fn_desugar_expr_list_pipes_fuel __k es <;> rfl


theorem desugar_expr_pipes_zero (e : KExpr) :
    __kayo_fn_desugar_expr_pipes_fuel 0 e = .timeout := rfl

theorem desugar_expr_pipes_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_expr_pipes e) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_pipes (KayoProg.run (__kayo_body_desugar_expr_pipes e) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_expr_pipes e) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_expr_pipes

theorem desugar_expr_pipes_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_desugar_expr_pipes_fuel (__k + 1) e = KayoProg.run (__kayo_body_desugar_expr_pipes e) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_expr_pipes_fuel
  rw [desugar_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_expr_pipes e) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_expr_pipes_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_pipes e) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_pipes (__kayo_fn_desugar_expr_pipes_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_expr_pipes_raw_succ, desugar_expr_pipes_succ]

theorem desugar_expr_pipes_return_tag (__k : Nat) (e : KExpr) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_pipes e) = .ok __out) :
    ∃ __v : (Except String KExpr), __out = .ret_desugar_expr_pipes __v ∧ __kayo_fn_desugar_expr_pipes_fuel __k e = .ok __v := by
  rw [desugar_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_expr_pipes_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_expr_pipes_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_desugar_expr_pipes (ε := ε) e) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_expr_pipes_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_expr_pipes_dispatch]
  cases __kayo_fn_desugar_expr_pipes_fuel __k e <;> rfl

theorem desugar_expr_pipes_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_desugar_expr_pipes (ε := Empty) e) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_expr_pipes_fuel __k e := by
  unfold KayoProg.run
  rw [desugar_expr_pipes_request_eval]
  cases __kayo_fn_desugar_expr_pipes_fuel __k e <;> rfl


theorem desugar_field_inits_pipes_zero (fs : (List KFieldInit)) :
    __kayo_fn_desugar_field_inits_pipes_fuel 0 fs = .timeout := rfl

theorem desugar_field_inits_pipes_raw_succ (__k : Nat) (fs : (List KFieldInit)) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_field_inits_pipes fs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes (KayoProg.run (__kayo_body_desugar_field_inits_pipes fs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_field_inits_pipes fs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes

theorem desugar_field_inits_pipes_succ (__k : Nat) (fs : (List KFieldInit)) :
    __kayo_fn_desugar_field_inits_pipes_fuel (__k + 1) fs = KayoProg.run (__kayo_body_desugar_field_inits_pipes fs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_field_inits_pipes_fuel
  rw [desugar_field_inits_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_field_inits_pipes fs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_field_inits_pipes_dispatch (__k : Nat) (fs : (List KFieldInit)) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_field_inits_pipes fs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes (__kayo_fn_desugar_field_inits_pipes_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_field_inits_pipes_raw_succ, desugar_field_inits_pipes_succ]

theorem desugar_field_inits_pipes_return_tag (__k : Nat) (fs : (List KFieldInit)) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_field_inits_pipes fs) = .ok __out) :
    ∃ __v : (Except String (List KFieldInit)), __out = .ret_desugar_field_inits_pipes __v ∧ __kayo_fn_desugar_field_inits_pipes_fuel __k fs = .ok __v := by
  rw [desugar_field_inits_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_field_inits_pipes_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_field_inits_pipes_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) :
    KayoProg.eval (__kayo_req_desugar_field_inits_pipes (ε := ε) fs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_field_inits_pipes_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_field_inits_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_field_inits_pipes_dispatch]
  cases __kayo_fn_desugar_field_inits_pipes_fuel __k fs <;> rfl

theorem desugar_field_inits_pipes_request_run (__k : Nat) (fs : (List KFieldInit)) :
    KayoProg.run (__kayo_req_desugar_field_inits_pipes (ε := Empty) fs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_field_inits_pipes_fuel __k fs := by
  unfold KayoProg.run
  rw [desugar_field_inits_pipes_request_eval]
  cases __kayo_fn_desugar_field_inits_pipes_fuel __k fs <;> rfl


theorem desugar_handle_arms_pipes_zero (arms : (List KHandleArm)) :
    __kayo_fn_desugar_handle_arms_pipes_fuel 0 arms = .timeout := rfl

theorem desugar_handle_arms_pipes_raw_succ (__k : Nat) (arms : (List KHandleArm)) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_handle_arms_pipes arms) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes (KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_handle_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes

theorem desugar_handle_arms_pipes_succ (__k : Nat) (arms : (List KHandleArm)) :
    __kayo_fn_desugar_handle_arms_pipes_fuel (__k + 1) arms = KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_handle_arms_pipes_fuel
  rw [desugar_handle_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_handle_arms_pipes_dispatch (__k : Nat) (arms : (List KHandleArm)) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_handle_arms_pipes arms) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes (__kayo_fn_desugar_handle_arms_pipes_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_handle_arms_pipes_raw_succ, desugar_handle_arms_pipes_succ]

theorem desugar_handle_arms_pipes_return_tag (__k : Nat) (arms : (List KHandleArm)) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_handle_arms_pipes arms) = .ok __out) :
    ∃ __v : (Except String (List KHandleArm)), __out = .ret_desugar_handle_arms_pipes __v ∧ __kayo_fn_desugar_handle_arms_pipes_fuel __k arms = .ok __v := by
  rw [desugar_handle_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_handle_arms_pipes_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_handle_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) :
    KayoProg.eval (__kayo_req_desugar_handle_arms_pipes (ε := ε) arms) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_handle_arms_pipes_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_handle_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_handle_arms_pipes_dispatch]
  cases __kayo_fn_desugar_handle_arms_pipes_fuel __k arms <;> rfl

theorem desugar_handle_arms_pipes_request_run (__k : Nat) (arms : (List KHandleArm)) :
    KayoProg.run (__kayo_req_desugar_handle_arms_pipes (ε := Empty) arms) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_handle_arms_pipes_fuel __k arms := by
  unfold KayoProg.run
  rw [desugar_handle_arms_pipes_request_eval]
  cases __kayo_fn_desugar_handle_arms_pipes_fuel __k arms <;> rfl


theorem desugar_list_elems_pipes_zero (es : (List KListElem)) :
    __kayo_fn_desugar_list_elems_pipes_fuel 0 es = .timeout := rfl

theorem desugar_list_elems_pipes_raw_succ (__k : Nat) (es : (List KListElem)) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_list_elems_pipes es) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes (KayoProg.run (__kayo_body_desugar_list_elems_pipes es) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_list_elems_pipes es) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes

theorem desugar_list_elems_pipes_succ (__k : Nat) (es : (List KListElem)) :
    __kayo_fn_desugar_list_elems_pipes_fuel (__k + 1) es = KayoProg.run (__kayo_body_desugar_list_elems_pipes es) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_list_elems_pipes_fuel
  rw [desugar_list_elems_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_list_elems_pipes es) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_list_elems_pipes_dispatch (__k : Nat) (es : (List KListElem)) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_list_elems_pipes es) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes (__kayo_fn_desugar_list_elems_pipes_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_list_elems_pipes_raw_succ, desugar_list_elems_pipes_succ]

theorem desugar_list_elems_pipes_return_tag (__k : Nat) (es : (List KListElem)) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_list_elems_pipes es) = .ok __out) :
    ∃ __v : (Except String (List KListElem)), __out = .ret_desugar_list_elems_pipes __v ∧ __kayo_fn_desugar_list_elems_pipes_fuel __k es = .ok __v := by
  rw [desugar_list_elems_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_list_elems_pipes_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_list_elems_pipes_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) :
    KayoProg.eval (__kayo_req_desugar_list_elems_pipes (ε := ε) es) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_list_elems_pipes_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_list_elems_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_list_elems_pipes_dispatch]
  cases __kayo_fn_desugar_list_elems_pipes_fuel __k es <;> rfl

theorem desugar_list_elems_pipes_request_run (__k : Nat) (es : (List KListElem)) :
    KayoProg.run (__kayo_req_desugar_list_elems_pipes (ε := Empty) es) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_list_elems_pipes_fuel __k es := by
  unfold KayoProg.run
  rw [desugar_list_elems_pipes_request_eval]
  cases __kayo_fn_desugar_list_elems_pipes_fuel __k es <;> rfl


theorem desugar_match_arms_pipes_zero (arms : (List KMatchArm)) :
    __kayo_fn_desugar_match_arms_pipes_fuel 0 arms = .timeout := rfl

theorem desugar_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KMatchArm)) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_match_arms_pipes arms) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes (KayoProg.run (__kayo_body_desugar_match_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_match_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes

theorem desugar_match_arms_pipes_succ (__k : Nat) (arms : (List KMatchArm)) :
    __kayo_fn_desugar_match_arms_pipes_fuel (__k + 1) arms = KayoProg.run (__kayo_body_desugar_match_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_match_arms_pipes_fuel
  rw [desugar_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_match_arms_pipes arms) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_match_arms_pipes_dispatch (__k : Nat) (arms : (List KMatchArm)) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_match_arms_pipes arms) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes (__kayo_fn_desugar_match_arms_pipes_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_match_arms_pipes_raw_succ, desugar_match_arms_pipes_succ]

theorem desugar_match_arms_pipes_return_tag (__k : Nat) (arms : (List KMatchArm)) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_match_arms_pipes arms) = .ok __out) :
    ∃ __v : (Except String (List KMatchArm)), __out = .ret_desugar_match_arms_pipes __v ∧ __kayo_fn_desugar_match_arms_pipes_fuel __k arms = .ok __v := by
  rw [desugar_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_match_arms_pipes_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) :
    KayoProg.eval (__kayo_req_desugar_match_arms_pipes (ε := ε) arms) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_match_arms_pipes_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_match_arms_pipes_fuel __k arms <;> rfl

theorem desugar_match_arms_pipes_request_run (__k : Nat) (arms : (List KMatchArm)) :
    KayoProg.run (__kayo_req_desugar_match_arms_pipes (ε := Empty) arms) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_match_arms_pipes_fuel __k arms := by
  unfold KayoProg.run
  rw [desugar_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_match_arms_pipes_fuel __k arms <;> rfl


theorem desugar_pipe_target_zero (lhs : KExpr) (rhs : KExpr) :
    __kayo_fn_desugar_pipe_target_fuel 0 lhs rhs = .timeout := rfl

theorem desugar_pipe_target_raw_succ (__k : Nat) (lhs : KExpr) (rhs : KExpr) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_pipe_target lhs rhs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_pipe_target (KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_pipe_target lhs rhs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_pipe_target

theorem desugar_pipe_target_succ (__k : Nat) (lhs : KExpr) (rhs : KExpr) :
    __kayo_fn_desugar_pipe_target_fuel (__k + 1) lhs rhs = KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_pipe_target_fuel
  rw [desugar_pipe_target_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_pipe_target_dispatch (__k : Nat) (lhs : KExpr) (rhs : KExpr) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_pipe_target lhs rhs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_pipe_target (__kayo_fn_desugar_pipe_target_fuel __k lhs rhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_pipe_target_raw_succ, desugar_pipe_target_succ]

theorem desugar_pipe_target_return_tag (__k : Nat) (lhs : KExpr) (rhs : KExpr) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_pipe_target lhs rhs) = .ok __out) :
    ∃ __v : (Except String KExpr), __out = .ret_desugar_pipe_target __v ∧ __kayo_fn_desugar_pipe_target_fuel __k lhs rhs = .ok __v := by
  rw [desugar_pipe_target_dispatch] at __h
  cases __r : __kayo_fn_desugar_pipe_target_fuel __k lhs rhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_pipe_target_request_eval {ε : Type} (__k : Nat) (lhs : KExpr) (rhs : KExpr) :
    KayoProg.eval (__kayo_req_desugar_pipe_target (ε := ε) lhs rhs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_pipe_target_fuel __k lhs rhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_pipe_target KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_pipe_target_dispatch]
  cases __kayo_fn_desugar_pipe_target_fuel __k lhs rhs <;> rfl

theorem desugar_pipe_target_request_run (__k : Nat) (lhs : KExpr) (rhs : KExpr) :
    KayoProg.run (__kayo_req_desugar_pipe_target (ε := Empty) lhs rhs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_pipe_target_fuel __k lhs rhs := by
  unfold KayoProg.run
  rw [desugar_pipe_target_request_eval]
  cases __kayo_fn_desugar_pipe_target_fuel __k lhs rhs <;> rfl


end KayoSpec

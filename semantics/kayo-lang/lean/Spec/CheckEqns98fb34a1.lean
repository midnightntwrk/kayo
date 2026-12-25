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

theorem desugar_block_pipes_zero (b : KBlock) (cs : NatScope) :
    __kayo_fn_desugar_block_pipes_fuel 0 b cs = .timeout := rfl

theorem desugar_block_pipes_raw_succ (__k : Nat) (b : KBlock) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_block_pipes b cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_block_pipes (KayoProg.run (__kayo_body_desugar_block_pipes b cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_block_pipes b cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_block_pipes

theorem desugar_block_pipes_succ (__k : Nat) (b : KBlock) (cs : NatScope) :
    __kayo_fn_desugar_block_pipes_fuel (__k + 1) b cs = KayoProg.run (__kayo_body_desugar_block_pipes b cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_block_pipes_fuel
  rw [desugar_block_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_block_pipes b cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_block_pipes_dispatch (__k : Nat) (b : KBlock) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_block_pipes b cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_block_pipes (__kayo_fn_desugar_block_pipes_fuel __k b cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_block_pipes_raw_succ, desugar_block_pipes_succ]

theorem desugar_block_pipes_return_tag (__k : Nat) (b : KBlock) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_block_pipes b cs) = .ok __out) :
    ∃ __v : (Except String KBlock), __out = .ret_desugar_block_pipes __v ∧ __kayo_fn_desugar_block_pipes_fuel __k b cs = .ok __v := by
  rw [desugar_block_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_block_pipes_fuel __k b cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_block_pipes_request_eval {ε : Type} (__k : Nat) (b : KBlock) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_block_pipes (ε := ε) b cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_block_pipes_fuel __k b cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_block_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_block_pipes_dispatch]
  cases __kayo_fn_desugar_block_pipes_fuel __k b cs <;> rfl

theorem desugar_block_pipes_request_run (__k : Nat) (b : KBlock) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_block_pipes (ε := Empty) b cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_block_pipes_fuel __k b cs := by
  unfold KayoProg.run
  rw [desugar_block_pipes_request_eval]
  cases __kayo_fn_desugar_block_pipes_fuel __k b cs <;> rfl


theorem desugar_expr_list_pipes_zero (es : (List KExpr)) (cs : NatScope) :
    __kayo_fn_desugar_expr_list_pipes_fuel 0 es cs = .timeout := rfl

theorem desugar_expr_list_pipes_raw_succ (__k : Nat) (es : (List KExpr)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_expr_list_pipes es cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes (KayoProg.run (__kayo_body_desugar_expr_list_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_expr_list_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes

theorem desugar_expr_list_pipes_succ (__k : Nat) (es : (List KExpr)) (cs : NatScope) :
    __kayo_fn_desugar_expr_list_pipes_fuel (__k + 1) es cs = KayoProg.run (__kayo_body_desugar_expr_list_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_expr_list_pipes_fuel
  rw [desugar_expr_list_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_expr_list_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_expr_list_pipes_dispatch (__k : Nat) (es : (List KExpr)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_list_pipes es cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_list_pipes (__kayo_fn_desugar_expr_list_pipes_fuel __k es cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_expr_list_pipes_raw_succ, desugar_expr_list_pipes_succ]

theorem desugar_expr_list_pipes_return_tag (__k : Nat) (es : (List KExpr)) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_list_pipes es cs) = .ok __out) :
    ∃ __v : (Except String (List KExpr)), __out = .ret_desugar_expr_list_pipes __v ∧ __kayo_fn_desugar_expr_list_pipes_fuel __k es cs = .ok __v := by
  rw [desugar_expr_list_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_expr_list_pipes_fuel __k es cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_expr_list_pipes_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_expr_list_pipes (ε := ε) es cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_expr_list_pipes_fuel __k es cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_expr_list_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_expr_list_pipes_dispatch]
  cases __kayo_fn_desugar_expr_list_pipes_fuel __k es cs <;> rfl

theorem desugar_expr_list_pipes_request_run (__k : Nat) (es : (List KExpr)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_expr_list_pipes (ε := Empty) es cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_expr_list_pipes_fuel __k es cs := by
  unfold KayoProg.run
  rw [desugar_expr_list_pipes_request_eval]
  cases __kayo_fn_desugar_expr_list_pipes_fuel __k es cs <;> rfl


theorem desugar_expr_pipes_zero (e : KExpr) (cs : NatScope) :
    __kayo_fn_desugar_expr_pipes_fuel 0 e cs = .timeout := rfl

theorem desugar_expr_pipes_raw_succ (__k : Nat) (e : KExpr) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_expr_pipes e cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_pipes (KayoProg.run (__kayo_body_desugar_expr_pipes e cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_expr_pipes e cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_expr_pipes

theorem desugar_expr_pipes_succ (__k : Nat) (e : KExpr) (cs : NatScope) :
    __kayo_fn_desugar_expr_pipes_fuel (__k + 1) e cs = KayoProg.run (__kayo_body_desugar_expr_pipes e cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_expr_pipes_fuel
  rw [desugar_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_expr_pipes e cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_expr_pipes_dispatch (__k : Nat) (e : KExpr) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_pipes e cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_expr_pipes (__kayo_fn_desugar_expr_pipes_fuel __k e cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_expr_pipes_raw_succ, desugar_expr_pipes_succ]

theorem desugar_expr_pipes_return_tag (__k : Nat) (e : KExpr) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_expr_pipes e cs) = .ok __out) :
    ∃ __v : (Except String KExpr), __out = .ret_desugar_expr_pipes __v ∧ __kayo_fn_desugar_expr_pipes_fuel __k e cs = .ok __v := by
  rw [desugar_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_expr_pipes_fuel __k e cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_expr_pipes_request_eval {ε : Type} (__k : Nat) (e : KExpr) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_expr_pipes (ε := ε) e cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_expr_pipes_fuel __k e cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_expr_pipes_dispatch]
  cases __kayo_fn_desugar_expr_pipes_fuel __k e cs <;> rfl

theorem desugar_expr_pipes_request_run (__k : Nat) (e : KExpr) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_expr_pipes (ε := Empty) e cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_expr_pipes_fuel __k e cs := by
  unfold KayoProg.run
  rw [desugar_expr_pipes_request_eval]
  cases __kayo_fn_desugar_expr_pipes_fuel __k e cs <;> rfl


theorem desugar_field_inits_pipes_zero (fs : (List KFieldInit)) (cs : NatScope) :
    __kayo_fn_desugar_field_inits_pipes_fuel 0 fs cs = .timeout := rfl

theorem desugar_field_inits_pipes_raw_succ (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_field_inits_pipes fs cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes (KayoProg.run (__kayo_body_desugar_field_inits_pipes fs cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_field_inits_pipes fs cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes

theorem desugar_field_inits_pipes_succ (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) :
    __kayo_fn_desugar_field_inits_pipes_fuel (__k + 1) fs cs = KayoProg.run (__kayo_body_desugar_field_inits_pipes fs cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_field_inits_pipes_fuel
  rw [desugar_field_inits_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_field_inits_pipes fs cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_field_inits_pipes_dispatch (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_field_inits_pipes fs cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_field_inits_pipes (__kayo_fn_desugar_field_inits_pipes_fuel __k fs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_field_inits_pipes_raw_succ, desugar_field_inits_pipes_succ]

theorem desugar_field_inits_pipes_return_tag (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_field_inits_pipes fs cs) = .ok __out) :
    ∃ __v : (Except String (List KFieldInit)), __out = .ret_desugar_field_inits_pipes __v ∧ __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs = .ok __v := by
  rw [desugar_field_inits_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_field_inits_pipes_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_field_inits_pipes (ε := ε) fs cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_field_inits_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_field_inits_pipes_dispatch]
  cases __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs <;> rfl

theorem desugar_field_inits_pipes_request_run (__k : Nat) (fs : (List KFieldInit)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_field_inits_pipes (ε := Empty) fs cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs := by
  unfold KayoProg.run
  rw [desugar_field_inits_pipes_request_eval]
  cases __kayo_fn_desugar_field_inits_pipes_fuel __k fs cs <;> rfl


theorem desugar_handle_arms_pipes_zero (arms : (List KHandleArm)) (cs : NatScope) :
    __kayo_fn_desugar_handle_arms_pipes_fuel 0 arms cs = .timeout := rfl

theorem desugar_handle_arms_pipes_raw_succ (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_handle_arms_pipes arms cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes (KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_handle_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes

theorem desugar_handle_arms_pipes_succ (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) :
    __kayo_fn_desugar_handle_arms_pipes_fuel (__k + 1) arms cs = KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_handle_arms_pipes_fuel
  rw [desugar_handle_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_handle_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_handle_arms_pipes_dispatch (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_handle_arms_pipes arms cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_handle_arms_pipes (__kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_handle_arms_pipes_raw_succ, desugar_handle_arms_pipes_succ]

theorem desugar_handle_arms_pipes_return_tag (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_handle_arms_pipes arms cs) = .ok __out) :
    ∃ __v : (Except String (List KHandleArm)), __out = .ret_desugar_handle_arms_pipes __v ∧ __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs = .ok __v := by
  rw [desugar_handle_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_handle_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_handle_arms_pipes (ε := ε) arms cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_handle_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_handle_arms_pipes_dispatch]
  cases __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs <;> rfl

theorem desugar_handle_arms_pipes_request_run (__k : Nat) (arms : (List KHandleArm)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_handle_arms_pipes (ε := Empty) arms cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs := by
  unfold KayoProg.run
  rw [desugar_handle_arms_pipes_request_eval]
  cases __kayo_fn_desugar_handle_arms_pipes_fuel __k arms cs <;> rfl


theorem desugar_list_elems_pipes_zero (es : (List KListElem)) (cs : NatScope) :
    __kayo_fn_desugar_list_elems_pipes_fuel 0 es cs = .timeout := rfl

theorem desugar_list_elems_pipes_raw_succ (__k : Nat) (es : (List KListElem)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_list_elems_pipes es cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes (KayoProg.run (__kayo_body_desugar_list_elems_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_list_elems_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes

theorem desugar_list_elems_pipes_succ (__k : Nat) (es : (List KListElem)) (cs : NatScope) :
    __kayo_fn_desugar_list_elems_pipes_fuel (__k + 1) es cs = KayoProg.run (__kayo_body_desugar_list_elems_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_list_elems_pipes_fuel
  rw [desugar_list_elems_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_list_elems_pipes es cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_list_elems_pipes_dispatch (__k : Nat) (es : (List KListElem)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_list_elems_pipes es cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_list_elems_pipes (__kayo_fn_desugar_list_elems_pipes_fuel __k es cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_list_elems_pipes_raw_succ, desugar_list_elems_pipes_succ]

theorem desugar_list_elems_pipes_return_tag (__k : Nat) (es : (List KListElem)) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_list_elems_pipes es cs) = .ok __out) :
    ∃ __v : (Except String (List KListElem)), __out = .ret_desugar_list_elems_pipes __v ∧ __kayo_fn_desugar_list_elems_pipes_fuel __k es cs = .ok __v := by
  rw [desugar_list_elems_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_list_elems_pipes_fuel __k es cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_list_elems_pipes_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_list_elems_pipes (ε := ε) es cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_list_elems_pipes_fuel __k es cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_list_elems_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_list_elems_pipes_dispatch]
  cases __kayo_fn_desugar_list_elems_pipes_fuel __k es cs <;> rfl

theorem desugar_list_elems_pipes_request_run (__k : Nat) (es : (List KListElem)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_list_elems_pipes (ε := Empty) es cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_list_elems_pipes_fuel __k es cs := by
  unfold KayoProg.run
  rw [desugar_list_elems_pipes_request_eval]
  cases __kayo_fn_desugar_list_elems_pipes_fuel __k es cs <;> rfl


theorem desugar_match_arms_pipes_zero (arms : (List KMatchArm)) (cs : NatScope) :
    __kayo_fn_desugar_match_arms_pipes_fuel 0 arms cs = .timeout := rfl

theorem desugar_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_match_arms_pipes arms cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes (KayoProg.run (__kayo_body_desugar_match_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_match_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes

theorem desugar_match_arms_pipes_succ (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) :
    __kayo_fn_desugar_match_arms_pipes_fuel (__k + 1) arms cs = KayoProg.run (__kayo_body_desugar_match_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_match_arms_pipes_fuel
  rw [desugar_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_match_arms_pipes arms cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_match_arms_pipes_dispatch (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_match_arms_pipes arms cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_match_arms_pipes (__kayo_fn_desugar_match_arms_pipes_fuel __k arms cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_match_arms_pipes_raw_succ, desugar_match_arms_pipes_succ]

theorem desugar_match_arms_pipes_return_tag (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_match_arms_pipes arms cs) = .ok __out) :
    ∃ __v : (Except String (List KMatchArm)), __out = .ret_desugar_match_arms_pipes __v ∧ __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs = .ok __v := by
  rw [desugar_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_match_arms_pipes (ε := ε) arms cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs <;> rfl

theorem desugar_match_arms_pipes_request_run (__k : Nat) (arms : (List KMatchArm)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_match_arms_pipes (ε := Empty) arms cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs := by
  unfold KayoProg.run
  rw [desugar_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_match_arms_pipes_fuel __k arms cs <;> rfl


theorem desugar_pipe_target_zero (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    __kayo_fn_desugar_pipe_target_fuel 0 lhs rhs cs = .timeout := rfl

theorem desugar_pipe_target_raw_succ (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step (__k + 1) (.call_desugar_pipe_target lhs rhs cs) =
      tagOutcome kayo_desugar_block_pipesOut.ret_desugar_pipe_target (KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_pipe_target lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k) kayo_desugar_block_pipesOut.ret_desugar_pipe_target

theorem desugar_pipe_target_succ (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    __kayo_fn_desugar_pipe_target_fuel (__k + 1) lhs rhs cs = KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k) := by
  unfold __kayo_fn_desugar_pipe_target_fuel
  rw [desugar_pipe_target_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_pipe_target lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k) <;> rfl

theorem desugar_pipe_target_dispatch (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    runFuel kayo_desugar_block_pipes_step __k (.call_desugar_pipe_target lhs rhs cs) = tagOutcome kayo_desugar_block_pipesOut.ret_desugar_pipe_target (__kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_pipe_target_raw_succ, desugar_pipe_target_succ]

theorem desugar_pipe_target_return_tag (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) (__out : kayo_desugar_block_pipesOut)
    (__h : runFuel kayo_desugar_block_pipes_step __k (.call_desugar_pipe_target lhs rhs cs) = .ok __out) :
    ∃ __v : (Except String KExpr), __out = .ret_desugar_pipe_target __v ∧ __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs = .ok __v := by
  rw [desugar_pipe_target_dispatch] at __h
  cases __r : __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_pipe_target_request_eval {ε : Type} (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_pipe_target (ε := ε) lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k) =
      match __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_pipe_target KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_pipe_target_dispatch]
  cases __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs <;> rfl

theorem desugar_pipe_target_request_run (__k : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_pipe_target (ε := Empty) lhs rhs cs) (runFuel kayo_desugar_block_pipes_step __k) = __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs := by
  unfold KayoProg.run
  rw [desugar_pipe_target_request_eval]
  cases __kayo_fn_desugar_pipe_target_fuel __k lhs rhs cs <;> rfl


end KayoSpec

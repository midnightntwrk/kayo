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

theorem const_eval_order_zero (items : (List KTopItem)) :
    __kayo_fn_const_eval_order_fuel 0 items = .timeout := rfl

theorem const_eval_order_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_const_eval_order_step (__k + 1) (.call_const_eval_order items) =
      tagOutcome kayo_const_eval_orderOut.ret_const_eval_order (KayoProg.run (__kayo_body_const_eval_order items) (runFuel kayo_const_eval_order_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_const_eval_order items) (runFuel kayo_const_eval_order_step __k) kayo_const_eval_orderOut.ret_const_eval_order

theorem const_eval_order_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_const_eval_order_fuel (__k + 1) items = KayoProg.run (__kayo_body_const_eval_order items) (runFuel kayo_const_eval_order_step __k) := by
  unfold __kayo_fn_const_eval_order_fuel
  rw [const_eval_order_raw_succ]
  cases KayoProg.run (__kayo_body_const_eval_order items) (runFuel kayo_const_eval_order_step __k) <;> rfl

theorem const_eval_order_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_const_eval_order_step __k (.call_const_eval_order items) = tagOutcome kayo_const_eval_orderOut.ret_const_eval_order (__kayo_fn_const_eval_order_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [const_eval_order_raw_succ, const_eval_order_succ]

theorem const_eval_order_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_const_eval_orderOut)
    (__h : runFuel kayo_const_eval_order_step __k (.call_const_eval_order items) = .ok __out) :
    ∃ __v : (Except String (List KTopItem)), __out = .ret_const_eval_order __v ∧ __kayo_fn_const_eval_order_fuel __k items = .ok __v := by
  rw [const_eval_order_dispatch] at __h
  cases __r : __kayo_fn_const_eval_order_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem const_eval_order_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_const_eval_order (ε := ε) items) (runFuel kayo_const_eval_order_step __k) =
      match __kayo_fn_const_eval_order_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_const_eval_order KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, const_eval_order_dispatch]
  cases __kayo_fn_const_eval_order_fuel __k items <;> rfl

theorem const_eval_order_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_const_eval_order (ε := Empty) items) (runFuel kayo_const_eval_order_step __k) = __kayo_fn_const_eval_order_fuel __k items := by
  unfold KayoProg.run
  rw [const_eval_order_request_eval]
  cases __kayo_fn_const_eval_order_fuel __k items <;> rfl


theorem try_ok_expr_zero (e : KExpr) (t : Bool) :
    __kayo_fn_try_ok_expr_fuel 0 e t = .timeout := rfl

theorem try_ok_expr_raw_succ (__k : Nat) (e : KExpr) (t : Bool) :
    runFuel kayo_try_ok_expr_step (__k + 1) (.call_try_ok_expr e t) =
      tagOutcome kayo_try_ok_exprOut.ret_try_ok_expr (KayoProg.run (__kayo_body_try_ok_expr e t) (runFuel kayo_try_ok_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_expr e t) (runFuel kayo_try_ok_expr_step __k) kayo_try_ok_exprOut.ret_try_ok_expr

theorem try_ok_expr_succ (__k : Nat) (e : KExpr) (t : Bool) :
    __kayo_fn_try_ok_expr_fuel (__k + 1) e t = KayoProg.run (__kayo_body_try_ok_expr e t) (runFuel kayo_try_ok_expr_step __k) := by
  unfold __kayo_fn_try_ok_expr_fuel
  rw [try_ok_expr_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_expr e t) (runFuel kayo_try_ok_expr_step __k) <;> rfl

theorem try_ok_expr_dispatch (__k : Nat) (e : KExpr) (t : Bool) :
    runFuel kayo_try_ok_expr_step __k (.call_try_ok_expr e t) = tagOutcome kayo_try_ok_exprOut.ret_try_ok_expr (__kayo_fn_try_ok_expr_fuel __k e t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_expr_raw_succ, try_ok_expr_succ]

theorem try_ok_expr_return_tag (__k : Nat) (e : KExpr) (t : Bool) (__out : kayo_try_ok_exprOut)
    (__h : runFuel kayo_try_ok_expr_step __k (.call_try_ok_expr e t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_expr __v ∧ __kayo_fn_try_ok_expr_fuel __k e t = .ok __v := by
  rw [try_ok_expr_dispatch] at __h
  cases __r : __kayo_fn_try_ok_expr_fuel __k e t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_expr (ε := ε) e t) (runFuel kayo_try_ok_expr_step __k) =
      match __kayo_fn_try_ok_expr_fuel __k e t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_expr_dispatch]
  cases __kayo_fn_try_ok_expr_fuel __k e t <;> rfl

theorem try_ok_expr_request_run (__k : Nat) (e : KExpr) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_expr (ε := Empty) e t) (runFuel kayo_try_ok_expr_step __k) = __kayo_fn_try_ok_expr_fuel __k e t := by
  unfold KayoProg.run
  rw [try_ok_expr_request_eval]
  cases __kayo_fn_try_ok_expr_fuel __k e t <;> rfl


theorem try_ok_exprs_zero (es : (List KExpr)) (t : Bool) :
    __kayo_fn_try_ok_exprs_fuel 0 es t = .timeout := rfl

theorem try_ok_exprs_raw_succ (__k : Nat) (es : (List KExpr)) (t : Bool) :
    runFuel kayo_try_ok_expr_step (__k + 1) (.call_try_ok_exprs es t) =
      tagOutcome kayo_try_ok_exprOut.ret_try_ok_exprs (KayoProg.run (__kayo_body_try_ok_exprs es t) (runFuel kayo_try_ok_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_exprs es t) (runFuel kayo_try_ok_expr_step __k) kayo_try_ok_exprOut.ret_try_ok_exprs

theorem try_ok_exprs_succ (__k : Nat) (es : (List KExpr)) (t : Bool) :
    __kayo_fn_try_ok_exprs_fuel (__k + 1) es t = KayoProg.run (__kayo_body_try_ok_exprs es t) (runFuel kayo_try_ok_expr_step __k) := by
  unfold __kayo_fn_try_ok_exprs_fuel
  rw [try_ok_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_exprs es t) (runFuel kayo_try_ok_expr_step __k) <;> rfl

theorem try_ok_exprs_dispatch (__k : Nat) (es : (List KExpr)) (t : Bool) :
    runFuel kayo_try_ok_expr_step __k (.call_try_ok_exprs es t) = tagOutcome kayo_try_ok_exprOut.ret_try_ok_exprs (__kayo_fn_try_ok_exprs_fuel __k es t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_exprs_raw_succ, try_ok_exprs_succ]

theorem try_ok_exprs_return_tag (__k : Nat) (es : (List KExpr)) (t : Bool) (__out : kayo_try_ok_exprOut)
    (__h : runFuel kayo_try_ok_expr_step __k (.call_try_ok_exprs es t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_exprs __v ∧ __kayo_fn_try_ok_exprs_fuel __k es t = .ok __v := by
  rw [try_ok_exprs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_exprs_fuel __k es t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_exprs_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_exprs (ε := ε) es t) (runFuel kayo_try_ok_expr_step __k) =
      match __kayo_fn_try_ok_exprs_fuel __k es t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_exprs_dispatch]
  cases __kayo_fn_try_ok_exprs_fuel __k es t <;> rfl

theorem try_ok_exprs_request_run (__k : Nat) (es : (List KExpr)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_exprs (ε := Empty) es t) (runFuel kayo_try_ok_expr_step __k) = __kayo_fn_try_ok_exprs_fuel __k es t := by
  unfold KayoProg.run
  rw [try_ok_exprs_request_eval]
  cases __kayo_fn_try_ok_exprs_fuel __k es t <;> rfl


theorem resolve_document_test_zero (t : KTestDecl) (cs : NatScope) :
    __kayo_fn_resolve_document_test_fuel 0 t cs = .timeout := rfl

theorem resolve_document_test_raw_succ (__k : Nat) (t : KTestDecl) (cs : NatScope) :
    runFuel kayo_resolve_document_test_step (__k + 1) (.call_resolve_document_test t cs) =
      tagOutcome kayo_resolve_document_testOut.ret_resolve_document_test (KayoProg.run (__kayo_body_resolve_document_test t cs) (runFuel kayo_resolve_document_test_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_document_test t cs) (runFuel kayo_resolve_document_test_step __k) kayo_resolve_document_testOut.ret_resolve_document_test

theorem resolve_document_test_succ (__k : Nat) (t : KTestDecl) (cs : NatScope) :
    __kayo_fn_resolve_document_test_fuel (__k + 1) t cs = KayoProg.run (__kayo_body_resolve_document_test t cs) (runFuel kayo_resolve_document_test_step __k) := by
  unfold __kayo_fn_resolve_document_test_fuel
  rw [resolve_document_test_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_document_test t cs) (runFuel kayo_resolve_document_test_step __k) <;> rfl

theorem resolve_document_test_dispatch (__k : Nat) (t : KTestDecl) (cs : NatScope) :
    runFuel kayo_resolve_document_test_step __k (.call_resolve_document_test t cs) = tagOutcome kayo_resolve_document_testOut.ret_resolve_document_test (__kayo_fn_resolve_document_test_fuel __k t cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_document_test_raw_succ, resolve_document_test_succ]

theorem resolve_document_test_return_tag (__k : Nat) (t : KTestDecl) (cs : NatScope) (__out : kayo_resolve_document_testOut)
    (__h : runFuel kayo_resolve_document_test_step __k (.call_resolve_document_test t cs) = .ok __out) :
    ∃ __v : (Except String KTestDecl), __out = .ret_resolve_document_test __v ∧ __kayo_fn_resolve_document_test_fuel __k t cs = .ok __v := by
  rw [resolve_document_test_dispatch] at __h
  cases __r : __kayo_fn_resolve_document_test_fuel __k t cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_document_test_request_eval {ε : Type} (__k : Nat) (t : KTestDecl) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_document_test (ε := ε) t cs) (runFuel kayo_resolve_document_test_step __k) =
      match __kayo_fn_resolve_document_test_fuel __k t cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_document_test KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_document_test_dispatch]
  cases __kayo_fn_resolve_document_test_fuel __k t cs <;> rfl

theorem resolve_document_test_request_run (__k : Nat) (t : KTestDecl) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_document_test (ε := Empty) t cs) (runFuel kayo_resolve_document_test_step __k) = __kayo_fn_resolve_document_test_fuel __k t cs := by
  unfold KayoProg.run
  rw [resolve_document_test_request_eval]
  cases __kayo_fn_resolve_document_test_fuel __k t cs <;> rfl


theorem v2_call_args_names_zero (a : KOptCallArgs) (acc : (KayoSet String)) :
    __kayo_fn_v2_call_args_names_fuel 0 a acc = .timeout := rfl

theorem v2_call_args_names_raw_succ (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) :
    runFuel kayo_v2_call_args_names_step (__k + 1) (.call_v2_call_args_names a acc) =
      tagOutcome kayo_v2_call_args_namesOut.ret_v2_call_args_names (KayoProg.run (__kayo_body_v2_call_args_names a acc) (runFuel kayo_v2_call_args_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_call_args_names a acc) (runFuel kayo_v2_call_args_names_step __k) kayo_v2_call_args_namesOut.ret_v2_call_args_names

theorem v2_call_args_names_succ (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) :
    __kayo_fn_v2_call_args_names_fuel (__k + 1) a acc = KayoProg.run (__kayo_body_v2_call_args_names a acc) (runFuel kayo_v2_call_args_names_step __k) := by
  unfold __kayo_fn_v2_call_args_names_fuel
  rw [v2_call_args_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_call_args_names a acc) (runFuel kayo_v2_call_args_names_step __k) <;> rfl

theorem v2_call_args_names_dispatch (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) :
    runFuel kayo_v2_call_args_names_step __k (.call_v2_call_args_names a acc) = tagOutcome kayo_v2_call_args_namesOut.ret_v2_call_args_names (__kayo_fn_v2_call_args_names_fuel __k a acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_call_args_names_raw_succ, v2_call_args_names_succ]

theorem v2_call_args_names_return_tag (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) (__out : kayo_v2_call_args_namesOut)
    (__h : runFuel kayo_v2_call_args_names_step __k (.call_v2_call_args_names a acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_call_args_names __v ∧ __kayo_fn_v2_call_args_names_fuel __k a acc = .ok __v := by
  rw [v2_call_args_names_dispatch] at __h
  cases __r : __kayo_fn_v2_call_args_names_fuel __k a acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_call_args_names_request_eval {ε : Type} (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_call_args_names (ε := ε) a acc) (runFuel kayo_v2_call_args_names_step __k) =
      match __kayo_fn_v2_call_args_names_fuel __k a acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_call_args_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_call_args_names_dispatch]
  cases __kayo_fn_v2_call_args_names_fuel __k a acc <;> rfl

theorem v2_call_args_names_request_run (__k : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_call_args_names (ε := Empty) a acc) (runFuel kayo_v2_call_args_names_step __k) = __kayo_fn_v2_call_args_names_fuel __k a acc := by
  unfold KayoProg.run
  rw [v2_call_args_names_request_eval]
  cases __kayo_fn_v2_call_args_names_fuel __k a acc <;> rfl


end KayoSpec

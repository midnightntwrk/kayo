module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem expr_calls_zero (e : KExpr) :
    __kayo_fn_expr_calls_fuel 0 e = .timeout := rfl

theorem expr_calls_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_expr_calls e) =
      tagOutcome kayo_expr_callsOut.ret_expr_calls (KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_expr_calls

theorem expr_calls_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_expr_calls_fuel (__k + 1) e = KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_expr_calls_fuel
  rw [expr_calls_raw_succ]
  cases KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem expr_calls_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step __k (.call_expr_calls e) = tagOutcome kayo_expr_callsOut.ret_expr_calls (__kayo_fn_expr_calls_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_calls_raw_succ, expr_calls_succ]

theorem expr_calls_return_tag (__k : Nat) (e : KExpr) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_expr_calls e) = .ok __out) :
    ∃ __v : (List String), __out = .ret_expr_calls __v ∧ __kayo_fn_expr_calls_fuel __k e = .ok __v := by
  rw [expr_calls_dispatch] at __h
  cases __r : __kayo_fn_expr_calls_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_calls_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_expr_calls (ε := ε) e) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_expr_calls_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_calls_dispatch]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl

theorem expr_calls_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_expr_calls (ε := Empty) e) (runFuel kayo_expr_calls_step __k) = __kayo_fn_expr_calls_fuel __k e := by
  unfold KayoProg.run
  rw [expr_calls_request_eval]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl


theorem exprs_calls_zero (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel 0 es = .timeout := rfl

theorem exprs_calls_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_exprs_calls es) =
      tagOutcome kayo_expr_callsOut.ret_exprs_calls (KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_exprs_calls

theorem exprs_calls_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel (__k + 1) es = KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_exprs_calls_fuel
  rw [exprs_calls_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem exprs_calls_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = tagOutcome kayo_expr_callsOut.ret_exprs_calls (__kayo_fn_exprs_calls_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_calls_raw_succ, exprs_calls_succ]

theorem exprs_calls_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = .ok __out) :
    ∃ __v : (List String), __out = .ret_exprs_calls __v ∧ __kayo_fn_exprs_calls_fuel __k es = .ok __v := by
  rw [exprs_calls_dispatch] at __h
  cases __r : __kayo_fn_exprs_calls_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_calls_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_calls (ε := ε) es) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_exprs_calls_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_calls_dispatch]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl

theorem exprs_calls_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_calls (ε := Empty) es) (runFuel kayo_expr_calls_step __k) = __kayo_fn_exprs_calls_fuel __k es := by
  unfold KayoProg.run
  rw [exprs_calls_request_eval]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl


theorem desugar_law_body_pipes_zero (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel 0 body = .timeout := rfl

theorem desugar_law_body_pipes_raw_succ (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step (__k + 1) (.call_desugar_law_body_pipes body) =
      tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes

theorem desugar_law_body_pipes_succ (__k : Nat) (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel (__k + 1) body = KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_body_pipes_fuel
  rw [desugar_law_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) <;> rfl

theorem desugar_law_body_pipes_dispatch (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (__kayo_fn_desugar_law_body_pipes_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_body_pipes_raw_succ, desugar_law_body_pipes_succ]

theorem desugar_law_body_pipes_return_tag (__k : Nat) (body : KLawBody) (__out : kayo_desugar_law_body_pipesOut)
    (__h : runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = .ok __out) :
    ∃ __v : (Except String KLawBody), __out = .ret_desugar_law_body_pipes __v ∧ __kayo_fn_desugar_law_body_pipes_fuel __k body = .ok __v := by
  rw [desugar_law_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KLawBody) :
    KayoProg.eval (__kayo_req_desugar_law_body_pipes (ε := ε) body) (runFuel kayo_desugar_law_body_pipes_step __k) =
      match __kayo_fn_desugar_law_body_pipes_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_body_pipes_dispatch]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl

theorem desugar_law_body_pipes_request_run (__k : Nat) (body : KLawBody) :
    KayoProg.run (__kayo_req_desugar_law_body_pipes (ε := Empty) body) (runFuel kayo_desugar_law_body_pipes_step __k) = __kayo_fn_desugar_law_body_pipes_fuel __k body := by
  unfold KayoProg.run
  rw [desugar_law_body_pipes_request_eval]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl


theorem narrow_shape_zero (pat : KPat) (sh : SubValShape) :
    __kayo_fn_narrow_shape_fuel 0 pat sh = .timeout := rfl

theorem narrow_shape_raw_succ (__k : Nat) (pat : KPat) (sh : SubValShape) :
    runFuel kayo_narrow_shape_step (__k + 1) (.call_narrow_shape pat sh) =
      tagOutcome kayo_narrow_shapeOut.ret_narrow_shape (KayoProg.run (__kayo_body_narrow_shape pat sh) (runFuel kayo_narrow_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_narrow_shape pat sh) (runFuel kayo_narrow_shape_step __k) kayo_narrow_shapeOut.ret_narrow_shape

theorem narrow_shape_succ (__k : Nat) (pat : KPat) (sh : SubValShape) :
    __kayo_fn_narrow_shape_fuel (__k + 1) pat sh = KayoProg.run (__kayo_body_narrow_shape pat sh) (runFuel kayo_narrow_shape_step __k) := by
  unfold __kayo_fn_narrow_shape_fuel
  rw [narrow_shape_raw_succ]
  cases KayoProg.run (__kayo_body_narrow_shape pat sh) (runFuel kayo_narrow_shape_step __k) <;> rfl

theorem narrow_shape_dispatch (__k : Nat) (pat : KPat) (sh : SubValShape) :
    runFuel kayo_narrow_shape_step __k (.call_narrow_shape pat sh) = tagOutcome kayo_narrow_shapeOut.ret_narrow_shape (__kayo_fn_narrow_shape_fuel __k pat sh) := by
  cases __k with
  | zero => rfl
  | succ k => rw [narrow_shape_raw_succ, narrow_shape_succ]

theorem narrow_shape_return_tag (__k : Nat) (pat : KPat) (sh : SubValShape) (__out : kayo_narrow_shapeOut)
    (__h : runFuel kayo_narrow_shape_step __k (.call_narrow_shape pat sh) = .ok __out) :
    ∃ __v : SubValShape, __out = .ret_narrow_shape __v ∧ __kayo_fn_narrow_shape_fuel __k pat sh = .ok __v := by
  rw [narrow_shape_dispatch] at __h
  cases __r : __kayo_fn_narrow_shape_fuel __k pat sh <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem narrow_shape_request_eval {ε : Type} (__k : Nat) (pat : KPat) (sh : SubValShape) :
    KayoProg.eval (__kayo_req_narrow_shape (ε := ε) pat sh) (runFuel kayo_narrow_shape_step __k) =
      match __kayo_fn_narrow_shape_fuel __k pat sh with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_narrow_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, narrow_shape_dispatch]
  cases __kayo_fn_narrow_shape_fuel __k pat sh <;> rfl

theorem narrow_shape_request_run (__k : Nat) (pat : KPat) (sh : SubValShape) :
    KayoProg.run (__kayo_req_narrow_shape (ε := Empty) pat sh) (runFuel kayo_narrow_shape_step __k) = __kayo_fn_narrow_shape_fuel __k pat sh := by
  unfold KayoProg.run
  rw [narrow_shape_request_eval]
  cases __kayo_fn_narrow_shape_fuel __k pat sh <;> rfl


theorem try_ok_top_item_zero (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel 0 item = .timeout := rfl

theorem try_ok_top_item_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step (__k + 1) (.call_try_ok_top_item item) =
      tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) kayo_try_ok_top_itemOut.ret_try_ok_top_item

theorem try_ok_top_item_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel (__k + 1) item = KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) := by
  unfold __kayo_fn_try_ok_top_item_fuel
  rw [try_ok_top_item_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) <;> rfl

theorem try_ok_top_item_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (__kayo_fn_try_ok_top_item_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_top_item_raw_succ, try_ok_top_item_succ]

theorem try_ok_top_item_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_try_ok_top_itemOut)
    (__h : runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_top_item __v ∧ __kayo_fn_try_ok_top_item_fuel __k item = .ok __v := by
  rw [try_ok_top_item_dispatch] at __h
  cases __r : __kayo_fn_try_ok_top_item_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_top_item_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_try_ok_top_item (ε := ε) item) (runFuel kayo_try_ok_top_item_step __k) =
      match __kayo_fn_try_ok_top_item_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_top_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_top_item_dispatch]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl

theorem try_ok_top_item_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_try_ok_top_item (ε := Empty) item) (runFuel kayo_try_ok_top_item_step __k) = __kayo_fn_try_ok_top_item_fuel __k item := by
  unfold KayoProg.run
  rw [try_ok_top_item_request_eval]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl


end KayoSpec

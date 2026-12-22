module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_field_borrow_list_zero (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel 0 es env var_tys = .timeout := rfl

theorem check_field_borrow_list_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_list es env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_list (KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_list

theorem check_field_borrow_list_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel (__k + 1) es env var_tys = KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_list_fuel
  rw [check_field_borrow_list_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_list_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_list es env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_list (__kayo_fn_check_field_borrow_list_fuel __k es env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_list_raw_succ, check_field_borrow_list_succ]

theorem check_field_borrow_list_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_list es env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_list __v ∧ __kayo_fn_check_field_borrow_list_fuel __k es env var_tys = .ok __v := by
  rw [check_field_borrow_list_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_list (ε := ε) es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_list_fuel __k es env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_list_dispatch]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl

theorem check_field_borrow_list_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_list (ε := Empty) es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_list_fuel __k es env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_list_request_eval]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl


theorem check_field_borrow_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel 0 fs env var_tys = .timeout := rfl

theorem check_field_borrow_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_inits fs env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_inits (KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_inits

theorem check_field_borrow_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel (__k + 1) fs env var_tys = KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_inits_fuel
  rw [check_field_borrow_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_inits fs env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_inits (__kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_inits_raw_succ, check_field_borrow_inits_succ]

theorem check_field_borrow_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_inits fs env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_inits __v ∧ __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys = .ok __v := by
  rw [check_field_borrow_inits_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_inits (ε := ε) fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_inits_dispatch]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl

theorem check_field_borrow_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_inits (ε := Empty) fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_inits_request_eval]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl


theorem check_field_borrow_expr_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel 0 e env var_tys = .timeout := rfl

theorem check_field_borrow_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_expr e env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_expr (KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_expr

theorem check_field_borrow_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel (__k + 1) e env var_tys = KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_expr_fuel
  rw [check_field_borrow_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_expr e env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_expr (__kayo_fn_check_field_borrow_expr_fuel __k e env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_expr_raw_succ, check_field_borrow_expr_succ]

theorem check_field_borrow_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_expr e env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_expr __v ∧ __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys = .ok __v := by
  rw [check_field_borrow_expr_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_expr (ε := ε) e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_expr_dispatch]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl

theorem check_field_borrow_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_expr (ε := Empty) e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_expr_request_eval]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl


theorem exprs_move_var_zero (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel 0 es x = .timeout := rfl

theorem exprs_move_var_raw_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_exprs_move_var_step (__k + 1) (.call_exprs_move_var es x) =
      tagOutcome kayo_exprs_move_varOut.ret_exprs_move_var (KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) kayo_exprs_move_varOut.ret_exprs_move_var

theorem exprs_move_var_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel (__k + 1) es x = KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) := by
  unfold __kayo_fn_exprs_move_var_fuel
  rw [exprs_move_var_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_exprs_move_var_step __k) <;> rfl

theorem exprs_move_var_dispatch (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_exprs_move_var_step __k (.call_exprs_move_var es x) = tagOutcome kayo_exprs_move_varOut.ret_exprs_move_var (__kayo_fn_exprs_move_var_fuel __k es x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_move_var_raw_succ, exprs_move_var_succ]

theorem exprs_move_var_return_tag (__k : Nat) (es : (List KExpr)) (x : String) (__out : kayo_exprs_move_varOut)
    (__h : runFuel kayo_exprs_move_var_step __k (.call_exprs_move_var es x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_exprs_move_var __v ∧ __kayo_fn_exprs_move_var_fuel __k es x = .ok __v := by
  rw [exprs_move_var_dispatch] at __h
  cases __r : __kayo_fn_exprs_move_var_fuel __k es x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_move_var_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.eval (__kayo_req_exprs_move_var (ε := ε) es x) (runFuel kayo_exprs_move_var_step __k) =
      match __kayo_fn_exprs_move_var_fuel __k es x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_move_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_move_var_dispatch]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl

theorem exprs_move_var_request_run (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.run (__kayo_req_exprs_move_var (ε := Empty) es x) (runFuel kayo_exprs_move_var_step __k) = __kayo_fn_exprs_move_var_fuel __k es x := by
  unfold KayoProg.run
  rw [exprs_move_var_request_eval]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl


theorem expr_moves_var_zero (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel 0 e x = .timeout := rfl

theorem expr_moves_var_raw_succ (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_exprs_move_var_step (__k + 1) (.call_expr_moves_var e x) =
      tagOutcome kayo_exprs_move_varOut.ret_expr_moves_var (KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) kayo_exprs_move_varOut.ret_expr_moves_var

theorem expr_moves_var_succ (__k : Nat) (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel (__k + 1) e x = KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) := by
  unfold __kayo_fn_expr_moves_var_fuel
  rw [expr_moves_var_raw_succ]
  cases KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_exprs_move_var_step __k) <;> rfl

theorem expr_moves_var_dispatch (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_exprs_move_var_step __k (.call_expr_moves_var e x) = tagOutcome kayo_exprs_move_varOut.ret_expr_moves_var (__kayo_fn_expr_moves_var_fuel __k e x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_moves_var_raw_succ, expr_moves_var_succ]

theorem expr_moves_var_return_tag (__k : Nat) (e : KExpr) (x : String) (__out : kayo_exprs_move_varOut)
    (__h : runFuel kayo_exprs_move_var_step __k (.call_expr_moves_var e x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_expr_moves_var __v ∧ __kayo_fn_expr_moves_var_fuel __k e x = .ok __v := by
  rw [expr_moves_var_dispatch] at __h
  cases __r : __kayo_fn_expr_moves_var_fuel __k e x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_moves_var_request_eval {ε : Type} (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.eval (__kayo_req_expr_moves_var (ε := ε) e x) (runFuel kayo_exprs_move_var_step __k) =
      match __kayo_fn_expr_moves_var_fuel __k e x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_moves_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_moves_var_dispatch]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl

theorem expr_moves_var_request_run (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.run (__kayo_req_expr_moves_var (ε := Empty) e x) (runFuel kayo_exprs_move_var_step __k) = __kayo_fn_expr_moves_var_fuel __k e x := by
  unfold KayoProg.run
  rw [expr_moves_var_request_eval]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_field_borrow_expr_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel 0 e env var_tys = .timeout := rfl

theorem check_field_borrow_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_expr e env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr (KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr

theorem check_field_borrow_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel (__k + 1) e env var_tys = KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_expr_fuel
  rw [check_field_borrow_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_expr e env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr (__kayo_fn_check_field_borrow_expr_fuel __k e env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_expr_raw_succ, check_field_borrow_expr_succ]

theorem check_field_borrow_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_expr e env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_expr __v ∧ __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys = .ok __v := by
  rw [check_field_borrow_expr_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_expr (ε := ε) e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_expr_dispatch]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl

theorem check_field_borrow_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_expr (ε := Empty) e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_expr_request_eval]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl


theorem check_field_borrow_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel 0 fs env var_tys = .timeout := rfl

theorem check_field_borrow_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_inits fs env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits (KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits

theorem check_field_borrow_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel (__k + 1) fs env var_tys = KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_inits_fuel
  rw [check_field_borrow_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_inits fs env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits (__kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_inits_raw_succ, check_field_borrow_inits_succ]

theorem check_field_borrow_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_inits fs env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_inits __v ∧ __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys = .ok __v := by
  rw [check_field_borrow_inits_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_inits (ε := ε) fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_inits_dispatch]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl

theorem check_field_borrow_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_inits (ε := Empty) fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_inits_request_eval]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl


theorem check_field_borrow_list_zero (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel 0 es env var_tys = .timeout := rfl

theorem check_field_borrow_list_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_list es env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_list (KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_list

theorem check_field_borrow_list_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel (__k + 1) es env var_tys = KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_list_fuel
  rw [check_field_borrow_list_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_list_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_list es env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_list (__kayo_fn_check_field_borrow_list_fuel __k es env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_list_raw_succ, check_field_borrow_list_succ]

theorem check_field_borrow_list_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_list es env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_list __v ∧ __kayo_fn_check_field_borrow_list_fuel __k es env var_tys = .ok __v := by
  rw [check_field_borrow_list_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_list (ε := ε) es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_list_fuel __k es env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_list_dispatch]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl

theorem check_field_borrow_list_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_list (ε := Empty) es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_list_fuel __k es env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_list_request_eval]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl


theorem try_ok_tape_diffs_zero (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel 0 ds = .timeout := rfl

theorem try_ok_tape_diffs_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step (__k + 1) (.call_try_ok_tape_diffs ds) =
      tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs

theorem try_ok_tape_diffs_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel (__k + 1) ds = KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) := by
  unfold __kayo_fn_try_ok_tape_diffs_fuel
  rw [try_ok_tape_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) <;> rfl

theorem try_ok_tape_diffs_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (__kayo_fn_try_ok_tape_diffs_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_diffs_raw_succ, try_ok_tape_diffs_succ]

theorem try_ok_tape_diffs_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_try_ok_tape_diffsOut)
    (__h : runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_diffs __v ∧ __kayo_fn_try_ok_tape_diffs_fuel __k ds = .ok __v := by
  rw [try_ok_tape_diffs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_diffs_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_try_ok_tape_diffs (ε := ε) ds) (runFuel kayo_try_ok_tape_diffs_step __k) =
      match __kayo_fn_try_ok_tape_diffs_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_diffs_dispatch]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl

theorem try_ok_tape_diffs_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_try_ok_tape_diffs (ε := Empty) ds) (runFuel kayo_try_ok_tape_diffs_step __k) = __kayo_fn_try_ok_tape_diffs_fuel __k ds := by
  unfold KayoProg.run
  rw [try_ok_tape_diffs_request_eval]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl


end KayoSpec

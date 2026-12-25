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

theorem check_hier_block_zero (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_block_fuel 0 b env vars = .timeout := rfl

theorem check_hier_block_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_block b env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_block (KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_block

theorem check_hier_block_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_block_fuel (__k + 1) b env vars = KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_block_fuel
  rw [check_hier_block_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_block_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_block b env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_block (__kayo_fn_check_hier_block_fuel __k b env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_block_raw_succ, check_hier_block_succ]

theorem check_hier_block_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_block b env vars) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_block __v ∧ __kayo_fn_check_hier_block_fuel __k b env vars = .ok __v := by
  rw [check_hier_block_dispatch] at __h
  cases __r : __kayo_fn_check_hier_block_fuel __k b env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_block (ε := ε) b env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_block_fuel __k b env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_block_dispatch]
  cases __kayo_fn_check_hier_block_fuel __k b env vars <;> rfl

theorem check_hier_block_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_block (ε := Empty) b env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_block_fuel __k b env vars := by
  unfold KayoProg.run
  rw [check_hier_block_request_eval]
  cases __kayo_fn_check_hier_block_fuel __k b env vars <;> rfl


theorem check_hier_expr_zero (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_fuel 0 e env vars = .timeout := rfl

theorem check_hier_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_expr e env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_expr (KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_expr

theorem check_hier_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_fuel (__k + 1) e env vars = KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_expr_fuel
  rw [check_hier_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_expr e env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_expr (__kayo_fn_check_hier_expr_fuel __k e env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_expr_raw_succ, check_hier_expr_succ]

theorem check_hier_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_expr e env vars) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_expr __v ∧ __kayo_fn_check_hier_expr_fuel __k e env vars = .ok __v := by
  rw [check_hier_expr_dispatch] at __h
  cases __r : __kayo_fn_check_hier_expr_fuel __k e env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_expr (ε := ε) e env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_expr_fuel __k e env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_expr_dispatch]
  cases __kayo_fn_check_hier_expr_fuel __k e env vars <;> rfl

theorem check_hier_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_expr (ε := Empty) e env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_expr_fuel __k e env vars := by
  unfold KayoProg.run
  rw [check_hier_expr_request_eval]
  cases __kayo_fn_check_hier_expr_fuel __k e env vars <;> rfl


theorem check_hier_expr_shapes_zero (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_shapes_fuel 0 es env vars = .timeout := rfl

theorem check_hier_expr_shapes_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_expr_shapes es env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_expr_shapes (KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_expr_shapes

theorem check_hier_expr_shapes_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_shapes_fuel (__k + 1) es env vars = KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_expr_shapes_fuel
  rw [check_hier_expr_shapes_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_expr_shapes_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_expr_shapes es env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_expr_shapes (__kayo_fn_check_hier_expr_shapes_fuel __k es env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_expr_shapes_raw_succ, check_hier_expr_shapes_succ]

theorem check_hier_expr_shapes_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_expr_shapes es env vars) = .ok __out) :
    ∃ __v : (Except String (List SubValShape)), __out = .ret_check_hier_expr_shapes __v ∧ __kayo_fn_check_hier_expr_shapes_fuel __k es env vars = .ok __v := by
  rw [check_hier_expr_shapes_dispatch] at __h
  cases __r : __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_expr_shapes_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_expr_shapes (ε := ε) es env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_expr_shapes_fuel __k es env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_expr_shapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_expr_shapes_dispatch]
  cases __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rfl

theorem check_hier_expr_shapes_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_expr_shapes (ε := Empty) es env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_expr_shapes_fuel __k es env vars := by
  unfold KayoProg.run
  rw [check_hier_expr_shapes_request_eval]
  cases __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rfl


theorem check_hier_exprs_zero (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_exprs_fuel 0 es env vars = .timeout := rfl

theorem check_hier_exprs_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_exprs es env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_exprs (KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_exprs

theorem check_hier_exprs_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_exprs_fuel (__k + 1) es env vars = KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_exprs_fuel
  rw [check_hier_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_exprs_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_exprs es env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_exprs (__kayo_fn_check_hier_exprs_fuel __k es env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_exprs_raw_succ, check_hier_exprs_succ]

theorem check_hier_exprs_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_exprs es env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_exprs __v ∧ __kayo_fn_check_hier_exprs_fuel __k es env vars = .ok __v := by
  rw [check_hier_exprs_dispatch] at __h
  cases __r : __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_exprs_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_exprs (ε := ε) es env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_exprs_fuel __k es env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_exprs_dispatch]
  cases __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rfl

theorem check_hier_exprs_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_exprs (ε := Empty) es env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_exprs_fuel __k es env vars := by
  unfold KayoProg.run
  rw [check_hier_exprs_request_eval]
  cases __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rfl


theorem check_hier_field_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_field_inits_fuel 0 fs env vars = .timeout := rfl

theorem check_hier_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_field_inits fs env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_field_inits (KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_field_inits

theorem check_hier_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_field_inits_fuel (__k + 1) fs env vars = KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_field_inits_fuel
  rw [check_hier_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_field_inits fs env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_field_inits (__kayo_fn_check_hier_field_inits_fuel __k fs env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_field_inits_raw_succ, check_hier_field_inits_succ]

theorem check_hier_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_field_inits fs env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_field_inits __v ∧ __kayo_fn_check_hier_field_inits_fuel __k fs env vars = .ok __v := by
  rw [check_hier_field_inits_dispatch] at __h
  cases __r : __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_field_inits (ε := ε) fs env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_field_inits_fuel __k fs env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_field_inits_dispatch]
  cases __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rfl

theorem check_hier_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_field_inits (ε := Empty) fs env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_field_inits_fuel __k fs env vars := by
  unfold KayoProg.run
  rw [check_hier_field_inits_request_eval]
  cases __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rfl


theorem check_hier_fold_zero (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    __kayo_fn_check_hier_fold_fuel 0 acc_p body env vars sh = .timeout := rfl

theorem check_hier_fold_raw_succ (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_fold acc_p body env vars sh) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_fold (KayoProg.run (__kayo_body_check_hier_fold acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_fold acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_fold

theorem check_hier_fold_succ (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    __kayo_fn_check_hier_fold_fuel (__k + 1) acc_p body env vars sh = KayoProg.run (__kayo_body_check_hier_fold acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_fold_fuel
  rw [check_hier_fold_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_fold acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_fold_dispatch (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_fold acc_p body env vars sh) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_fold (__kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_fold_raw_succ, check_hier_fold_succ]

theorem check_hier_fold_return_tag (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_fold acc_p body env vars sh) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_fold __v ∧ __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh = .ok __v := by
  rw [check_hier_fold_dispatch] at __h
  cases __r : __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_fold_request_eval {ε : Type} (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    KayoProg.eval (__kayo_req_check_hier_fold (ε := ε) acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_fold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_fold_dispatch]
  cases __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh <;> rfl

theorem check_hier_fold_request_run (__k : Nat) (acc_p : KPat) (body : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (sh : SubValShape) :
    KayoProg.run (__kayo_req_check_hier_fold (ε := Empty) acc_p body env vars sh) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh := by
  unfold KayoProg.run
  rw [check_hier_fold_request_eval]
  cases __kayo_fn_check_hier_fold_fuel __k acc_p body env vars sh <;> rfl


theorem check_hier_match_arms_zero (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    __kayo_fn_check_hier_match_arms_fuel 0 arms scr_var scr_sh env vars acc = .timeout := rfl

theorem check_hier_match_arms_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_match_arms (KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_match_arms

theorem check_hier_match_arms_succ (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    __kayo_fn_check_hier_match_arms_fuel (__k + 1) arms scr_var scr_sh env vars acc = KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_match_arms_fuel
  rw [check_hier_match_arms_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_match_arms_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_match_arms (__kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_match_arms_raw_succ, check_hier_match_arms_succ]

theorem check_hier_match_arms_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_match_arms __v ∧ __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc = .ok __v := by
  rw [check_hier_match_arms_dispatch] at __h
  cases __r : __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_match_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    KayoProg.eval (__kayo_req_check_hier_match_arms (ε := ε) arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_match_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_match_arms_dispatch]
  cases __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rfl

theorem check_hier_match_arms_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    KayoProg.run (__kayo_req_check_hier_match_arms (ε := Empty) arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc := by
  unfold KayoProg.run
  rw [check_hier_match_arms_request_eval]
  cases __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rfl


theorem check_hier_where_bind_zero (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_where_bind_fuel 0 b env vars = .timeout := rfl

theorem check_hier_where_bind_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step (__k + 1) (.call_check_hier_where_bind b env vars) =
      tagOutcome kayo_check_hier_blockOut.ret_check_hier_where_bind (KayoProg.run (__kayo_body_check_hier_where_bind b env vars) (runFuel kayo_check_hier_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_where_bind b env vars) (runFuel kayo_check_hier_block_step __k) kayo_check_hier_blockOut.ret_check_hier_where_bind

theorem check_hier_where_bind_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_where_bind_fuel (__k + 1) b env vars = KayoProg.run (__kayo_body_check_hier_where_bind b env vars) (runFuel kayo_check_hier_block_step __k) := by
  unfold __kayo_fn_check_hier_where_bind_fuel
  rw [check_hier_where_bind_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_where_bind b env vars) (runFuel kayo_check_hier_block_step __k) <;> rfl

theorem check_hier_where_bind_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_block_step __k (.call_check_hier_where_bind b env vars) = tagOutcome kayo_check_hier_blockOut.ret_check_hier_where_bind (__kayo_fn_check_hier_where_bind_fuel __k b env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_where_bind_raw_succ, check_hier_where_bind_succ]

theorem check_hier_where_bind_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_blockOut)
    (__h : runFuel kayo_check_hier_block_step __k (.call_check_hier_where_bind b env vars) = .ok __out) :
    ∃ __v : (Except String (KayoMap String SubValShape)), __out = .ret_check_hier_where_bind __v ∧ __kayo_fn_check_hier_where_bind_fuel __k b env vars = .ok __v := by
  rw [check_hier_where_bind_dispatch] at __h
  cases __r : __kayo_fn_check_hier_where_bind_fuel __k b env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_where_bind_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_where_bind (ε := ε) b env vars) (runFuel kayo_check_hier_block_step __k) =
      match __kayo_fn_check_hier_where_bind_fuel __k b env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_where_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_where_bind_dispatch]
  cases __kayo_fn_check_hier_where_bind_fuel __k b env vars <;> rfl

theorem check_hier_where_bind_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_where_bind (ε := Empty) b env vars) (runFuel kayo_check_hier_block_step __k) = __kayo_fn_check_hier_where_bind_fuel __k b env vars := by
  unfold KayoProg.run
  rw [check_hier_where_bind_request_eval]
  cases __kayo_fn_check_hier_where_bind_fuel __k b env vars <;> rfl


end KayoSpec

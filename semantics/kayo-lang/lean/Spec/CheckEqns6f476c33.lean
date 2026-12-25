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

theorem check_block_zero (b : KBlock) (env : CheckEnv) :
    __kayo_fn_check_block_fuel 0 b env = .timeout := rfl

theorem check_block_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_check_block_step (__k + 1) (.call_check_block b env) =
      tagOutcome kayo_check_blockOut.ret_check_block (KayoProg.run (__kayo_body_check_block b env) (runFuel kayo_check_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block b env) (runFuel kayo_check_block_step __k) kayo_check_blockOut.ret_check_block

theorem check_block_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    __kayo_fn_check_block_fuel (__k + 1) b env = KayoProg.run (__kayo_body_check_block b env) (runFuel kayo_check_block_step __k) := by
  unfold __kayo_fn_check_block_fuel
  rw [check_block_raw_succ]
  cases KayoProg.run (__kayo_body_check_block b env) (runFuel kayo_check_block_step __k) <;> rfl

theorem check_block_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_check_block_step __k (.call_check_block b env) = tagOutcome kayo_check_blockOut.ret_check_block (__kayo_fn_check_block_fuel __k b env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_raw_succ, check_block_succ]

theorem check_block_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (__out : kayo_check_blockOut)
    (__h : runFuel kayo_check_block_step __k (.call_check_block b env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_block __v ∧ __kayo_fn_check_block_fuel __k b env = .ok __v := by
  rw [check_block_dispatch] at __h
  cases __r : __kayo_fn_check_block_fuel __k b env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_block (ε := ε) b env) (runFuel kayo_check_block_step __k) =
      match __kayo_fn_check_block_fuel __k b env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_dispatch]
  cases __kayo_fn_check_block_fuel __k b env <;> rfl

theorem check_block_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_block (ε := Empty) b env) (runFuel kayo_check_block_step __k) = __kayo_fn_check_block_fuel __k b env := by
  unfold KayoProg.run
  rw [check_block_request_eval]
  cases __kayo_fn_check_block_fuel __k b env <;> rfl


theorem check_expr_zero (e : KExpr) (env : CheckEnv) :
    __kayo_fn_check_expr_fuel 0 e env = .timeout := rfl

theorem check_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) :
    runFuel kayo_check_block_step (__k + 1) (.call_check_expr e env) =
      tagOutcome kayo_check_blockOut.ret_check_expr (KayoProg.run (__kayo_body_check_expr e env) (runFuel kayo_check_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_expr e env) (runFuel kayo_check_block_step __k) kayo_check_blockOut.ret_check_expr

theorem check_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) :
    __kayo_fn_check_expr_fuel (__k + 1) e env = KayoProg.run (__kayo_body_check_expr e env) (runFuel kayo_check_block_step __k) := by
  unfold __kayo_fn_check_expr_fuel
  rw [check_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_expr e env) (runFuel kayo_check_block_step __k) <;> rfl

theorem check_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) :
    runFuel kayo_check_block_step __k (.call_check_expr e env) = tagOutcome kayo_check_blockOut.ret_check_expr (__kayo_fn_check_expr_fuel __k e env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_expr_raw_succ, check_expr_succ]

theorem check_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (__out : kayo_check_blockOut)
    (__h : runFuel kayo_check_block_step __k (.call_check_expr e env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_expr __v ∧ __kayo_fn_check_expr_fuel __k e env = .ok __v := by
  rw [check_expr_dispatch] at __h
  cases __r : __kayo_fn_check_expr_fuel __k e env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_expr (ε := ε) e env) (runFuel kayo_check_block_step __k) =
      match __kayo_fn_check_expr_fuel __k e env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_expr_dispatch]
  cases __kayo_fn_check_expr_fuel __k e env <;> rfl

theorem check_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_expr (ε := Empty) e env) (runFuel kayo_check_block_step __k) = __kayo_fn_check_expr_fuel __k e env := by
  unfold KayoProg.run
  rw [check_expr_request_eval]
  cases __kayo_fn_check_expr_fuel __k e env <;> rfl


theorem check_exprs_zero (es : (List KExpr)) (env : CheckEnv) :
    __kayo_fn_check_exprs_fuel 0 es env = .timeout := rfl

theorem check_exprs_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) :
    runFuel kayo_check_block_step (__k + 1) (.call_check_exprs es env) =
      tagOutcome kayo_check_blockOut.ret_check_exprs (KayoProg.run (__kayo_body_check_exprs es env) (runFuel kayo_check_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_exprs es env) (runFuel kayo_check_block_step __k) kayo_check_blockOut.ret_check_exprs

theorem check_exprs_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) :
    __kayo_fn_check_exprs_fuel (__k + 1) es env = KayoProg.run (__kayo_body_check_exprs es env) (runFuel kayo_check_block_step __k) := by
  unfold __kayo_fn_check_exprs_fuel
  rw [check_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_check_exprs es env) (runFuel kayo_check_block_step __k) <;> rfl

theorem check_exprs_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) :
    runFuel kayo_check_block_step __k (.call_check_exprs es env) = tagOutcome kayo_check_blockOut.ret_check_exprs (__kayo_fn_check_exprs_fuel __k es env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_exprs_raw_succ, check_exprs_succ]

theorem check_exprs_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (__out : kayo_check_blockOut)
    (__h : runFuel kayo_check_block_step __k (.call_check_exprs es env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_exprs __v ∧ __kayo_fn_check_exprs_fuel __k es env = .ok __v := by
  rw [check_exprs_dispatch] at __h
  cases __r : __kayo_fn_check_exprs_fuel __k es env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_exprs_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_exprs (ε := ε) es env) (runFuel kayo_check_block_step __k) =
      match __kayo_fn_check_exprs_fuel __k es env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_exprs_dispatch]
  cases __kayo_fn_check_exprs_fuel __k es env <;> rfl

theorem check_exprs_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_exprs (ε := Empty) es env) (runFuel kayo_check_block_step __k) = __kayo_fn_check_exprs_fuel __k es env := by
  unfold KayoProg.run
  rw [check_exprs_request_eval]
  cases __kayo_fn_check_exprs_fuel __k es env <;> rfl


theorem check_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) :
    __kayo_fn_check_inits_fuel 0 fs env = .timeout := rfl

theorem check_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) :
    runFuel kayo_check_block_step (__k + 1) (.call_check_inits fs env) =
      tagOutcome kayo_check_blockOut.ret_check_inits (KayoProg.run (__kayo_body_check_inits fs env) (runFuel kayo_check_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_inits fs env) (runFuel kayo_check_block_step __k) kayo_check_blockOut.ret_check_inits

theorem check_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) :
    __kayo_fn_check_inits_fuel (__k + 1) fs env = KayoProg.run (__kayo_body_check_inits fs env) (runFuel kayo_check_block_step __k) := by
  unfold __kayo_fn_check_inits_fuel
  rw [check_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_inits fs env) (runFuel kayo_check_block_step __k) <;> rfl

theorem check_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) :
    runFuel kayo_check_block_step __k (.call_check_inits fs env) = tagOutcome kayo_check_blockOut.ret_check_inits (__kayo_fn_check_inits_fuel __k fs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_inits_raw_succ, check_inits_succ]

theorem check_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (__out : kayo_check_blockOut)
    (__h : runFuel kayo_check_block_step __k (.call_check_inits fs env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_inits __v ∧ __kayo_fn_check_inits_fuel __k fs env = .ok __v := by
  rw [check_inits_dispatch] at __h
  cases __r : __kayo_fn_check_inits_fuel __k fs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_inits (ε := ε) fs env) (runFuel kayo_check_block_step __k) =
      match __kayo_fn_check_inits_fuel __k fs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_inits_dispatch]
  cases __kayo_fn_check_inits_fuel __k fs env <;> rfl

theorem check_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_inits (ε := Empty) fs env) (runFuel kayo_check_block_step __k) = __kayo_fn_check_inits_fuel __k fs env := by
  unfold KayoProg.run
  rw [check_inits_request_eval]
  cases __kayo_fn_check_inits_fuel __k fs env <;> rfl


theorem check_stmts_zero (b : KBlock) (env : CheckEnv) :
    __kayo_fn_check_stmts_fuel 0 b env = .timeout := rfl

theorem check_stmts_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_check_block_step (__k + 1) (.call_check_stmts b env) =
      tagOutcome kayo_check_blockOut.ret_check_stmts (KayoProg.run (__kayo_body_check_stmts b env) (runFuel kayo_check_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_stmts b env) (runFuel kayo_check_block_step __k) kayo_check_blockOut.ret_check_stmts

theorem check_stmts_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    __kayo_fn_check_stmts_fuel (__k + 1) b env = KayoProg.run (__kayo_body_check_stmts b env) (runFuel kayo_check_block_step __k) := by
  unfold __kayo_fn_check_stmts_fuel
  rw [check_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_check_stmts b env) (runFuel kayo_check_block_step __k) <;> rfl

theorem check_stmts_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_check_block_step __k (.call_check_stmts b env) = tagOutcome kayo_check_blockOut.ret_check_stmts (__kayo_fn_check_stmts_fuel __k b env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_stmts_raw_succ, check_stmts_succ]

theorem check_stmts_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (__out : kayo_check_blockOut)
    (__h : runFuel kayo_check_block_step __k (.call_check_stmts b env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_stmts __v ∧ __kayo_fn_check_stmts_fuel __k b env = .ok __v := by
  rw [check_stmts_dispatch] at __h
  cases __r : __kayo_fn_check_stmts_fuel __k b env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_stmts_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_stmts (ε := ε) b env) (runFuel kayo_check_block_step __k) =
      match __kayo_fn_check_stmts_fuel __k b env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_stmts_dispatch]
  cases __kayo_fn_check_stmts_fuel __k b env <;> rfl

theorem check_stmts_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_stmts (ε := Empty) b env) (runFuel kayo_check_block_step __k) = __kayo_fn_check_stmts_fuel __k b env := by
  unfold KayoProg.run
  rw [check_stmts_request_eval]
  cases __kayo_fn_check_stmts_fuel __k b env <;> rfl


end KayoSpec

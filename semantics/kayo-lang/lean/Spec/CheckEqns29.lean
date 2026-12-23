module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_mutual_recursion_measures_zero (prog : KProgram) :
    __kayo_fn_check_mutual_recursion_measures_fuel 0 prog = .timeout := rfl

theorem check_mutual_recursion_measures_raw_succ (__k : Nat) (prog : KProgram) :
    runFuel kayo_check_mutual_recursion_measures_step (__k + 1) (.call_check_mutual_recursion_measures prog) =
      tagOutcome kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures (KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures

theorem check_mutual_recursion_measures_succ (__k : Nat) (prog : KProgram) :
    __kayo_fn_check_mutual_recursion_measures_fuel (__k + 1) prog = KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) := by
  unfold __kayo_fn_check_mutual_recursion_measures_fuel
  rw [check_mutual_recursion_measures_raw_succ]
  cases KayoProg.run (__kayo_body_check_mutual_recursion_measures prog) (runFuel kayo_check_mutual_recursion_measures_step __k) <;> rfl

theorem check_mutual_recursion_measures_dispatch (__k : Nat) (prog : KProgram) :
    runFuel kayo_check_mutual_recursion_measures_step __k (.call_check_mutual_recursion_measures prog) = tagOutcome kayo_check_mutual_recursion_measuresOut.ret_check_mutual_recursion_measures (__kayo_fn_check_mutual_recursion_measures_fuel __k prog) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_mutual_recursion_measures_raw_succ, check_mutual_recursion_measures_succ]

theorem check_mutual_recursion_measures_return_tag (__k : Nat) (prog : KProgram) (__out : kayo_check_mutual_recursion_measuresOut)
    (__h : runFuel kayo_check_mutual_recursion_measures_step __k (.call_check_mutual_recursion_measures prog) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_mutual_recursion_measures __v ∧ __kayo_fn_check_mutual_recursion_measures_fuel __k prog = .ok __v := by
  rw [check_mutual_recursion_measures_dispatch] at __h
  cases __r : __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_mutual_recursion_measures_request_eval {ε : Type} (__k : Nat) (prog : KProgram) :
    KayoProg.eval (__kayo_req_check_mutual_recursion_measures (ε := ε) prog) (runFuel kayo_check_mutual_recursion_measures_step __k) =
      match __kayo_fn_check_mutual_recursion_measures_fuel __k prog with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_mutual_recursion_measures KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_mutual_recursion_measures_dispatch]
  cases __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rfl

theorem check_mutual_recursion_measures_request_run (__k : Nat) (prog : KProgram) :
    KayoProg.run (__kayo_req_check_mutual_recursion_measures (ε := Empty) prog) (runFuel kayo_check_mutual_recursion_measures_step __k) = __kayo_fn_check_mutual_recursion_measures_fuel __k prog := by
  unfold KayoProg.run
  rw [check_mutual_recursion_measures_request_eval]
  cases __kayo_fn_check_mutual_recursion_measures_fuel __k prog <;> rfl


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


theorem try_ok_block_zero (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel 0 b t = .timeout := rfl

theorem try_ok_block_raw_succ (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step (__k + 1) (.call_try_ok_block b t) =
      tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) kayo_try_ok_blockOut.ret_try_ok_block

theorem try_ok_block_succ (__k : Nat) (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) := by
  unfold __kayo_fn_try_ok_block_fuel
  rw [try_ok_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) <;> rfl

theorem try_ok_block_dispatch (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (__kayo_fn_try_ok_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_block_raw_succ, try_ok_block_succ]

theorem try_ok_block_return_tag (__k : Nat) (b : KBlock) (t : Bool) (__out : kayo_try_ok_blockOut)
    (__h : runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_block __v ∧ __kayo_fn_try_ok_block_fuel __k b t = .ok __v := by
  rw [try_ok_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_block (ε := ε) b t) (runFuel kayo_try_ok_block_step __k) =
      match __kayo_fn_try_ok_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_block_dispatch]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl

theorem try_ok_block_request_run (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_block (ε := Empty) b t) (runFuel kayo_try_ok_block_step __k) = __kayo_fn_try_ok_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_block_request_eval]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl


theorem try_ok_tests_zero (tests : (List KTestDecl)) :
    __kayo_fn_try_ok_tests_fuel 0 tests = .timeout := rfl

theorem try_ok_tests_raw_succ (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_try_ok_tests_step (__k + 1) (.call_try_ok_tests tests) =
      tagOutcome kayo_try_ok_testsOut.ret_try_ok_tests (KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) kayo_try_ok_testsOut.ret_try_ok_tests

theorem try_ok_tests_succ (__k : Nat) (tests : (List KTestDecl)) :
    __kayo_fn_try_ok_tests_fuel (__k + 1) tests = KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) := by
  unfold __kayo_fn_try_ok_tests_fuel
  rw [try_ok_tests_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tests tests) (runFuel kayo_try_ok_tests_step __k) <;> rfl

theorem try_ok_tests_dispatch (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_try_ok_tests_step __k (.call_try_ok_tests tests) = tagOutcome kayo_try_ok_testsOut.ret_try_ok_tests (__kayo_fn_try_ok_tests_fuel __k tests) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tests_raw_succ, try_ok_tests_succ]

theorem try_ok_tests_return_tag (__k : Nat) (tests : (List KTestDecl)) (__out : kayo_try_ok_testsOut)
    (__h : runFuel kayo_try_ok_tests_step __k (.call_try_ok_tests tests) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tests __v ∧ __kayo_fn_try_ok_tests_fuel __k tests = .ok __v := by
  rw [try_ok_tests_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tests_fuel __k tests <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tests_request_eval {ε : Type} (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.eval (__kayo_req_try_ok_tests (ε := ε) tests) (runFuel kayo_try_ok_tests_step __k) =
      match __kayo_fn_try_ok_tests_fuel __k tests with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tests KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tests_dispatch]
  cases __kayo_fn_try_ok_tests_fuel __k tests <;> rfl

theorem try_ok_tests_request_run (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.run (__kayo_req_try_ok_tests (ε := Empty) tests) (runFuel kayo_try_ok_tests_step __k) = __kayo_fn_try_ok_tests_fuel __k tests := by
  unfold KayoProg.run
  rw [try_ok_tests_request_eval]
  cases __kayo_fn_try_ok_tests_fuel __k tests <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem v2_nat_unknowns_zero (t : KType) :
    __kayo_fn_v2_nat_unknowns_fuel 0 t = .timeout := rfl

theorem v2_nat_unknowns_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknowns_step (__k + 1) (.call_v2_nat_unknowns t) =
      tagOutcome kayo_v2_nat_unknownsOut.ret_v2_nat_unknowns (KayoProg.run (__kayo_body_v2_nat_unknowns t) (runFuel kayo_v2_nat_unknowns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_unknowns t) (runFuel kayo_v2_nat_unknowns_step __k) kayo_v2_nat_unknownsOut.ret_v2_nat_unknowns

theorem v2_nat_unknowns_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_unknowns_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_unknowns t) (runFuel kayo_v2_nat_unknowns_step __k) := by
  unfold __kayo_fn_v2_nat_unknowns_fuel
  rw [v2_nat_unknowns_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_unknowns t) (runFuel kayo_v2_nat_unknowns_step __k) <;> rfl

theorem v2_nat_unknowns_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknowns_step __k (.call_v2_nat_unknowns t) = tagOutcome kayo_v2_nat_unknownsOut.ret_v2_nat_unknowns (__kayo_fn_v2_nat_unknowns_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_unknowns_raw_succ, v2_nat_unknowns_succ]

theorem v2_nat_unknowns_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_unknownsOut)
    (__h : runFuel kayo_v2_nat_unknowns_step __k (.call_v2_nat_unknowns t) = .ok __out) :
    ∃ __v : Int, __out = .ret_v2_nat_unknowns __v ∧ __kayo_fn_v2_nat_unknowns_fuel __k t = .ok __v := by
  rw [v2_nat_unknowns_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_unknowns_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_unknowns_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_unknowns (ε := ε) t) (runFuel kayo_v2_nat_unknowns_step __k) =
      match __kayo_fn_v2_nat_unknowns_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_unknowns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_unknowns_dispatch]
  cases __kayo_fn_v2_nat_unknowns_fuel __k t <;> rfl

theorem v2_nat_unknowns_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_unknowns (ε := Empty) t) (runFuel kayo_v2_nat_unknowns_step __k) = __kayo_fn_v2_nat_unknowns_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_unknowns_request_eval]
  cases __kayo_fn_v2_nat_unknowns_fuel __k t <;> rfl


theorem desugar_grammar_items_pipes_zero (items : (List KGrammarItemDecl)) :
    __kayo_fn_desugar_grammar_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_grammar_items_pipes_raw_succ (__k : Nat) (items : (List KGrammarItemDecl)) :
    runFuel kayo_desugar_grammar_items_pipes_step (__k + 1) (.call_desugar_grammar_items_pipes items) =
      tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes

theorem desugar_grammar_items_pipes_succ (__k : Nat) (items : (List KGrammarItemDecl)) :
    __kayo_fn_desugar_grammar_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_items_pipes_fuel
  rw [desugar_grammar_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_items_pipes items) (runFuel kayo_desugar_grammar_items_pipes_step __k) <;> rfl

theorem desugar_grammar_items_pipes_dispatch (__k : Nat) (items : (List KGrammarItemDecl)) :
    runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items) = tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (__kayo_fn_desugar_grammar_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_items_pipes_raw_succ, desugar_grammar_items_pipes_succ]

theorem desugar_grammar_items_pipes_return_tag (__k : Nat) (items : (List KGrammarItemDecl)) (__out : kayo_desugar_grammar_items_pipesOut)
    (__h : runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KGrammarItemDecl)), __out = .ret_desugar_grammar_items_pipes __v ∧ __kayo_fn_desugar_grammar_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_grammar_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KGrammarItemDecl)) :
    KayoProg.eval (__kayo_req_desugar_grammar_items_pipes (ε := ε) items) (runFuel kayo_desugar_grammar_items_pipes_step __k) =
      match __kayo_fn_desugar_grammar_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_items_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rfl

theorem desugar_grammar_items_pipes_request_run (__k : Nat) (items : (List KGrammarItemDecl)) :
    KayoProg.run (__kayo_req_desugar_grammar_items_pipes (ε := Empty) items) (runFuel kayo_desugar_grammar_items_pipes_step __k) = __kayo_fn_desugar_grammar_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_grammar_items_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items <;> rfl


theorem desugar_state_expr_pipes_zero (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel 0 se = .timeout := rfl

theorem desugar_state_expr_pipes_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_expr_pipes se) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes

theorem desugar_state_expr_pipes_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel (__k + 1) se = KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_expr_pipes_fuel
  rw [desugar_state_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_expr_pipes_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (__kayo_fn_desugar_state_expr_pipes_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_expr_pipes_raw_succ, desugar_state_expr_pipes_succ]

theorem desugar_state_expr_pipes_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se) = .ok __out) :
    ∃ __v : (Except String KStateExpr), __out = .ret_desugar_state_expr_pipes __v ∧ __kayo_fn_desugar_state_expr_pipes_fuel __k se = .ok __v := by
  rw [desugar_state_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_expr_pipes_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_desugar_state_expr_pipes (ε := ε) se) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_expr_pipes_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_expr_pipes_dispatch]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl

theorem desugar_state_expr_pipes_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_desugar_state_expr_pipes (ε := Empty) se) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_expr_pipes_fuel __k se := by
  unfold KayoProg.run
  rw [desugar_state_expr_pipes_request_eval]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl


theorem desugar_state_match_arms_pipes_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel 0 arms = .timeout := rfl

theorem desugar_state_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_match_arms_pipes arms) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes

theorem desugar_state_match_arms_pipes_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel (__k + 1) arms = KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_match_arms_pipes_fuel
  rw [desugar_state_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_match_arms_pipes_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (__kayo_fn_desugar_state_match_arms_pipes_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_match_arms_pipes_raw_succ, desugar_state_match_arms_pipes_succ]

theorem desugar_state_match_arms_pipes_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = .ok __out) :
    ∃ __v : (Except String (List KStateMatchArm)), __out = .ret_desugar_state_match_arms_pipes __v ∧ __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms = .ok __v := by
  rw [desugar_state_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_desugar_state_match_arms_pipes (ε := ε) arms) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl

theorem desugar_state_match_arms_pipes_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_desugar_state_match_arms_pipes (ε := Empty) arms) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms := by
  unfold KayoProg.run
  rw [desugar_state_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl


end KayoSpec

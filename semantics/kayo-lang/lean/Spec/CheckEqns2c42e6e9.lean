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


theorem desugar_grammar_sym_pipes_zero (sym : KGrammarSym) (cs : NatScope) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel 0 sym cs = .timeout := rfl

theorem desugar_grammar_sym_pipes_raw_succ (__k : Nat) (sym : KGrammarSym) (cs : NatScope) :
    runFuel kayo_desugar_grammar_sym_pipes_step (__k + 1) (.call_desugar_grammar_sym_pipes sym cs) =
      tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_sym_pipes sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k) kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes

theorem desugar_grammar_sym_pipes_succ (__k : Nat) (sym : KGrammarSym) (cs : NatScope) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel (__k + 1) sym cs = KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_sym_pipes_fuel
  rw [desugar_grammar_sym_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k) <;> rfl

theorem desugar_grammar_sym_pipes_dispatch (__k : Nat) (sym : KGrammarSym) (cs : NatScope) :
    runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym cs) = tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (__kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_sym_pipes_raw_succ, desugar_grammar_sym_pipes_succ]

theorem desugar_grammar_sym_pipes_return_tag (__k : Nat) (sym : KGrammarSym) (cs : NatScope) (__out : kayo_desugar_grammar_sym_pipesOut)
    (__h : runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym cs) = .ok __out) :
    ∃ __v : (Except String KGrammarSym), __out = .ret_desugar_grammar_sym_pipes __v ∧ __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs = .ok __v := by
  rw [desugar_grammar_sym_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_sym_pipes_request_eval {ε : Type} (__k : Nat) (sym : KGrammarSym) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_grammar_sym_pipes (ε := ε) sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k) =
      match __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_sym_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_sym_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs <;> rfl

theorem desugar_grammar_sym_pipes_request_run (__k : Nat) (sym : KGrammarSym) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_grammar_sym_pipes (ε := Empty) sym cs) (runFuel kayo_desugar_grammar_sym_pipes_step __k) = __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs := by
  unfold KayoProg.run
  rw [desugar_grammar_sym_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym cs <;> rfl


theorem resolve_fields_zero (fs : (List KFieldDecl)) (cs : NatScope) :
    __kayo_fn_resolve_fields_fuel 0 fs cs = .timeout := rfl

theorem resolve_fields_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) :
    runFuel kayo_resolve_fields_step (__k + 1) (.call_resolve_fields fs cs) =
      tagOutcome kayo_resolve_fieldsOut.ret_resolve_fields (KayoProg.run (__kayo_body_resolve_fields fs cs) (runFuel kayo_resolve_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_fields fs cs) (runFuel kayo_resolve_fields_step __k) kayo_resolve_fieldsOut.ret_resolve_fields

theorem resolve_fields_succ (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) :
    __kayo_fn_resolve_fields_fuel (__k + 1) fs cs = KayoProg.run (__kayo_body_resolve_fields fs cs) (runFuel kayo_resolve_fields_step __k) := by
  unfold __kayo_fn_resolve_fields_fuel
  rw [resolve_fields_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_fields fs cs) (runFuel kayo_resolve_fields_step __k) <;> rfl

theorem resolve_fields_dispatch (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) :
    runFuel kayo_resolve_fields_step __k (.call_resolve_fields fs cs) = tagOutcome kayo_resolve_fieldsOut.ret_resolve_fields (__kayo_fn_resolve_fields_fuel __k fs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_fields_raw_succ, resolve_fields_succ]

theorem resolve_fields_return_tag (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) (__out : kayo_resolve_fieldsOut)
    (__h : runFuel kayo_resolve_fields_step __k (.call_resolve_fields fs cs) = .ok __out) :
    ∃ __v : (Except String (List KFieldDecl)), __out = .ret_resolve_fields __v ∧ __kayo_fn_resolve_fields_fuel __k fs cs = .ok __v := by
  rw [resolve_fields_dispatch] at __h
  cases __r : __kayo_fn_resolve_fields_fuel __k fs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_fields (ε := ε) fs cs) (runFuel kayo_resolve_fields_step __k) =
      match __kayo_fn_resolve_fields_fuel __k fs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_fields_dispatch]
  cases __kayo_fn_resolve_fields_fuel __k fs cs <;> rfl

theorem resolve_fields_request_run (__k : Nat) (fs : (List KFieldDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_fields (ε := Empty) fs cs) (runFuel kayo_resolve_fields_step __k) = __kayo_fn_resolve_fields_fuel __k fs cs := by
  unfold KayoProg.run
  rw [resolve_fields_request_eval]
  cases __kayo_fn_resolve_fields_fuel __k fs cs <;> rfl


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


theorem desugar_stmts_pipes_zero (stmts : (List KStmt)) (cs : NatScope) :
    __kayo_fn_desugar_stmts_pipes_fuel 0 stmts cs = .timeout := rfl

theorem desugar_stmts_pipes_raw_succ (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    runFuel kayo_desugar_stmts_pipes_step (__k + 1) (.call_desugar_stmts_pipes stmts cs) =
      tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes

theorem desugar_stmts_pipes_succ (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    __kayo_fn_desugar_stmts_pipes_fuel (__k + 1) stmts cs = KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) := by
  unfold __kayo_fn_desugar_stmts_pipes_fuel
  rw [desugar_stmts_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_stmts_pipes stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) <;> rfl

theorem desugar_stmts_pipes_dispatch (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts cs) = tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (__kayo_fn_desugar_stmts_pipes_fuel __k stmts cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_stmts_pipes_raw_succ, desugar_stmts_pipes_succ]

theorem desugar_stmts_pipes_return_tag (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) (__out : kayo_desugar_stmts_pipesOut)
    (__h : runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts cs) = .ok __out) :
    ∃ __v : (Except String (List KStmt)), __out = .ret_desugar_stmts_pipes __v ∧ __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs = .ok __v := by
  rw [desugar_stmts_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_stmts_pipes_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_stmts_pipes (ε := ε) stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) =
      match __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_stmts_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_stmts_pipes_dispatch]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rfl

theorem desugar_stmts_pipes_request_run (__k : Nat) (stmts : (List KStmt)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_stmts_pipes (ε := Empty) stmts cs) (runFuel kayo_desugar_stmts_pipes_step __k) = __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs := by
  unfold KayoProg.run
  rw [desugar_stmts_pipes_request_eval]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts cs <;> rfl


end KayoSpec

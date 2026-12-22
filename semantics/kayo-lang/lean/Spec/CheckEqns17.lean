module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_sym_pipes_zero (sym : KGrammarSym) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel 0 sym = .timeout := rfl

theorem desugar_grammar_sym_pipes_raw_succ (__k : Nat) (sym : KGrammarSym) :
    runFuel kayo_desugar_grammar_sym_pipes_step (__k + 1) (.call_desugar_grammar_sym_pipes sym) =
      tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes

theorem desugar_grammar_sym_pipes_succ (__k : Nat) (sym : KGrammarSym) :
    __kayo_fn_desugar_grammar_sym_pipes_fuel (__k + 1) sym = KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_sym_pipes_fuel
  rw [desugar_grammar_sym_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_sym_pipes sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) <;> rfl

theorem desugar_grammar_sym_pipes_dispatch (__k : Nat) (sym : KGrammarSym) :
    runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym) = tagOutcome kayo_desugar_grammar_sym_pipesOut.ret_desugar_grammar_sym_pipes (__kayo_fn_desugar_grammar_sym_pipes_fuel __k sym) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_sym_pipes_raw_succ, desugar_grammar_sym_pipes_succ]

theorem desugar_grammar_sym_pipes_return_tag (__k : Nat) (sym : KGrammarSym) (__out : kayo_desugar_grammar_sym_pipesOut)
    (__h : runFuel kayo_desugar_grammar_sym_pipes_step __k (.call_desugar_grammar_sym_pipes sym) = .ok __out) :
    ∃ __v : (Except String KGrammarSym), __out = .ret_desugar_grammar_sym_pipes __v ∧ __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym = .ok __v := by
  rw [desugar_grammar_sym_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_sym_pipes_request_eval {ε : Type} (__k : Nat) (sym : KGrammarSym) :
    KayoProg.eval (__kayo_req_desugar_grammar_sym_pipes (ε := ε) sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) =
      match __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_sym_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_sym_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rfl

theorem desugar_grammar_sym_pipes_request_run (__k : Nat) (sym : KGrammarSym) :
    KayoProg.run (__kayo_req_desugar_grammar_sym_pipes (ε := Empty) sym) (runFuel kayo_desugar_grammar_sym_pipes_step __k) = __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym := by
  unfold KayoProg.run
  rw [desugar_grammar_sym_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_sym_pipes_fuel __k sym <;> rfl


theorem desugar_tests_pipes_zero (tests : (List KTestDecl)) :
    __kayo_fn_desugar_tests_pipes_fuel 0 tests = .timeout := rfl

theorem desugar_tests_pipes_raw_succ (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_desugar_tests_pipes_step (__k + 1) (.call_desugar_tests_pipes tests) =
      tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes

theorem desugar_tests_pipes_succ (__k : Nat) (tests : (List KTestDecl)) :
    __kayo_fn_desugar_tests_pipes_fuel (__k + 1) tests = KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) := by
  unfold __kayo_fn_desugar_tests_pipes_fuel
  rw [desugar_tests_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tests_pipes tests) (runFuel kayo_desugar_tests_pipes_step __k) <;> rfl

theorem desugar_tests_pipes_dispatch (__k : Nat) (tests : (List KTestDecl)) :
    runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests) = tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (__kayo_fn_desugar_tests_pipes_fuel __k tests) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tests_pipes_raw_succ, desugar_tests_pipes_succ]

theorem desugar_tests_pipes_return_tag (__k : Nat) (tests : (List KTestDecl)) (__out : kayo_desugar_tests_pipesOut)
    (__h : runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests) = .ok __out) :
    ∃ __v : (Except String (List KTestDecl)), __out = .ret_desugar_tests_pipes __v ∧ __kayo_fn_desugar_tests_pipes_fuel __k tests = .ok __v := by
  rw [desugar_tests_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tests_pipes_request_eval {ε : Type} (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.eval (__kayo_req_desugar_tests_pipes (ε := ε) tests) (runFuel kayo_desugar_tests_pipes_step __k) =
      match __kayo_fn_desugar_tests_pipes_fuel __k tests with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tests_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tests_pipes_dispatch]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rfl

theorem desugar_tests_pipes_request_run (__k : Nat) (tests : (List KTestDecl)) :
    KayoProg.run (__kayo_req_desugar_tests_pipes (ε := Empty) tests) (runFuel kayo_desugar_tests_pipes_step __k) = __kayo_fn_desugar_tests_pipes_fuel __k tests := by
  unfold KayoProg.run
  rw [desugar_tests_pipes_request_eval]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests <;> rfl


theorem v2_grammar_names_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel 0 ds acc = .timeout := rfl

theorem v2_grammar_names_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step (__k + 1) (.call_v2_grammar_names ds acc) =
      tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) kayo_v2_grammar_namesOut.ret_v2_grammar_names

theorem v2_grammar_names_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) := by
  unfold __kayo_fn_v2_grammar_names_fuel
  rw [v2_grammar_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) <;> rfl

theorem v2_grammar_names_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (__kayo_fn_v2_grammar_names_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_names_raw_succ, v2_grammar_names_succ]

theorem v2_grammar_names_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_v2_grammar_namesOut)
    (__h : runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_names __v ∧ __kayo_fn_v2_grammar_names_fuel __k ds acc = .ok __v := by
  rw [v2_grammar_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_names_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_names (ε := ε) ds acc) (runFuel kayo_v2_grammar_names_step __k) =
      match __kayo_fn_v2_grammar_names_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_names_dispatch]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl

theorem v2_grammar_names_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_names (ε := Empty) ds acc) (runFuel kayo_v2_grammar_names_step __k) = __kayo_fn_v2_grammar_names_fuel __k ds acc := by
  unfold KayoProg.run
  rw [v2_grammar_names_request_eval]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl


theorem v2_law_names_zero (l : KLawDecl) :
    __kayo_fn_v2_law_names_fuel 0 l = .timeout := rfl

theorem v2_law_names_raw_succ (__k : Nat) (l : KLawDecl) :
    runFuel kayo_v2_law_names_step (__k + 1) (.call_v2_law_names l) =
      tagOutcome kayo_v2_law_namesOut.ret_v2_law_names (KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) kayo_v2_law_namesOut.ret_v2_law_names

theorem v2_law_names_succ (__k : Nat) (l : KLawDecl) :
    __kayo_fn_v2_law_names_fuel (__k + 1) l = KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) := by
  unfold __kayo_fn_v2_law_names_fuel
  rw [v2_law_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) <;> rfl

theorem v2_law_names_dispatch (__k : Nat) (l : KLawDecl) :
    runFuel kayo_v2_law_names_step __k (.call_v2_law_names l) = tagOutcome kayo_v2_law_namesOut.ret_v2_law_names (__kayo_fn_v2_law_names_fuel __k l) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_law_names_raw_succ, v2_law_names_succ]

theorem v2_law_names_return_tag (__k : Nat) (l : KLawDecl) (__out : kayo_v2_law_namesOut)
    (__h : runFuel kayo_v2_law_names_step __k (.call_v2_law_names l) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_law_names __v ∧ __kayo_fn_v2_law_names_fuel __k l = .ok __v := by
  rw [v2_law_names_dispatch] at __h
  cases __r : __kayo_fn_v2_law_names_fuel __k l <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_law_names_request_eval {ε : Type} (__k : Nat) (l : KLawDecl) :
    KayoProg.eval (__kayo_req_v2_law_names (ε := ε) l) (runFuel kayo_v2_law_names_step __k) =
      match __kayo_fn_v2_law_names_fuel __k l with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_law_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_law_names_dispatch]
  cases __kayo_fn_v2_law_names_fuel __k l <;> rfl

theorem v2_law_names_request_run (__k : Nat) (l : KLawDecl) :
    KayoProg.run (__kayo_req_v2_law_names (ε := Empty) l) (runFuel kayo_v2_law_names_step __k) = __kayo_fn_v2_law_names_fuel __k l := by
  unfold KayoProg.run
  rw [v2_law_names_request_eval]
  cases __kayo_fn_v2_law_names_fuel __k l <;> rfl


theorem refine_guard_call_args_zero (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_refine_guard_call_args_fuel 0 args tys env untyped shadowed = .timeout := rfl

theorem refine_guard_call_args_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_refine_guard_call_args_step (__k + 1) (.call_refine_guard_call_args args tys env untyped shadowed) =
      tagOutcome kayo_refine_guard_call_argsOut.ret_refine_guard_call_args (KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) kayo_refine_guard_call_argsOut.ret_refine_guard_call_args

theorem refine_guard_call_args_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_refine_guard_call_args_fuel (__k + 1) args tys env untyped shadowed = KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) := by
  unfold __kayo_fn_refine_guard_call_args_fuel
  rw [refine_guard_call_args_raw_succ]
  cases KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) <;> rfl

theorem refine_guard_call_args_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_refine_guard_call_args_step __k (.call_refine_guard_call_args args tys env untyped shadowed) = tagOutcome kayo_refine_guard_call_argsOut.ret_refine_guard_call_args (__kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refine_guard_call_args_raw_succ, refine_guard_call_args_succ]

theorem refine_guard_call_args_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_refine_guard_call_argsOut)
    (__h : runFuel kayo_refine_guard_call_args_step __k (.call_refine_guard_call_args args tys env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_refine_guard_call_args __v ∧ __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed = .ok __v := by
  rw [refine_guard_call_args_dispatch] at __h
  cases __r : __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refine_guard_call_args_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_refine_guard_call_args (ε := ε) args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) =
      match __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refine_guard_call_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refine_guard_call_args_dispatch]
  cases __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rfl

theorem refine_guard_call_args_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_refine_guard_call_args (ε := Empty) args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) = __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed := by
  unfold KayoProg.run
  rw [refine_guard_call_args_request_eval]
  cases __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rfl


end KayoSpec

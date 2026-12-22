module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_hook_binds_pipes_zero (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel 0 hbs = .timeout := rfl

theorem desugar_hook_binds_pipes_raw_succ (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step (__k + 1) (.call_desugar_hook_binds_pipes hbs) =
      tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes

theorem desugar_hook_binds_pipes_succ (__k : Nat) (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel (__k + 1) hbs = KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_binds_pipes_fuel
  rw [desugar_hook_binds_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) <;> rfl

theorem desugar_hook_binds_pipes_dispatch (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (__kayo_fn_desugar_hook_binds_pipes_fuel __k hbs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_binds_pipes_raw_succ, desugar_hook_binds_pipes_succ]

theorem desugar_hook_binds_pipes_return_tag (__k : Nat) (hbs : (List KHookBind)) (__out : kayo_desugar_hook_binds_pipesOut)
    (__h : runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = .ok __out) :
    ∃ __v : (Except String (List KHookBind)), __out = .ret_desugar_hook_binds_pipes __v ∧ __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs = .ok __v := by
  rw [desugar_hook_binds_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_binds_pipes_request_eval {ε : Type} (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.eval (__kayo_req_desugar_hook_binds_pipes (ε := ε) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) =
      match __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_binds_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_binds_pipes_dispatch]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl

theorem desugar_hook_binds_pipes_request_run (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.run (__kayo_req_desugar_hook_binds_pipes (ε := Empty) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) = __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs := by
  unfold KayoProg.run
  rw [desugar_hook_binds_pipes_request_eval]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl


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


theorem desugar_attrs_pipes_zero (attrs : (List KAttr)) :
    __kayo_fn_desugar_attrs_pipes_fuel 0 attrs = .timeout := rfl

theorem desugar_attrs_pipes_raw_succ (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_desugar_attrs_pipes_step (__k + 1) (.call_desugar_attrs_pipes attrs) =
      tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes

theorem desugar_attrs_pipes_succ (__k : Nat) (attrs : (List KAttr)) :
    __kayo_fn_desugar_attrs_pipes_fuel (__k + 1) attrs = KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) := by
  unfold __kayo_fn_desugar_attrs_pipes_fuel
  rw [desugar_attrs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) <;> rfl

theorem desugar_attrs_pipes_dispatch (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs) = tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (__kayo_fn_desugar_attrs_pipes_fuel __k attrs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_attrs_pipes_raw_succ, desugar_attrs_pipes_succ]

theorem desugar_attrs_pipes_return_tag (__k : Nat) (attrs : (List KAttr)) (__out : kayo_desugar_attrs_pipesOut)
    (__h : runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs) = .ok __out) :
    ∃ __v : (Except String (List KAttr)), __out = .ret_desugar_attrs_pipes __v ∧ __kayo_fn_desugar_attrs_pipes_fuel __k attrs = .ok __v := by
  rw [desugar_attrs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_attrs_pipes_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.eval (__kayo_req_desugar_attrs_pipes (ε := ε) attrs) (runFuel kayo_desugar_attrs_pipes_step __k) =
      match __kayo_fn_desugar_attrs_pipes_fuel __k attrs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_attrs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_attrs_pipes_dispatch]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rfl

theorem desugar_attrs_pipes_request_run (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.run (__kayo_req_desugar_attrs_pipes (ε := Empty) attrs) (runFuel kayo_desugar_attrs_pipes_step __k) = __kayo_fn_desugar_attrs_pipes_fuel __k attrs := by
  unfold KayoProg.run
  rw [desugar_attrs_pipes_request_eval]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rfl


theorem desugar_opt_call_args_pipes_zero (oa : KOptCallArgs) :
    __kayo_fn_desugar_opt_call_args_pipes_fuel 0 oa = .timeout := rfl

theorem desugar_opt_call_args_pipes_raw_succ (__k : Nat) (oa : KOptCallArgs) :
    runFuel kayo_desugar_opt_call_args_pipes_step (__k + 1) (.call_desugar_opt_call_args_pipes oa) =
      tagOutcome kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes (KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_opt_call_args_pipes oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k) kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes

theorem desugar_opt_call_args_pipes_succ (__k : Nat) (oa : KOptCallArgs) :
    __kayo_fn_desugar_opt_call_args_pipes_fuel (__k + 1) oa = KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k) := by
  unfold __kayo_fn_desugar_opt_call_args_pipes_fuel
  rw [desugar_opt_call_args_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k) <;> rfl

theorem desugar_opt_call_args_pipes_dispatch (__k : Nat) (oa : KOptCallArgs) :
    runFuel kayo_desugar_opt_call_args_pipes_step __k (.call_desugar_opt_call_args_pipes oa) = tagOutcome kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes (__kayo_fn_desugar_opt_call_args_pipes_fuel __k oa) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_opt_call_args_pipes_raw_succ, desugar_opt_call_args_pipes_succ]

theorem desugar_opt_call_args_pipes_return_tag (__k : Nat) (oa : KOptCallArgs) (__out : kayo_desugar_opt_call_args_pipesOut)
    (__h : runFuel kayo_desugar_opt_call_args_pipes_step __k (.call_desugar_opt_call_args_pipes oa) = .ok __out) :
    ∃ __v : (Except String KOptCallArgs), __out = .ret_desugar_opt_call_args_pipes __v ∧ __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa = .ok __v := by
  rw [desugar_opt_call_args_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_opt_call_args_pipes_request_eval {ε : Type} (__k : Nat) (oa : KOptCallArgs) :
    KayoProg.eval (__kayo_req_desugar_opt_call_args_pipes (ε := ε) oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k) =
      match __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_opt_call_args_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_opt_call_args_pipes_dispatch]
  cases __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa <;> rfl

theorem desugar_opt_call_args_pipes_request_run (__k : Nat) (oa : KOptCallArgs) :
    KayoProg.run (__kayo_req_desugar_opt_call_args_pipes (ε := Empty) oa) (runFuel kayo_desugar_opt_call_args_pipes_step __k) = __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa := by
  unfold KayoProg.run
  rw [desugar_opt_call_args_pipes_request_eval]
  cases __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa <;> rfl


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


end KayoSpec

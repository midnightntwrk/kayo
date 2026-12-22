module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem desugar_grammar_syms_pipes_zero (syms : (List KGrammarSym)) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel 0 syms = .timeout := rfl

theorem desugar_grammar_syms_pipes_raw_succ (__k : Nat) (syms : (List KGrammarSym)) :
    runFuel kayo_desugar_grammar_syms_pipes_step (__k + 1) (.call_desugar_grammar_syms_pipes syms) =
      tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes

theorem desugar_grammar_syms_pipes_succ (__k : Nat) (syms : (List KGrammarSym)) :
    __kayo_fn_desugar_grammar_syms_pipes_fuel (__k + 1) syms = KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_syms_pipes_fuel
  rw [desugar_grammar_syms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_syms_pipes syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) <;> rfl

theorem desugar_grammar_syms_pipes_dispatch (__k : Nat) (syms : (List KGrammarSym)) :
    runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms) = tagOutcome kayo_desugar_grammar_syms_pipesOut.ret_desugar_grammar_syms_pipes (__kayo_fn_desugar_grammar_syms_pipes_fuel __k syms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_syms_pipes_raw_succ, desugar_grammar_syms_pipes_succ]

theorem desugar_grammar_syms_pipes_return_tag (__k : Nat) (syms : (List KGrammarSym)) (__out : kayo_desugar_grammar_syms_pipesOut)
    (__h : runFuel kayo_desugar_grammar_syms_pipes_step __k (.call_desugar_grammar_syms_pipes syms) = .ok __out) :
    ∃ __v : (Except String (List KGrammarSym)), __out = .ret_desugar_grammar_syms_pipes __v ∧ __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms = .ok __v := by
  rw [desugar_grammar_syms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_syms_pipes_request_eval {ε : Type} (__k : Nat) (syms : (List KGrammarSym)) :
    KayoProg.eval (__kayo_req_desugar_grammar_syms_pipes (ε := ε) syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) =
      match __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_syms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_syms_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rfl

theorem desugar_grammar_syms_pipes_request_run (__k : Nat) (syms : (List KGrammarSym)) :
    KayoProg.run (__kayo_req_desugar_grammar_syms_pipes (ε := Empty) syms) (runFuel kayo_desugar_grammar_syms_pipes_step __k) = __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms := by
  unfold KayoProg.run
  rw [desugar_grammar_syms_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_syms_pipes_fuel __k syms <;> rfl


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


theorem desugar_law_pipes_zero (decl : KLawDecl) :
    __kayo_fn_desugar_law_pipes_fuel 0 decl = .timeout := rfl

theorem desugar_law_pipes_raw_succ (__k : Nat) (decl : KLawDecl) :
    runFuel kayo_desugar_law_pipes_step (__k + 1) (.call_desugar_law_pipes decl) =
      tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) kayo_desugar_law_pipesOut.ret_desugar_law_pipes

theorem desugar_law_pipes_succ (__k : Nat) (decl : KLawDecl) :
    __kayo_fn_desugar_law_pipes_fuel (__k + 1) decl = KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_pipes_fuel
  rw [desugar_law_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_pipes decl) (runFuel kayo_desugar_law_pipes_step __k) <;> rfl

theorem desugar_law_pipes_dispatch (__k : Nat) (decl : KLawDecl) :
    runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl) = tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (__kayo_fn_desugar_law_pipes_fuel __k decl) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_pipes_raw_succ, desugar_law_pipes_succ]

theorem desugar_law_pipes_return_tag (__k : Nat) (decl : KLawDecl) (__out : kayo_desugar_law_pipesOut)
    (__h : runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl) = .ok __out) :
    ∃ __v : (Except String KLawDecl), __out = .ret_desugar_law_pipes __v ∧ __kayo_fn_desugar_law_pipes_fuel __k decl = .ok __v := by
  rw [desugar_law_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_pipes_fuel __k decl <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_pipes_request_eval {ε : Type} (__k : Nat) (decl : KLawDecl) :
    KayoProg.eval (__kayo_req_desugar_law_pipes (ε := ε) decl) (runFuel kayo_desugar_law_pipes_step __k) =
      match __kayo_fn_desugar_law_pipes_fuel __k decl with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_pipes_dispatch]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl <;> rfl

theorem desugar_law_pipes_request_run (__k : Nat) (decl : KLawDecl) :
    KayoProg.run (__kayo_req_desugar_law_pipes (ε := Empty) decl) (runFuel kayo_desugar_law_pipes_step __k) = __kayo_fn_desugar_law_pipes_fuel __k decl := by
  unfold KayoProg.run
  rw [desugar_law_pipes_request_eval]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl <;> rfl


end KayoSpec

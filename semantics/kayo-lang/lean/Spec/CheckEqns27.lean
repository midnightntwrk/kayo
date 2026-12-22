module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


end KayoSpec

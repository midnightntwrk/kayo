module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem grammar_parts_zero (ds : (List KGrammarItemDecl)) :
    __kayo_fn_grammar_parts_fuel 0 ds = .timeout := rfl

theorem grammar_parts_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) :
    runFuel kayo_grammar_parts_step (__k + 1) (.call_grammar_parts ds) =
      tagOutcome kayo_grammar_partsOut.ret_grammar_parts (KayoProg.run (__kayo_body_grammar_parts ds) (runFuel kayo_grammar_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_grammar_parts ds) (runFuel kayo_grammar_parts_step __k) kayo_grammar_partsOut.ret_grammar_parts

theorem grammar_parts_succ (__k : Nat) (ds : (List KGrammarItemDecl)) :
    __kayo_fn_grammar_parts_fuel (__k + 1) ds = KayoProg.run (__kayo_body_grammar_parts ds) (runFuel kayo_grammar_parts_step __k) := by
  unfold __kayo_fn_grammar_parts_fuel
  rw [grammar_parts_raw_succ]
  cases KayoProg.run (__kayo_body_grammar_parts ds) (runFuel kayo_grammar_parts_step __k) <;> rfl

theorem grammar_parts_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) :
    runFuel kayo_grammar_parts_step __k (.call_grammar_parts ds) = tagOutcome kayo_grammar_partsOut.ret_grammar_parts (__kayo_fn_grammar_parts_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [grammar_parts_raw_succ, grammar_parts_succ]

theorem grammar_parts_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (__out : kayo_grammar_partsOut)
    (__h : runFuel kayo_grammar_parts_step __k (.call_grammar_parts ds) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_grammar_parts __v ∧ __kayo_fn_grammar_parts_fuel __k ds = .ok __v := by
  rw [grammar_parts_dispatch] at __h
  cases __r : __kayo_fn_grammar_parts_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem grammar_parts_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) :
    KayoProg.eval (__kayo_req_grammar_parts (ε := ε) ds) (runFuel kayo_grammar_parts_step __k) =
      match __kayo_fn_grammar_parts_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_grammar_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, grammar_parts_dispatch]
  cases __kayo_fn_grammar_parts_fuel __k ds <;> rfl

theorem grammar_parts_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) :
    KayoProg.run (__kayo_req_grammar_parts (ε := Empty) ds) (runFuel kayo_grammar_parts_step __k) = __kayo_fn_grammar_parts_fuel __k ds := by
  unfold KayoProg.run
  rw [grammar_parts_request_eval]
  cases __kayo_fn_grammar_parts_fuel __k ds <;> rfl


theorem elab_syms_zero (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_elab_syms_fuel 0 env sigs cur ss s = .timeout := rfl

theorem elab_syms_raw_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_elab_syms_step (__k + 1) (.call_elab_syms env sigs cur ss s) =
      tagOutcome kayo_elab_symsOut.ret_elab_syms (KayoProg.run (__kayo_body_elab_syms env sigs cur ss s) (runFuel kayo_elab_syms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_syms env sigs cur ss s) (runFuel kayo_elab_syms_step __k) kayo_elab_symsOut.ret_elab_syms

theorem elab_syms_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_elab_syms_fuel (__k + 1) env sigs cur ss s = KayoProg.run (__kayo_body_elab_syms env sigs cur ss s) (runFuel kayo_elab_syms_step __k) := by
  unfold __kayo_fn_elab_syms_fuel
  rw [elab_syms_raw_succ]
  cases KayoProg.run (__kayo_body_elab_syms env sigs cur ss s) (runFuel kayo_elab_syms_step __k) <;> rfl

theorem elab_syms_dispatch (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_elab_syms_step __k (.call_elab_syms env sigs cur ss s) = tagOutcome kayo_elab_symsOut.ret_elab_syms (__kayo_fn_elab_syms_fuel __k env sigs cur ss s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_syms_raw_succ, elab_syms_succ]

theorem elab_syms_return_tag (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) (__out : kayo_elab_symsOut)
    (__h : runFuel kayo_elab_syms_step __k (.call_elab_syms env sigs cur ss s) = .ok __out) :
    ∃ __v : (Except String ((List KGrammarSym) × (VerifyEnv × Elab))), __out = .ret_elab_syms __v ∧ __kayo_fn_elab_syms_fuel __k env sigs cur ss s = .ok __v := by
  rw [elab_syms_dispatch] at __h
  cases __r : __kayo_fn_elab_syms_fuel __k env sigs cur ss s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_syms_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_syms (ε := ε) env sigs cur ss s) (runFuel kayo_elab_syms_step __k) =
      match __kayo_fn_elab_syms_fuel __k env sigs cur ss s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_syms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_syms_dispatch]
  cases __kayo_fn_elab_syms_fuel __k env sigs cur ss s <;> rfl

theorem elab_syms_request_run (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_syms (ε := Empty) env sigs cur ss s) (runFuel kayo_elab_syms_step __k) = __kayo_fn_elab_syms_fuel __k env sigs cur ss s := by
  unfold KayoProg.run
  rw [elab_syms_request_eval]
  cases __kayo_fn_elab_syms_fuel __k env sigs cur ss s <;> rfl


end KayoSpec

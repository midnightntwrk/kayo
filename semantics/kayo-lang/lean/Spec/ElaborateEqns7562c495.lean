module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem elab_grammar_zero (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    __kayo_fn_elab_grammar_fuel 0 env sigs cur ds = .timeout := rfl

theorem elab_grammar_raw_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    runFuel kayo_elab_grammar_step (__k + 1) (.call_elab_grammar env sigs cur ds) =
      tagOutcome kayo_elab_grammarOut.ret_elab_grammar (KayoProg.run (__kayo_body_elab_grammar env sigs cur ds) (runFuel kayo_elab_grammar_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_grammar env sigs cur ds) (runFuel kayo_elab_grammar_step __k) kayo_elab_grammarOut.ret_elab_grammar

theorem elab_grammar_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    __kayo_fn_elab_grammar_fuel (__k + 1) env sigs cur ds = KayoProg.run (__kayo_body_elab_grammar env sigs cur ds) (runFuel kayo_elab_grammar_step __k) := by
  unfold __kayo_fn_elab_grammar_fuel
  rw [elab_grammar_raw_succ]
  cases KayoProg.run (__kayo_body_elab_grammar env sigs cur ds) (runFuel kayo_elab_grammar_step __k) <;> rfl

theorem elab_grammar_dispatch (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    runFuel kayo_elab_grammar_step __k (.call_elab_grammar env sigs cur ds) = tagOutcome kayo_elab_grammarOut.ret_elab_grammar (__kayo_fn_elab_grammar_fuel __k env sigs cur ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_grammar_raw_succ, elab_grammar_succ]

theorem elab_grammar_return_tag (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) (__out : kayo_elab_grammarOut)
    (__h : runFuel kayo_elab_grammar_step __k (.call_elab_grammar env sigs cur ds) = .ok __out) :
    ∃ __v : (Except String (List KGrammarItemDecl)), __out = .ret_elab_grammar __v ∧ __kayo_fn_elab_grammar_fuel __k env sigs cur ds = .ok __v := by
  rw [elab_grammar_dispatch] at __h
  cases __r : __kayo_fn_elab_grammar_fuel __k env sigs cur ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_grammar_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    KayoProg.eval (__kayo_req_elab_grammar (ε := ε) env sigs cur ds) (runFuel kayo_elab_grammar_step __k) =
      match __kayo_fn_elab_grammar_fuel __k env sigs cur ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_grammar KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_grammar_dispatch]
  cases __kayo_fn_elab_grammar_fuel __k env sigs cur ds <;> rfl

theorem elab_grammar_request_run (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    KayoProg.run (__kayo_req_elab_grammar (ε := Empty) env sigs cur ds) (runFuel kayo_elab_grammar_step __k) = __kayo_fn_elab_grammar_fuel __k env sigs cur ds := by
  unfold KayoProg.run
  rw [elab_grammar_request_eval]
  cases __kayo_fn_elab_grammar_fuel __k env sigs cur ds <;> rfl


theorem elab_grammar_item_zero (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    __kayo_fn_elab_grammar_item_fuel 0 env sigs cur d = .timeout := rfl

theorem elab_grammar_item_raw_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    runFuel kayo_elab_grammar_step (__k + 1) (.call_elab_grammar_item env sigs cur d) =
      tagOutcome kayo_elab_grammarOut.ret_elab_grammar_item (KayoProg.run (__kayo_body_elab_grammar_item env sigs cur d) (runFuel kayo_elab_grammar_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_grammar_item env sigs cur d) (runFuel kayo_elab_grammar_step __k) kayo_elab_grammarOut.ret_elab_grammar_item

theorem elab_grammar_item_succ (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    __kayo_fn_elab_grammar_item_fuel (__k + 1) env sigs cur d = KayoProg.run (__kayo_body_elab_grammar_item env sigs cur d) (runFuel kayo_elab_grammar_step __k) := by
  unfold __kayo_fn_elab_grammar_item_fuel
  rw [elab_grammar_item_raw_succ]
  cases KayoProg.run (__kayo_body_elab_grammar_item env sigs cur d) (runFuel kayo_elab_grammar_step __k) <;> rfl

theorem elab_grammar_item_dispatch (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    runFuel kayo_elab_grammar_step __k (.call_elab_grammar_item env sigs cur d) = tagOutcome kayo_elab_grammarOut.ret_elab_grammar_item (__kayo_fn_elab_grammar_item_fuel __k env sigs cur d) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_grammar_item_raw_succ, elab_grammar_item_succ]

theorem elab_grammar_item_return_tag (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) (__out : kayo_elab_grammarOut)
    (__h : runFuel kayo_elab_grammar_step __k (.call_elab_grammar_item env sigs cur d) = .ok __out) :
    ∃ __v : (Except String KGrammarItemDecl), __out = .ret_elab_grammar_item __v ∧ __kayo_fn_elab_grammar_item_fuel __k env sigs cur d = .ok __v := by
  rw [elab_grammar_item_dispatch] at __h
  cases __r : __kayo_fn_elab_grammar_item_fuel __k env sigs cur d <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_grammar_item_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    KayoProg.eval (__kayo_req_elab_grammar_item (ε := ε) env sigs cur d) (runFuel kayo_elab_grammar_step __k) =
      match __kayo_fn_elab_grammar_item_fuel __k env sigs cur d with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_grammar_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_grammar_item_dispatch]
  cases __kayo_fn_elab_grammar_item_fuel __k env sigs cur d <;> rfl

theorem elab_grammar_item_request_run (__k : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    KayoProg.run (__kayo_req_elab_grammar_item (ε := Empty) env sigs cur d) (runFuel kayo_elab_grammar_step __k) = __kayo_fn_elab_grammar_item_fuel __k env sigs cur d := by
  unfold KayoProg.run
  rw [elab_grammar_item_request_eval]
  cases __kayo_fn_elab_grammar_item_fuel __k env sigs cur d <;> rfl


theorem settle_syms_zero (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_settle_syms_fuel 0 ss s = .timeout := rfl

theorem settle_syms_raw_succ (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_settle_syms_step (__k + 1) (.call_settle_syms ss s) =
      tagOutcome kayo_settle_symsOut.ret_settle_syms (KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) kayo_settle_symsOut.ret_settle_syms

theorem settle_syms_succ (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    __kayo_fn_settle_syms_fuel (__k + 1) ss s = KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) := by
  unfold __kayo_fn_settle_syms_fuel
  rw [settle_syms_raw_succ]
  cases KayoProg.run (__kayo_body_settle_syms ss s) (runFuel kayo_settle_syms_step __k) <;> rfl

theorem settle_syms_dispatch (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    runFuel kayo_settle_syms_step __k (.call_settle_syms ss s) = tagOutcome kayo_settle_symsOut.ret_settle_syms (__kayo_fn_settle_syms_fuel __k ss s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_syms_raw_succ, settle_syms_succ]

theorem settle_syms_return_tag (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) (__out : kayo_settle_symsOut)
    (__h : runFuel kayo_settle_syms_step __k (.call_settle_syms ss s) = .ok __out) :
    ∃ __v : (List KGrammarSym), __out = .ret_settle_syms __v ∧ __kayo_fn_settle_syms_fuel __k ss s = .ok __v := by
  rw [settle_syms_dispatch] at __h
  cases __r : __kayo_fn_settle_syms_fuel __k ss s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_syms_request_eval {ε : Type} (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_syms (ε := ε) ss s) (runFuel kayo_settle_syms_step __k) =
      match __kayo_fn_settle_syms_fuel __k ss s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_syms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_syms_dispatch]
  cases __kayo_fn_settle_syms_fuel __k ss s <;> rfl

theorem settle_syms_request_run (__k : Nat) (ss : (List KGrammarSym)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_syms (ε := Empty) ss s) (runFuel kayo_settle_syms_step __k) = __kayo_fn_settle_syms_fuel __k ss s := by
  unfold KayoProg.run
  rw [settle_syms_request_eval]
  cases __kayo_fn_settle_syms_fuel __k ss s <;> rfl


end KayoSpec

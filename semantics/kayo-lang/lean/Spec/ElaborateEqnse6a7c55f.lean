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


theorem joined_all_zero (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_joined_all_fuel 0 ts us s = .timeout := rfl

theorem joined_all_raw_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_joined_all_step (__k + 1) (.call_joined_all ts us s) =
      tagOutcome kayo_joined_allOut.ret_joined_all (KayoProg.run (__kayo_body_joined_all ts us s) (runFuel kayo_joined_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_joined_all ts us s) (runFuel kayo_joined_all_step __k) kayo_joined_allOut.ret_joined_all

theorem joined_all_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_joined_all_fuel (__k + 1) ts us s = KayoProg.run (__kayo_body_joined_all ts us s) (runFuel kayo_joined_all_step __k) := by
  unfold __kayo_fn_joined_all_fuel
  rw [joined_all_raw_succ]
  cases KayoProg.run (__kayo_body_joined_all ts us s) (runFuel kayo_joined_all_step __k) <;> rfl

theorem joined_all_dispatch (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_joined_all_step __k (.call_joined_all ts us s) = tagOutcome kayo_joined_allOut.ret_joined_all (__kayo_fn_joined_all_fuel __k ts us s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [joined_all_raw_succ, joined_all_succ]

theorem joined_all_return_tag (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) (__out : kayo_joined_allOut)
    (__h : runFuel kayo_joined_all_step __k (.call_joined_all ts us s) = .ok __out) :
    ∃ __v : (Except String ((List KType) × Elab)), __out = .ret_joined_all __v ∧ __kayo_fn_joined_all_fuel __k ts us s = .ok __v := by
  rw [joined_all_dispatch] at __h
  cases __r : __kayo_fn_joined_all_fuel __k ts us s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem joined_all_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_joined_all (ε := ε) ts us s) (runFuel kayo_joined_all_step __k) =
      match __kayo_fn_joined_all_fuel __k ts us s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_joined_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, joined_all_dispatch]
  cases __kayo_fn_joined_all_fuel __k ts us s <;> rfl

theorem joined_all_request_run (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_joined_all (ε := Empty) ts us s) (runFuel kayo_joined_all_step __k) = __kayo_fn_joined_all_fuel __k ts us s := by
  unfold KayoProg.run
  rw [joined_all_request_eval]
  cases __kayo_fn_joined_all_fuel __k ts us s <;> rfl


theorem joined_m9elaborate_zero (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_joined_m9elaborate_fuel 0 a0 b0 s = .timeout := rfl

theorem joined_m9elaborate_raw_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_joined_all_step (__k + 1) (.call_joined_m9elaborate a0 b0 s) =
      tagOutcome kayo_joined_allOut.ret_joined_m9elaborate (KayoProg.run (__kayo_body_joined_m9elaborate a0 b0 s) (runFuel kayo_joined_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_joined_m9elaborate a0 b0 s) (runFuel kayo_joined_all_step __k) kayo_joined_allOut.ret_joined_m9elaborate

theorem joined_m9elaborate_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_joined_m9elaborate_fuel (__k + 1) a0 b0 s = KayoProg.run (__kayo_body_joined_m9elaborate a0 b0 s) (runFuel kayo_joined_all_step __k) := by
  unfold __kayo_fn_joined_m9elaborate_fuel
  rw [joined_m9elaborate_raw_succ]
  cases KayoProg.run (__kayo_body_joined_m9elaborate a0 b0 s) (runFuel kayo_joined_all_step __k) <;> rfl

theorem joined_m9elaborate_dispatch (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_joined_all_step __k (.call_joined_m9elaborate a0 b0 s) = tagOutcome kayo_joined_allOut.ret_joined_m9elaborate (__kayo_fn_joined_m9elaborate_fuel __k a0 b0 s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [joined_m9elaborate_raw_succ, joined_m9elaborate_succ]

theorem joined_m9elaborate_return_tag (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) (__out : kayo_joined_allOut)
    (__h : runFuel kayo_joined_all_step __k (.call_joined_m9elaborate a0 b0 s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_joined_m9elaborate __v ∧ __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s = .ok __v := by
  rw [joined_m9elaborate_dispatch] at __h
  cases __r : __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem joined_m9elaborate_request_eval {ε : Type} (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_joined_m9elaborate (ε := ε) a0 b0 s) (runFuel kayo_joined_all_step __k) =
      match __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_joined_m9elaborate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, joined_m9elaborate_dispatch]
  cases __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s <;> rfl

theorem joined_m9elaborate_request_run (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.run (__kayo_req_joined_m9elaborate (ε := Empty) a0 b0 s) (runFuel kayo_joined_all_step __k) = __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s := by
  unfold KayoProg.run
  rw [joined_m9elaborate_request_eval]
  cases __kayo_fn_joined_m9elaborate_fuel __k a0 b0 s <;> rfl


end KayoSpec

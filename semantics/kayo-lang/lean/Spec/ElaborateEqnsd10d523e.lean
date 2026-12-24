module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem type_text_zero (t : KType) :
    __kayo_fn_type_text_fuel 0 t = .timeout := rfl

theorem type_text_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_type_text_step (__k + 1) (.call_type_text t) =
      tagOutcome kayo_type_textOut.ret_type_text (KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) kayo_type_textOut.ret_type_text

theorem type_text_succ (__k : Nat) (t : KType) :
    __kayo_fn_type_text_fuel (__k + 1) t = KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) := by
  unfold __kayo_fn_type_text_fuel
  rw [type_text_raw_succ]
  cases KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) <;> rfl

theorem type_text_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_type_text_step __k (.call_type_text t) = tagOutcome kayo_type_textOut.ret_type_text (__kayo_fn_type_text_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_text_raw_succ, type_text_succ]

theorem type_text_return_tag (__k : Nat) (t : KType) (__out : kayo_type_textOut)
    (__h : runFuel kayo_type_text_step __k (.call_type_text t) = .ok __out) :
    ∃ __v : String, __out = .ret_type_text __v ∧ __kayo_fn_type_text_fuel __k t = .ok __v := by
  rw [type_text_dispatch] at __h
  cases __r : __kayo_fn_type_text_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_text_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_type_text (ε := ε) t) (runFuel kayo_type_text_step __k) =
      match __kayo_fn_type_text_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_text KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_text_dispatch]
  cases __kayo_fn_type_text_fuel __k t <;> rfl

theorem type_text_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_type_text (ε := Empty) t) (runFuel kayo_type_text_step __k) = __kayo_fn_type_text_fuel __k t := by
  unfold KayoProg.run
  rw [type_text_request_eval]
  cases __kayo_fn_type_text_fuel __k t <;> rfl


theorem types_text_zero (ts : (List KType)) :
    __kayo_fn_types_text_fuel 0 ts = .timeout := rfl

theorem types_text_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_type_text_step (__k + 1) (.call_types_text ts) =
      tagOutcome kayo_type_textOut.ret_types_text (KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) kayo_type_textOut.ret_types_text

theorem types_text_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_types_text_fuel (__k + 1) ts = KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) := by
  unfold __kayo_fn_types_text_fuel
  rw [types_text_raw_succ]
  cases KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) <;> rfl

theorem types_text_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_type_text_step __k (.call_types_text ts) = tagOutcome kayo_type_textOut.ret_types_text (__kayo_fn_types_text_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_text_raw_succ, types_text_succ]

theorem types_text_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_type_textOut)
    (__h : runFuel kayo_type_text_step __k (.call_types_text ts) = .ok __out) :
    ∃ __v : String, __out = .ret_types_text __v ∧ __kayo_fn_types_text_fuel __k ts = .ok __v := by
  rw [types_text_dispatch] at __h
  cases __r : __kayo_fn_types_text_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_text_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_types_text (ε := ε) ts) (runFuel kayo_type_text_step __k) =
      match __kayo_fn_types_text_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_text KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_text_dispatch]
  cases __kayo_fn_types_text_fuel __k ts <;> rfl

theorem types_text_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_types_text (ε := Empty) ts) (runFuel kayo_type_text_step __k) = __kayo_fn_types_text_fuel __k ts := by
  unfold KayoProg.run
  rw [types_text_request_eval]
  cases __kayo_fn_types_text_fuel __k ts <;> rfl


theorem settle_body_zero (b : KRuleBody) (s : Elab) :
    __kayo_fn_settle_body_fuel 0 b s = .timeout := rfl

theorem settle_body_raw_succ (__k : Nat) (b : KRuleBody) (s : Elab) :
    runFuel kayo_settle_body_step (__k + 1) (.call_settle_body b s) =
      tagOutcome kayo_settle_bodyOut.ret_settle_body (KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) kayo_settle_bodyOut.ret_settle_body

theorem settle_body_succ (__k : Nat) (b : KRuleBody) (s : Elab) :
    __kayo_fn_settle_body_fuel (__k + 1) b s = KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) := by
  unfold __kayo_fn_settle_body_fuel
  rw [settle_body_raw_succ]
  cases KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) <;> rfl

theorem settle_body_dispatch (__k : Nat) (b : KRuleBody) (s : Elab) :
    runFuel kayo_settle_body_step __k (.call_settle_body b s) = tagOutcome kayo_settle_bodyOut.ret_settle_body (__kayo_fn_settle_body_fuel __k b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_body_raw_succ, settle_body_succ]

theorem settle_body_return_tag (__k : Nat) (b : KRuleBody) (s : Elab) (__out : kayo_settle_bodyOut)
    (__h : runFuel kayo_settle_body_step __k (.call_settle_body b s) = .ok __out) :
    ∃ __v : KRuleBody, __out = .ret_settle_body __v ∧ __kayo_fn_settle_body_fuel __k b s = .ok __v := by
  rw [settle_body_dispatch] at __h
  cases __r : __kayo_fn_settle_body_fuel __k b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_body_request_eval {ε : Type} (__k : Nat) (b : KRuleBody) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_body (ε := ε) b s) (runFuel kayo_settle_body_step __k) =
      match __kayo_fn_settle_body_fuel __k b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_body_dispatch]
  cases __kayo_fn_settle_body_fuel __k b s <;> rfl

theorem settle_body_request_run (__k : Nat) (b : KRuleBody) (s : Elab) :
    KayoProg.run (__kayo_req_settle_body (ε := Empty) b s) (runFuel kayo_settle_body_step __k) = __kayo_fn_settle_body_fuel __k b s := by
  unfold KayoProg.run
  rw [settle_body_request_eval]
  cases __kayo_fn_settle_body_fuel __k b s <;> rfl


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


end KayoSpec

module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rhs_parts_zero (r : KGrammarRhs) :
    __kayo_fn_rhs_parts_fuel 0 r = .timeout := rfl

theorem rhs_parts_raw_succ (__k : Nat) (r : KGrammarRhs) :
    runFuel kayo_rhs_parts_step (__k + 1) (.call_rhs_parts r) =
      tagOutcome kayo_rhs_partsOut.ret_rhs_parts (KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) kayo_rhs_partsOut.ret_rhs_parts

theorem rhs_parts_succ (__k : Nat) (r : KGrammarRhs) :
    __kayo_fn_rhs_parts_fuel (__k + 1) r = KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) := by
  unfold __kayo_fn_rhs_parts_fuel
  rw [rhs_parts_raw_succ]
  cases KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) <;> rfl

theorem rhs_parts_dispatch (__k : Nat) (r : KGrammarRhs) :
    runFuel kayo_rhs_parts_step __k (.call_rhs_parts r) = tagOutcome kayo_rhs_partsOut.ret_rhs_parts (__kayo_fn_rhs_parts_fuel __k r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rhs_parts_raw_succ, rhs_parts_succ]

theorem rhs_parts_return_tag (__k : Nat) (r : KGrammarRhs) (__out : kayo_rhs_partsOut)
    (__h : runFuel kayo_rhs_parts_step __k (.call_rhs_parts r) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_rhs_parts __v ∧ __kayo_fn_rhs_parts_fuel __k r = .ok __v := by
  rw [rhs_parts_dispatch] at __h
  cases __r : __kayo_fn_rhs_parts_fuel __k r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rhs_parts_request_eval {ε : Type} (__k : Nat) (r : KGrammarRhs) :
    KayoProg.eval (__kayo_req_rhs_parts (ε := ε) r) (runFuel kayo_rhs_parts_step __k) =
      match __kayo_fn_rhs_parts_fuel __k r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rhs_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rhs_parts_dispatch]
  cases __kayo_fn_rhs_parts_fuel __k r <;> rfl

theorem rhs_parts_request_run (__k : Nat) (r : KGrammarRhs) :
    KayoProg.run (__kayo_req_rhs_parts (ε := Empty) r) (runFuel kayo_rhs_parts_step __k) = __kayo_fn_rhs_parts_fuel __k r := by
  unfold KayoProg.run
  rw [rhs_parts_request_eval]
  cases __kayo_fn_rhs_parts_fuel __k r <;> rfl


theorem resolve_in_zero (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_resolve_in_fuel 0 t solved = .timeout := rfl

theorem resolve_in_raw_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_resolve_in_step (__k + 1) (.call_resolve_in t solved) =
      tagOutcome kayo_resolve_inOut.ret_resolve_in (KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) kayo_resolve_inOut.ret_resolve_in

theorem resolve_in_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_resolve_in_fuel (__k + 1) t solved = KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) := by
  unfold __kayo_fn_resolve_in_fuel
  rw [resolve_in_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_in t solved) (runFuel kayo_resolve_in_step __k) <;> rfl

theorem resolve_in_dispatch (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_resolve_in_step __k (.call_resolve_in t solved) = tagOutcome kayo_resolve_inOut.ret_resolve_in (__kayo_fn_resolve_in_fuel __k t solved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_in_raw_succ, resolve_in_succ]

theorem resolve_in_return_tag (__k : Nat) (t : KType) (solved : (KayoMap String KType)) (__out : kayo_resolve_inOut)
    (__h : runFuel kayo_resolve_in_step __k (.call_resolve_in t solved) = .ok __out) :
    ∃ __v : KType, __out = .ret_resolve_in __v ∧ __kayo_fn_resolve_in_fuel __k t solved = .ok __v := by
  rw [resolve_in_dispatch] at __h
  cases __r : __kayo_fn_resolve_in_fuel __k t solved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_in_request_eval {ε : Type} (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_resolve_in (ε := ε) t solved) (runFuel kayo_resolve_in_step __k) =
      match __kayo_fn_resolve_in_fuel __k t solved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_in_dispatch]
  cases __kayo_fn_resolve_in_fuel __k t solved <;> rfl

theorem resolve_in_request_run (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_resolve_in (ε := Empty) t solved) (runFuel kayo_resolve_in_step __k) = __kayo_fn_resolve_in_fuel __k t solved := by
  unfold KayoProg.run
  rw [resolve_in_request_eval]
  cases __kayo_fn_resolve_in_fuel __k t solved <;> rfl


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


theorem bounded_inits_zero (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    __kayo_fn_bounded_inits_fuel 0 ps ts s = .timeout := rfl

theorem bounded_inits_raw_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    runFuel kayo_bounded_inits_step (__k + 1) (.call_bounded_inits ps ts s) =
      tagOutcome kayo_bounded_initsOut.ret_bounded_inits (KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) kayo_bounded_initsOut.ret_bounded_inits

theorem bounded_inits_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    __kayo_fn_bounded_inits_fuel (__k + 1) ps ts s = KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) := by
  unfold __kayo_fn_bounded_inits_fuel
  rw [bounded_inits_raw_succ]
  cases KayoProg.run (__kayo_body_bounded_inits ps ts s) (runFuel kayo_bounded_inits_step __k) <;> rfl

theorem bounded_inits_dispatch (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    runFuel kayo_bounded_inits_step __k (.call_bounded_inits ps ts s) = tagOutcome kayo_bounded_initsOut.ret_bounded_inits (__kayo_fn_bounded_inits_fuel __k ps ts s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bounded_inits_raw_succ, bounded_inits_succ]

theorem bounded_inits_return_tag (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) (__out : kayo_bounded_initsOut)
    (__h : runFuel kayo_bounded_inits_step __k (.call_bounded_inits ps ts s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_bounded_inits __v ∧ __kayo_fn_bounded_inits_fuel __k ps ts s = .ok __v := by
  rw [bounded_inits_dispatch] at __h
  cases __r : __kayo_fn_bounded_inits_fuel __k ps ts s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bounded_inits_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_bounded_inits (ε := ε) ps ts s) (runFuel kayo_bounded_inits_step __k) =
      match __kayo_fn_bounded_inits_fuel __k ps ts s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bounded_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bounded_inits_dispatch]
  cases __kayo_fn_bounded_inits_fuel __k ps ts s <;> rfl

theorem bounded_inits_request_run (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_bounded_inits (ε := Empty) ps ts s) (runFuel kayo_bounded_inits_step __k) = __kayo_fn_bounded_inits_fuel __k ps ts s := by
  unfold KayoProg.run
  rw [bounded_inits_request_eval]
  cases __kayo_fn_bounded_inits_fuel __k ps ts s <;> rfl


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

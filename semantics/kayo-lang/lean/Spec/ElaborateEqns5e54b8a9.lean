module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem declare_unsupported_zero (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_declare_unsupported_fuel 0 env es = .timeout := rfl

theorem declare_unsupported_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_declare_unsupported_step (__k + 1) (.call_declare_unsupported env es) =
      tagOutcome kayo_declare_unsupportedOut.ret_declare_unsupported (KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) kayo_declare_unsupportedOut.ret_declare_unsupported

theorem declare_unsupported_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_declare_unsupported_fuel (__k + 1) env es = KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) := by
  unfold __kayo_fn_declare_unsupported_fuel
  rw [declare_unsupported_raw_succ]
  cases KayoProg.run (__kayo_body_declare_unsupported env es) (runFuel kayo_declare_unsupported_step __k) <;> rfl

theorem declare_unsupported_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_declare_unsupported_step __k (.call_declare_unsupported env es) = tagOutcome kayo_declare_unsupportedOut.ret_declare_unsupported (__kayo_fn_declare_unsupported_fuel __k env es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [declare_unsupported_raw_succ, declare_unsupported_succ]

theorem declare_unsupported_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (__out : kayo_declare_unsupportedOut)
    (__h : runFuel kayo_declare_unsupported_step __k (.call_declare_unsupported env es) = .ok __out) :
    ∃ __v : VerifyEnv, __out = .ret_declare_unsupported __v ∧ __kayo_fn_declare_unsupported_fuel __k env es = .ok __v := by
  rw [declare_unsupported_dispatch] at __h
  cases __r : __kayo_fn_declare_unsupported_fuel __k env es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem declare_unsupported_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_declare_unsupported (ε := ε) env es) (runFuel kayo_declare_unsupported_step __k) =
      match __kayo_fn_declare_unsupported_fuel __k env es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_declare_unsupported KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, declare_unsupported_dispatch]
  cases __kayo_fn_declare_unsupported_fuel __k env es <;> rfl

theorem declare_unsupported_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_declare_unsupported (ε := Empty) env es) (runFuel kayo_declare_unsupported_step __k) = __kayo_fn_declare_unsupported_fuel __k env es := by
  unfold KayoProg.run
  rw [declare_unsupported_request_eval]
  cases __kayo_fn_declare_unsupported_fuel __k env es <;> rfl


theorem elab_state_zero (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    __kayo_fn_elab_state_fuel 0 env m st s = .timeout := rfl

theorem elab_state_raw_succ (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    runFuel kayo_elab_state_step (__k + 1) (.call_elab_state env m st s) =
      tagOutcome kayo_elab_stateOut.ret_elab_state (KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) kayo_elab_stateOut.ret_elab_state

theorem elab_state_succ (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    __kayo_fn_elab_state_fuel (__k + 1) env m st s = KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) := by
  unfold __kayo_fn_elab_state_fuel
  rw [elab_state_raw_succ]
  cases KayoProg.run (__kayo_body_elab_state env m st s) (runFuel kayo_elab_state_step __k) <;> rfl

theorem elab_state_dispatch (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    runFuel kayo_elab_state_step __k (.call_elab_state env m st s) = tagOutcome kayo_elab_stateOut.ret_elab_state (__kayo_fn_elab_state_fuel __k env m st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_state_raw_succ, elab_state_succ]

theorem elab_state_return_tag (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) (__out : kayo_elab_stateOut)
    (__h : runFuel kayo_elab_state_step __k (.call_elab_state env m st s) = .ok __out) :
    ∃ __v : (Except String (KStateExpr × Elab)), __out = .ret_elab_state __v ∧ __kayo_fn_elab_state_fuel __k env m st s = .ok __v := by
  rw [elab_state_dispatch] at __h
  cases __r : __kayo_fn_elab_state_fuel __k env m st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_state_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_state (ε := ε) env m st s) (runFuel kayo_elab_state_step __k) =
      match __kayo_fn_elab_state_fuel __k env m st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_state KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_state_dispatch]
  cases __kayo_fn_elab_state_fuel __k env m st s <;> rfl

theorem elab_state_request_run (__k : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    KayoProg.run (__kayo_req_elab_state (ε := Empty) env m st s) (runFuel kayo_elab_state_step __k) = __kayo_fn_elab_state_fuel __k env m st s := by
  unfold KayoProg.run
  rw [elab_state_request_eval]
  cases __kayo_fn_elab_state_fuel __k env m st s <;> rfl


theorem elab_state_arms_zero (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    __kayo_fn_elab_state_arms_fuel 0 env m arms rows x t s = .timeout := rfl

theorem elab_state_arms_raw_succ (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    runFuel kayo_elab_state_step (__k + 1) (.call_elab_state_arms env m arms rows x t s) =
      tagOutcome kayo_elab_stateOut.ret_elab_state_arms (KayoProg.run (__kayo_body_elab_state_arms env m arms rows x t s) (runFuel kayo_elab_state_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_state_arms env m arms rows x t s) (runFuel kayo_elab_state_step __k) kayo_elab_stateOut.ret_elab_state_arms

theorem elab_state_arms_succ (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    __kayo_fn_elab_state_arms_fuel (__k + 1) env m arms rows x t s = KayoProg.run (__kayo_body_elab_state_arms env m arms rows x t s) (runFuel kayo_elab_state_step __k) := by
  unfold __kayo_fn_elab_state_arms_fuel
  rw [elab_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_elab_state_arms env m arms rows x t s) (runFuel kayo_elab_state_step __k) <;> rfl

theorem elab_state_arms_dispatch (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    runFuel kayo_elab_state_step __k (.call_elab_state_arms env m arms rows x t s) = tagOutcome kayo_elab_stateOut.ret_elab_state_arms (__kayo_fn_elab_state_arms_fuel __k env m arms rows x t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_state_arms_raw_succ, elab_state_arms_succ]

theorem elab_state_arms_return_tag (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) (__out : kayo_elab_stateOut)
    (__h : runFuel kayo_elab_state_step __k (.call_elab_state_arms env m arms rows x t s) = .ok __out) :
    ∃ __v : (Except String ((List KStateMatchArm) × Elab)), __out = .ret_elab_state_arms __v ∧ __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s = .ok __v := by
  rw [elab_state_arms_dispatch] at __h
  cases __r : __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_state_arms_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_state_arms (ε := ε) env m arms rows x t s) (runFuel kayo_elab_state_step __k) =
      match __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_state_arms_dispatch]
  cases __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s <;> rfl

theorem elab_state_arms_request_run (__k : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    KayoProg.run (__kayo_req_elab_state_arms (ε := Empty) env m arms rows x t s) (runFuel kayo_elab_state_step __k) = __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s := by
  unfold KayoProg.run
  rw [elab_state_arms_request_eval]
  cases __kayo_fn_elab_state_arms_fuel __k env m arms rows x t s <;> rfl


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

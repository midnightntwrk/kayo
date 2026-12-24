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


theorem unify_zero (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_unify_fuel 0 a0 b0 s = .timeout := rfl

theorem unify_raw_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_unify_step (__k + 1) (.call_unify a0 b0 s) =
      tagOutcome kayo_unifyOut.ret_unify (KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_unify_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify a0 b0 s) (runFuel kayo_unify_step __k) kayo_unifyOut.ret_unify

theorem unify_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_unify_fuel (__k + 1) a0 b0 s = KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_unify_step __k) := by
  unfold __kayo_fn_unify_fuel
  rw [unify_raw_succ]
  cases KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_unify_step __k) <;> rfl

theorem unify_dispatch (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_unify_step __k (.call_unify a0 b0 s) = tagOutcome kayo_unifyOut.ret_unify (__kayo_fn_unify_fuel __k a0 b0 s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_raw_succ, unify_succ]

theorem unify_return_tag (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) (__out : kayo_unifyOut)
    (__h : runFuel kayo_unify_step __k (.call_unify a0 b0 s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_unify __v ∧ __kayo_fn_unify_fuel __k a0 b0 s = .ok __v := by
  rw [unify_dispatch] at __h
  cases __r : __kayo_fn_unify_fuel __k a0 b0 s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_request_eval {ε : Type} (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_unify (ε := ε) a0 b0 s) (runFuel kayo_unify_step __k) =
      match __kayo_fn_unify_fuel __k a0 b0 s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_dispatch]
  cases __kayo_fn_unify_fuel __k a0 b0 s <;> rfl

theorem unify_request_run (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.run (__kayo_req_unify (ε := Empty) a0 b0 s) (runFuel kayo_unify_step __k) = __kayo_fn_unify_fuel __k a0 b0 s := by
  unfold KayoProg.run
  rw [unify_request_eval]
  cases __kayo_fn_unify_fuel __k a0 b0 s <;> rfl


theorem unify_all_zero (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_all_fuel 0 ts us s = .timeout := rfl

theorem unify_all_raw_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_unify_step (__k + 1) (.call_unify_all ts us s) =
      tagOutcome kayo_unifyOut.ret_unify_all (KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_unify_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_all ts us s) (runFuel kayo_unify_step __k) kayo_unifyOut.ret_unify_all

theorem unify_all_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_all_fuel (__k + 1) ts us s = KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_unify_step __k) := by
  unfold __kayo_fn_unify_all_fuel
  rw [unify_all_raw_succ]
  cases KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_unify_step __k) <;> rfl

theorem unify_all_dispatch (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_unify_step __k (.call_unify_all ts us s) = tagOutcome kayo_unifyOut.ret_unify_all (__kayo_fn_unify_all_fuel __k ts us s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_all_raw_succ, unify_all_succ]

theorem unify_all_return_tag (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) (__out : kayo_unifyOut)
    (__h : runFuel kayo_unify_step __k (.call_unify_all ts us s) = .ok __out) :
    ∃ __v : (Except String ((List KType) × Elab)), __out = .ret_unify_all __v ∧ __kayo_fn_unify_all_fuel __k ts us s = .ok __v := by
  rw [unify_all_dispatch] at __h
  cases __r : __kayo_fn_unify_all_fuel __k ts us s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_all_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_all (ε := ε) ts us s) (runFuel kayo_unify_step __k) =
      match __kayo_fn_unify_all_fuel __k ts us s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_all_dispatch]
  cases __kayo_fn_unify_all_fuel __k ts us s <;> rfl

theorem unify_all_request_run (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_unify_all (ε := Empty) ts us s) (runFuel kayo_unify_step __k) = __kayo_fn_unify_all_fuel __k ts us s := by
  unfold KayoProg.run
  rw [unify_all_request_eval]
  cases __kayo_fn_unify_all_fuel __k ts us s <;> rfl


theorem unify_formers_zero (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_formers_fuel 0 a b s = .timeout := rfl

theorem unify_formers_raw_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_unify_step (__k + 1) (.call_unify_formers a b s) =
      tagOutcome kayo_unifyOut.ret_unify_formers (KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_unify_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_formers a b s) (runFuel kayo_unify_step __k) kayo_unifyOut.ret_unify_formers

theorem unify_formers_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_formers_fuel (__k + 1) a b s = KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_unify_step __k) := by
  unfold __kayo_fn_unify_formers_fuel
  rw [unify_formers_raw_succ]
  cases KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_unify_step __k) <;> rfl

theorem unify_formers_dispatch (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_unify_step __k (.call_unify_formers a b s) = tagOutcome kayo_unifyOut.ret_unify_formers (__kayo_fn_unify_formers_fuel __k a b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_formers_raw_succ, unify_formers_succ]

theorem unify_formers_return_tag (__k : Nat) (a : KType) (b : KType) (s : Elab) (__out : kayo_unifyOut)
    (__h : runFuel kayo_unify_step __k (.call_unify_formers a b s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_unify_formers __v ∧ __kayo_fn_unify_formers_fuel __k a b s = .ok __v := by
  rw [unify_formers_dispatch] at __h
  cases __r : __kayo_fn_unify_formers_fuel __k a b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_formers_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_formers (ε := ε) a b s) (runFuel kayo_unify_step __k) =
      match __kayo_fn_unify_formers_fuel __k a b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_formers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_formers_dispatch]
  cases __kayo_fn_unify_formers_fuel __k a b s <;> rfl

theorem unify_formers_request_run (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.run (__kayo_req_unify_formers (ε := Empty) a b s) (runFuel kayo_unify_step __k) = __kayo_fn_unify_formers_fuel __k a b s := by
  unfold KayoProg.run
  rw [unify_formers_request_eval]
  cases __kayo_fn_unify_formers_fuel __k a b s <;> rfl


end KayoSpec

module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cd_undecided_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cd_undecided_fuel 0 th p = .timeout := rfl

theorem cd_undecided_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cd_undecided_step (__k + 1) (.call_cd_undecided th p) =
      tagOutcome kayo_cd_undecidedOut.ret_cd_undecided (KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) kayo_cd_undecidedOut.ret_cd_undecided

theorem cd_undecided_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cd_undecided_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) := by
  unfold __kayo_fn_cd_undecided_fuel
  rw [cd_undecided_raw_succ]
  cases KayoProg.run (__kayo_body_cd_undecided th p) (runFuel kayo_cd_undecided_step __k) <;> rfl

theorem cd_undecided_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cd_undecided_step __k (.call_cd_undecided th p) = tagOutcome kayo_cd_undecidedOut.ret_cd_undecided (__kayo_fn_cd_undecided_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cd_undecided_raw_succ, cd_undecided_succ]

theorem cd_undecided_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cd_undecidedOut)
    (__h : runFuel kayo_cd_undecided_step __k (.call_cd_undecided th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cd_undecided __v ∧ __kayo_fn_cd_undecided_fuel __k th p = .ok __v := by
  rw [cd_undecided_dispatch] at __h
  cases __r : __kayo_fn_cd_undecided_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cd_undecided_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cd_undecided (ε := ε) th p) (runFuel kayo_cd_undecided_step __k) =
      match __kayo_fn_cd_undecided_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cd_undecided KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cd_undecided_dispatch]
  cases __kayo_fn_cd_undecided_fuel __k th p <;> rfl

theorem cd_undecided_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cd_undecided (ε := Empty) th p) (runFuel kayo_cd_undecided_step __k) = __kayo_fn_cd_undecided_fuel __k th p := by
  unfold KayoProg.run
  rw [cd_undecided_request_eval]
  cases __kayo_fn_cd_undecided_fuel __k th p <;> rfl


theorem cn_term_vars_zero (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_cn_term_vars_fuel 0 p acc = .timeout := rfl

theorem cn_term_vars_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_cn_term_vars_step (__k + 1) (.call_cn_term_vars p acc) =
      tagOutcome kayo_cn_term_varsOut.ret_cn_term_vars (KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) kayo_cn_term_varsOut.ret_cn_term_vars

theorem cn_term_vars_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_cn_term_vars_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) := by
  unfold __kayo_fn_cn_term_vars_fuel
  rw [cn_term_vars_raw_succ]
  cases KayoProg.run (__kayo_body_cn_term_vars p acc) (runFuel kayo_cn_term_vars_step __k) <;> rfl

theorem cn_term_vars_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_cn_term_vars_step __k (.call_cn_term_vars p acc) = tagOutcome kayo_cn_term_varsOut.ret_cn_term_vars (__kayo_fn_cn_term_vars_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_term_vars_raw_succ, cn_term_vars_succ]

theorem cn_term_vars_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) (__out : kayo_cn_term_varsOut)
    (__h : runFuel kayo_cn_term_vars_step __k (.call_cn_term_vars p acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_cn_term_vars __v ∧ __kayo_fn_cn_term_vars_fuel __k p acc = .ok __v := by
  rw [cn_term_vars_dispatch] at __h
  cases __r : __kayo_fn_cn_term_vars_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_term_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_cn_term_vars (ε := ε) p acc) (runFuel kayo_cn_term_vars_step __k) =
      match __kayo_fn_cn_term_vars_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_term_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_term_vars_dispatch]
  cases __kayo_fn_cn_term_vars_fuel __k p acc <;> rfl

theorem cn_term_vars_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_cn_term_vars (ε := Empty) p acc) (runFuel kayo_cn_term_vars_step __k) = __kayo_fn_cn_term_vars_fuel __k p acc := by
  unfold KayoProg.run
  rw [cn_term_vars_request_eval]
  cases __kayo_fn_cn_term_vars_fuel __k p acc <;> rfl


theorem cn_hooked_in_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_hooked_in_fuel 0 th p = .timeout := rfl

theorem cn_hooked_in_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_hooked_in_step (__k + 1) (.call_cn_hooked_in th p) =
      tagOutcome kayo_cn_hooked_inOut.ret_cn_hooked_in (KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) kayo_cn_hooked_inOut.ret_cn_hooked_in

theorem cn_hooked_in_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_hooked_in_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) := by
  unfold __kayo_fn_cn_hooked_in_fuel
  rw [cn_hooked_in_raw_succ]
  cases KayoProg.run (__kayo_body_cn_hooked_in th p) (runFuel kayo_cn_hooked_in_step __k) <;> rfl

theorem cn_hooked_in_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_hooked_in_step __k (.call_cn_hooked_in th p) = tagOutcome kayo_cn_hooked_inOut.ret_cn_hooked_in (__kayo_fn_cn_hooked_in_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_hooked_in_raw_succ, cn_hooked_in_succ]

theorem cn_hooked_in_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_hooked_inOut)
    (__h : runFuel kayo_cn_hooked_in_step __k (.call_cn_hooked_in th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_hooked_in __v ∧ __kayo_fn_cn_hooked_in_fuel __k th p = .ok __v := by
  rw [cn_hooked_in_dispatch] at __h
  cases __r : __kayo_fn_cn_hooked_in_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_hooked_in_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_hooked_in (ε := ε) th p) (runFuel kayo_cn_hooked_in_step __k) =
      match __kayo_fn_cn_hooked_in_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_hooked_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_hooked_in_dispatch]
  cases __kayo_fn_cn_hooked_in_fuel __k th p <;> rfl

theorem cn_hooked_in_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_hooked_in (ε := Empty) th p) (runFuel kayo_cn_hooked_in_step __k) = __kayo_fn_cn_hooked_in_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_hooked_in_request_eval]
  cases __kayo_fn_cn_hooked_in_fuel __k th p <;> rfl


theorem unsure_calls_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_calls_fuel 0 th p = .timeout := rfl

theorem unsure_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_calls_step (__k + 1) (.call_unsure_calls th p) =
      tagOutcome kayo_unsure_callsOut.ret_unsure_calls (KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) kayo_unsure_callsOut.ret_unsure_calls

theorem unsure_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_calls_fuel (__k + 1) th p = KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) := by
  unfold __kayo_fn_unsure_calls_fuel
  rw [unsure_calls_raw_succ]
  cases KayoProg.run (__kayo_body_unsure_calls th p) (runFuel kayo_unsure_calls_step __k) <;> rfl

theorem unsure_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_calls_step __k (.call_unsure_calls th p) = tagOutcome kayo_unsure_callsOut.ret_unsure_calls (__kayo_fn_unsure_calls_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsure_calls_raw_succ, unsure_calls_succ]

theorem unsure_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_unsure_callsOut)
    (__h : runFuel kayo_unsure_calls_step __k (.call_unsure_calls th p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_unsure_calls __v ∧ __kayo_fn_unsure_calls_fuel __k th p = .ok __v := by
  rw [unsure_calls_dispatch] at __h
  cases __r : __kayo_fn_unsure_calls_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsure_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unsure_calls (ε := ε) th p) (runFuel kayo_unsure_calls_step __k) =
      match __kayo_fn_unsure_calls_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsure_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsure_calls_dispatch]
  cases __kayo_fn_unsure_calls_fuel __k th p <;> rfl

theorem unsure_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_unsure_calls (ε := Empty) th p) (runFuel kayo_unsure_calls_step __k) = __kayo_fn_unsure_calls_fuel __k th p := by
  unfold KayoProg.run
  rw [unsure_calls_request_eval]
  cases __kayo_fn_unsure_calls_fuel __k th p <;> rfl


end KayoSpec

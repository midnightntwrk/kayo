module
public import Spec.Endform

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ef_renamed_zero (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_ef_renamed_fuel 0 names bound p = .timeout := rfl

theorem ef_renamed_raw_succ (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_ef_renamed_step (__k + 1) (.call_ef_renamed names bound p) =
      tagOutcome kayo_ef_renamedOut.ret_ef_renamed (KayoProg.run (__kayo_body_ef_renamed names bound p) (runFuel kayo_ef_renamed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ef_renamed names bound p) (runFuel kayo_ef_renamed_step __k) kayo_ef_renamedOut.ret_ef_renamed

theorem ef_renamed_succ (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_ef_renamed_fuel (__k + 1) names bound p = KayoProg.run (__kayo_body_ef_renamed names bound p) (runFuel kayo_ef_renamed_step __k) := by
  unfold __kayo_fn_ef_renamed_fuel
  rw [ef_renamed_raw_succ]
  cases KayoProg.run (__kayo_body_ef_renamed names bound p) (runFuel kayo_ef_renamed_step __k) <;> rfl

theorem ef_renamed_dispatch (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_ef_renamed_step __k (.call_ef_renamed names bound p) = tagOutcome kayo_ef_renamedOut.ret_ef_renamed (__kayo_fn_ef_renamed_fuel __k names bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ef_renamed_raw_succ, ef_renamed_succ]

theorem ef_renamed_return_tag (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) (__out : kayo_ef_renamedOut)
    (__h : runFuel kayo_ef_renamed_step __k (.call_ef_renamed names bound p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_ef_renamed __v ∧ __kayo_fn_ef_renamed_fuel __k names bound p = .ok __v := by
  rw [ef_renamed_dispatch] at __h
  cases __r : __kayo_fn_ef_renamed_fuel __k names bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ef_renamed_request_eval {ε : Type} (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_ef_renamed (ε := ε) names bound p) (runFuel kayo_ef_renamed_step __k) =
      match __kayo_fn_ef_renamed_fuel __k names bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ef_renamed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ef_renamed_dispatch]
  cases __kayo_fn_ef_renamed_fuel __k names bound p <;> rfl

theorem ef_renamed_request_run (__k : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_ef_renamed (ε := Empty) names bound p) (runFuel kayo_ef_renamed_step __k) = __kayo_fn_ef_renamed_fuel __k names bound p := by
  unfold KayoProg.run
  rw [ef_renamed_request_eval]
  cases __kayo_fn_ef_renamed_fuel __k names bound p <;> rfl


theorem ef_binders_zero (p : KorePattern) (acc : (List String)) :
    __kayo_fn_ef_binders_fuel 0 p acc = .timeout := rfl

theorem ef_binders_raw_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_ef_binders_step (__k + 1) (.call_ef_binders p acc) =
      tagOutcome kayo_ef_bindersOut.ret_ef_binders (KayoProg.run (__kayo_body_ef_binders p acc) (runFuel kayo_ef_binders_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ef_binders p acc) (runFuel kayo_ef_binders_step __k) kayo_ef_bindersOut.ret_ef_binders

theorem ef_binders_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_ef_binders_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_ef_binders p acc) (runFuel kayo_ef_binders_step __k) := by
  unfold __kayo_fn_ef_binders_fuel
  rw [ef_binders_raw_succ]
  cases KayoProg.run (__kayo_body_ef_binders p acc) (runFuel kayo_ef_binders_step __k) <;> rfl

theorem ef_binders_dispatch (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_ef_binders_step __k (.call_ef_binders p acc) = tagOutcome kayo_ef_bindersOut.ret_ef_binders (__kayo_fn_ef_binders_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ef_binders_raw_succ, ef_binders_succ]

theorem ef_binders_return_tag (__k : Nat) (p : KorePattern) (acc : (List String)) (__out : kayo_ef_bindersOut)
    (__h : runFuel kayo_ef_binders_step __k (.call_ef_binders p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_ef_binders __v ∧ __kayo_fn_ef_binders_fuel __k p acc = .ok __v := by
  rw [ef_binders_dispatch] at __h
  cases __r : __kayo_fn_ef_binders_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ef_binders_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_ef_binders (ε := ε) p acc) (runFuel kayo_ef_binders_step __k) =
      match __kayo_fn_ef_binders_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ef_binders KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ef_binders_dispatch]
  cases __kayo_fn_ef_binders_fuel __k p acc <;> rfl

theorem ef_binders_request_run (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_ef_binders (ε := Empty) p acc) (runFuel kayo_ef_binders_step __k) = __kayo_fn_ef_binders_fuel __k p acc := by
  unfold KayoProg.run
  rw [ef_binders_request_eval]
  cases __kayo_fn_ef_binders_fuel __k p acc <;> rfl


theorem ef_leaves_zero (conj : Bool) (s : KoreSort) (p : KorePattern) :
    __kayo_fn_ef_leaves_fuel 0 conj s p = .timeout := rfl

theorem ef_leaves_raw_succ (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_ef_leaves_step (__k + 1) (.call_ef_leaves conj s p) =
      tagOutcome kayo_ef_leavesOut.ret_ef_leaves (KayoProg.run (__kayo_body_ef_leaves conj s p) (runFuel kayo_ef_leaves_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ef_leaves conj s p) (runFuel kayo_ef_leaves_step __k) kayo_ef_leavesOut.ret_ef_leaves

theorem ef_leaves_succ (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) :
    __kayo_fn_ef_leaves_fuel (__k + 1) conj s p = KayoProg.run (__kayo_body_ef_leaves conj s p) (runFuel kayo_ef_leaves_step __k) := by
  unfold __kayo_fn_ef_leaves_fuel
  rw [ef_leaves_raw_succ]
  cases KayoProg.run (__kayo_body_ef_leaves conj s p) (runFuel kayo_ef_leaves_step __k) <;> rfl

theorem ef_leaves_dispatch (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_ef_leaves_step __k (.call_ef_leaves conj s p) = tagOutcome kayo_ef_leavesOut.ret_ef_leaves (__kayo_fn_ef_leaves_fuel __k conj s p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ef_leaves_raw_succ, ef_leaves_succ]

theorem ef_leaves_return_tag (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) (__out : kayo_ef_leavesOut)
    (__h : runFuel kayo_ef_leaves_step __k (.call_ef_leaves conj s p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_ef_leaves __v ∧ __kayo_fn_ef_leaves_fuel __k conj s p = .ok __v := by
  rw [ef_leaves_dispatch] at __h
  cases __r : __kayo_fn_ef_leaves_fuel __k conj s p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ef_leaves_request_eval {ε : Type} (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) :
    KayoProg.eval (__kayo_req_ef_leaves (ε := ε) conj s p) (runFuel kayo_ef_leaves_step __k) =
      match __kayo_fn_ef_leaves_fuel __k conj s p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ef_leaves KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ef_leaves_dispatch]
  cases __kayo_fn_ef_leaves_fuel __k conj s p <;> rfl

theorem ef_leaves_request_run (__k : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) :
    KayoProg.run (__kayo_req_ef_leaves (ε := Empty) conj s p) (runFuel kayo_ef_leaves_step __k) = __kayo_fn_ef_leaves_fuel __k conj s p := by
  unfold KayoProg.run
  rw [ef_leaves_request_eval]
  cases __kayo_fn_ef_leaves_fuel __k conj s p <;> rfl


theorem ef_free_zero (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    __kayo_fn_ef_free_fuel 0 p bound acc = .timeout := rfl

theorem ef_free_raw_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    runFuel kayo_ef_free_step (__k + 1) (.call_ef_free p bound acc) =
      tagOutcome kayo_ef_freeOut.ret_ef_free (KayoProg.run (__kayo_body_ef_free p bound acc) (runFuel kayo_ef_free_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ef_free p bound acc) (runFuel kayo_ef_free_step __k) kayo_ef_freeOut.ret_ef_free

theorem ef_free_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    __kayo_fn_ef_free_fuel (__k + 1) p bound acc = KayoProg.run (__kayo_body_ef_free p bound acc) (runFuel kayo_ef_free_step __k) := by
  unfold __kayo_fn_ef_free_fuel
  rw [ef_free_raw_succ]
  cases KayoProg.run (__kayo_body_ef_free p bound acc) (runFuel kayo_ef_free_step __k) <;> rfl

theorem ef_free_dispatch (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    runFuel kayo_ef_free_step __k (.call_ef_free p bound acc) = tagOutcome kayo_ef_freeOut.ret_ef_free (__kayo_fn_ef_free_fuel __k p bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ef_free_raw_succ, ef_free_succ]

theorem ef_free_return_tag (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) (__out : kayo_ef_freeOut)
    (__h : runFuel kayo_ef_free_step __k (.call_ef_free p bound acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_ef_free __v ∧ __kayo_fn_ef_free_fuel __k p bound acc = .ok __v := by
  rw [ef_free_dispatch] at __h
  cases __r : __kayo_fn_ef_free_fuel __k p bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ef_free_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    KayoProg.eval (__kayo_req_ef_free (ε := ε) p bound acc) (runFuel kayo_ef_free_step __k) =
      match __kayo_fn_ef_free_fuel __k p bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ef_free KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ef_free_dispatch]
  cases __kayo_fn_ef_free_fuel __k p bound acc <;> rfl

theorem ef_free_request_run (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) :
    KayoProg.run (__kayo_req_ef_free (ε := Empty) p bound acc) (runFuel kayo_ef_free_step __k) = __kayo_fn_ef_free_fuel __k p bound acc := by
  unfold KayoProg.run
  rw [ef_free_request_eval]
  cases __kayo_fn_ef_free_fuel __k p bound acc <;> rfl


end KayoSpec

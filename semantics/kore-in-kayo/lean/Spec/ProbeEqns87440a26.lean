module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem inner_zero (p : KorePattern) :
    __kayo_fn_inner_fuel 0 p = .timeout := rfl

theorem inner_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_inner_step (__k + 1) (.call_inner p) =
      tagOutcome kayo_innerOut.ret_inner (KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inner p) (runFuel kayo_inner_step __k) kayo_innerOut.ret_inner

theorem inner_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_inner_fuel (__k + 1) p = KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k) := by
  unfold __kayo_fn_inner_fuel
  rw [inner_raw_succ]
  cases KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k) <;> rfl

theorem inner_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_inner_step __k (.call_inner p) = tagOutcome kayo_innerOut.ret_inner (__kayo_fn_inner_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inner_raw_succ, inner_succ]

theorem inner_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_innerOut)
    (__h : runFuel kayo_inner_step __k (.call_inner p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_inner __v ∧ __kayo_fn_inner_fuel __k p = .ok __v := by
  rw [inner_dispatch] at __h
  cases __r : __kayo_fn_inner_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inner_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_inner (ε := ε) p) (runFuel kayo_inner_step __k) =
      match __kayo_fn_inner_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inner_dispatch]
  cases __kayo_fn_inner_fuel __k p <;> rfl

theorem inner_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_inner (ε := Empty) p) (runFuel kayo_inner_step __k) = __kayo_fn_inner_fuel __k p := by
  unfold KayoProg.run
  rw [inner_request_eval]
  cases __kayo_fn_inner_fuel __k p <;> rfl


theorem some_twice_zero (ps : (List KorePattern)) :
    __kayo_fn_some_twice_fuel 0 ps = .timeout := rfl

theorem some_twice_raw_succ (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_some_twice_step (__k + 1) (.call_some_twice ps) =
      tagOutcome kayo_some_twiceOut.ret_some_twice (KayoProg.run (__kayo_body_some_twice ps) (runFuel kayo_some_twice_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_some_twice ps) (runFuel kayo_some_twice_step __k) kayo_some_twiceOut.ret_some_twice

theorem some_twice_succ (__k : Nat) (ps : (List KorePattern)) :
    __kayo_fn_some_twice_fuel (__k + 1) ps = KayoProg.run (__kayo_body_some_twice ps) (runFuel kayo_some_twice_step __k) := by
  unfold __kayo_fn_some_twice_fuel
  rw [some_twice_raw_succ]
  cases KayoProg.run (__kayo_body_some_twice ps) (runFuel kayo_some_twice_step __k) <;> rfl

theorem some_twice_dispatch (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_some_twice_step __k (.call_some_twice ps) = tagOutcome kayo_some_twiceOut.ret_some_twice (__kayo_fn_some_twice_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [some_twice_raw_succ, some_twice_succ]

theorem some_twice_return_tag (__k : Nat) (ps : (List KorePattern)) (__out : kayo_some_twiceOut)
    (__h : runFuel kayo_some_twice_step __k (.call_some_twice ps) = .ok __out) :
    ∃ __v : Bool, __out = .ret_some_twice __v ∧ __kayo_fn_some_twice_fuel __k ps = .ok __v := by
  rw [some_twice_dispatch] at __h
  cases __r : __kayo_fn_some_twice_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem some_twice_request_eval {ε : Type} (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_some_twice (ε := ε) ps) (runFuel kayo_some_twice_step __k) =
      match __kayo_fn_some_twice_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_some_twice KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, some_twice_dispatch]
  cases __kayo_fn_some_twice_fuel __k ps <;> rfl

theorem some_twice_request_run (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_some_twice (ε := Empty) ps) (runFuel kayo_some_twice_step __k) = __kayo_fn_some_twice_fuel __k ps := by
  unfold KayoProg.run
  rw [some_twice_request_eval]
  cases __kayo_fn_some_twice_fuel __k ps <;> rfl


theorem uncounted_terms_zero (heads : (List String)) (p : KorePattern) :
    __kayo_fn_uncounted_terms_fuel 0 heads p = .timeout := rfl

theorem uncounted_terms_raw_succ (__k : Nat) (heads : (List String)) (p : KorePattern) :
    runFuel kayo_uncounted_terms_step (__k + 1) (.call_uncounted_terms heads p) =
      tagOutcome kayo_uncounted_termsOut.ret_uncounted_terms (KayoProg.run (__kayo_body_uncounted_terms heads p) (runFuel kayo_uncounted_terms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_uncounted_terms heads p) (runFuel kayo_uncounted_terms_step __k) kayo_uncounted_termsOut.ret_uncounted_terms

theorem uncounted_terms_succ (__k : Nat) (heads : (List String)) (p : KorePattern) :
    __kayo_fn_uncounted_terms_fuel (__k + 1) heads p = KayoProg.run (__kayo_body_uncounted_terms heads p) (runFuel kayo_uncounted_terms_step __k) := by
  unfold __kayo_fn_uncounted_terms_fuel
  rw [uncounted_terms_raw_succ]
  cases KayoProg.run (__kayo_body_uncounted_terms heads p) (runFuel kayo_uncounted_terms_step __k) <;> rfl

theorem uncounted_terms_dispatch (__k : Nat) (heads : (List String)) (p : KorePattern) :
    runFuel kayo_uncounted_terms_step __k (.call_uncounted_terms heads p) = tagOutcome kayo_uncounted_termsOut.ret_uncounted_terms (__kayo_fn_uncounted_terms_fuel __k heads p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [uncounted_terms_raw_succ, uncounted_terms_succ]

theorem uncounted_terms_return_tag (__k : Nat) (heads : (List String)) (p : KorePattern) (__out : kayo_uncounted_termsOut)
    (__h : runFuel kayo_uncounted_terms_step __k (.call_uncounted_terms heads p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_uncounted_terms __v ∧ __kayo_fn_uncounted_terms_fuel __k heads p = .ok __v := by
  rw [uncounted_terms_dispatch] at __h
  cases __r : __kayo_fn_uncounted_terms_fuel __k heads p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem uncounted_terms_request_eval {ε : Type} (__k : Nat) (heads : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_uncounted_terms (ε := ε) heads p) (runFuel kayo_uncounted_terms_step __k) =
      match __kayo_fn_uncounted_terms_fuel __k heads p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_uncounted_terms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, uncounted_terms_dispatch]
  cases __kayo_fn_uncounted_terms_fuel __k heads p <;> rfl

theorem uncounted_terms_request_run (__k : Nat) (heads : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_uncounted_terms (ε := Empty) heads p) (runFuel kayo_uncounted_terms_step __k) = __kayo_fn_uncounted_terms_fuel __k heads p := by
  unfold KayoProg.run
  rw [uncounted_terms_request_eval]
  cases __kayo_fn_uncounted_terms_fuel __k heads p <;> rfl


end KayoSpec

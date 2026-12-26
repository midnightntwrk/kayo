module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem all_alike_zero (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_all_alike_fuel 0 ps qs = .timeout := rfl

theorem all_alike_raw_succ (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_all_alike_step (__k + 1) (.call_all_alike ps qs) =
      tagOutcome kayo_all_alikeOut.ret_all_alike (KayoProg.run (__kayo_body_all_alike ps qs) (runFuel kayo_all_alike_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_all_alike ps qs) (runFuel kayo_all_alike_step __k) kayo_all_alikeOut.ret_all_alike

theorem all_alike_succ (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_all_alike_fuel (__k + 1) ps qs = KayoProg.run (__kayo_body_all_alike ps qs) (runFuel kayo_all_alike_step __k) := by
  unfold __kayo_fn_all_alike_fuel
  rw [all_alike_raw_succ]
  cases KayoProg.run (__kayo_body_all_alike ps qs) (runFuel kayo_all_alike_step __k) <;> rfl

theorem all_alike_dispatch (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_all_alike_step __k (.call_all_alike ps qs) = tagOutcome kayo_all_alikeOut.ret_all_alike (__kayo_fn_all_alike_fuel __k ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [all_alike_raw_succ, all_alike_succ]

theorem all_alike_return_tag (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_all_alikeOut)
    (__h : runFuel kayo_all_alike_step __k (.call_all_alike ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_all_alike __v ∧ __kayo_fn_all_alike_fuel __k ps qs = .ok __v := by
  rw [all_alike_dispatch] at __h
  cases __r : __kayo_fn_all_alike_fuel __k ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem all_alike_request_eval {ε : Type} (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_all_alike (ε := ε) ps qs) (runFuel kayo_all_alike_step __k) =
      match __kayo_fn_all_alike_fuel __k ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_all_alike KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, all_alike_dispatch]
  cases __kayo_fn_all_alike_fuel __k ps qs <;> rfl

theorem all_alike_request_run (__k : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_all_alike (ε := Empty) ps qs) (runFuel kayo_all_alike_step __k) = __kayo_fn_all_alike_fuel __k ps qs := by
  unfold KayoProg.run
  rw [all_alike_request_eval]
  cases __kayo_fn_all_alike_fuel __k ps qs <;> rfl


theorem spelled_alike_zero (p : KorePattern) (q : KorePattern) :
    __kayo_fn_spelled_alike_fuel 0 p q = .timeout := rfl

theorem spelled_alike_raw_succ (__k : Nat) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_all_alike_step (__k + 1) (.call_spelled_alike p q) =
      tagOutcome kayo_all_alikeOut.ret_spelled_alike (KayoProg.run (__kayo_body_spelled_alike p q) (runFuel kayo_all_alike_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_spelled_alike p q) (runFuel kayo_all_alike_step __k) kayo_all_alikeOut.ret_spelled_alike

theorem spelled_alike_succ (__k : Nat) (p : KorePattern) (q : KorePattern) :
    __kayo_fn_spelled_alike_fuel (__k + 1) p q = KayoProg.run (__kayo_body_spelled_alike p q) (runFuel kayo_all_alike_step __k) := by
  unfold __kayo_fn_spelled_alike_fuel
  rw [spelled_alike_raw_succ]
  cases KayoProg.run (__kayo_body_spelled_alike p q) (runFuel kayo_all_alike_step __k) <;> rfl

theorem spelled_alike_dispatch (__k : Nat) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_all_alike_step __k (.call_spelled_alike p q) = tagOutcome kayo_all_alikeOut.ret_spelled_alike (__kayo_fn_spelled_alike_fuel __k p q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [spelled_alike_raw_succ, spelled_alike_succ]

theorem spelled_alike_return_tag (__k : Nat) (p : KorePattern) (q : KorePattern) (__out : kayo_all_alikeOut)
    (__h : runFuel kayo_all_alike_step __k (.call_spelled_alike p q) = .ok __out) :
    ∃ __v : Bool, __out = .ret_spelled_alike __v ∧ __kayo_fn_spelled_alike_fuel __k p q = .ok __v := by
  rw [spelled_alike_dispatch] at __h
  cases __r : __kayo_fn_spelled_alike_fuel __k p q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem spelled_alike_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (q : KorePattern) :
    KayoProg.eval (__kayo_req_spelled_alike (ε := ε) p q) (runFuel kayo_all_alike_step __k) =
      match __kayo_fn_spelled_alike_fuel __k p q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_spelled_alike KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, spelled_alike_dispatch]
  cases __kayo_fn_spelled_alike_fuel __k p q <;> rfl

theorem spelled_alike_request_run (__k : Nat) (p : KorePattern) (q : KorePattern) :
    KayoProg.run (__kayo_req_spelled_alike (ε := Empty) p q) (runFuel kayo_all_alike_step __k) = __kayo_fn_spelled_alike_fuel __k p q := by
  unfold KayoProg.run
  rw [spelled_alike_request_eval]
  cases __kayo_fn_spelled_alike_fuel __k p q <;> rfl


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

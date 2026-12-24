module
public import Spec.Rulings

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem negates_twice_zero (p : KorePattern) :
    __kayo_fn_negates_twice_fuel 0 p = .timeout := rfl

theorem negates_twice_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_negates_twice_step (__k + 1) (.call_negates_twice p) =
      tagOutcome kayo_negates_twiceOut.ret_negates_twice (KayoProg.run (__kayo_body_negates_twice p) (runFuel kayo_negates_twice_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_negates_twice p) (runFuel kayo_negates_twice_step __k) kayo_negates_twiceOut.ret_negates_twice

theorem negates_twice_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_negates_twice_fuel (__k + 1) p = KayoProg.run (__kayo_body_negates_twice p) (runFuel kayo_negates_twice_step __k) := by
  unfold __kayo_fn_negates_twice_fuel
  rw [negates_twice_raw_succ]
  cases KayoProg.run (__kayo_body_negates_twice p) (runFuel kayo_negates_twice_step __k) <;> rfl

theorem negates_twice_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_negates_twice_step __k (.call_negates_twice p) = tagOutcome kayo_negates_twiceOut.ret_negates_twice (__kayo_fn_negates_twice_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [negates_twice_raw_succ, negates_twice_succ]

theorem negates_twice_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_negates_twiceOut)
    (__h : runFuel kayo_negates_twice_step __k (.call_negates_twice p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_negates_twice __v ∧ __kayo_fn_negates_twice_fuel __k p = .ok __v := by
  rw [negates_twice_dispatch] at __h
  cases __r : __kayo_fn_negates_twice_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem negates_twice_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_negates_twice (ε := ε) p) (runFuel kayo_negates_twice_step __k) =
      match __kayo_fn_negates_twice_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_negates_twice KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, negates_twice_dispatch]
  cases __kayo_fn_negates_twice_fuel __k p <;> rfl

theorem negates_twice_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_negates_twice (ε := Empty) p) (runFuel kayo_negates_twice_step __k) = __kayo_fn_negates_twice_fuel __k p := by
  unfold KayoProg.run
  rw [negates_twice_request_eval]
  cases __kayo_fn_negates_twice_fuel __k p <;> rfl


theorem has_call_to_zero (p : KorePattern) (f : String) :
    __kayo_fn_has_call_to_fuel 0 p f = .timeout := rfl

theorem has_call_to_raw_succ (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_has_call_to_step (__k + 1) (.call_has_call_to p f) =
      tagOutcome kayo_has_call_toOut.ret_has_call_to (KayoProg.run (__kayo_body_has_call_to p f) (runFuel kayo_has_call_to_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_call_to p f) (runFuel kayo_has_call_to_step __k) kayo_has_call_toOut.ret_has_call_to

theorem has_call_to_succ (__k : Nat) (p : KorePattern) (f : String) :
    __kayo_fn_has_call_to_fuel (__k + 1) p f = KayoProg.run (__kayo_body_has_call_to p f) (runFuel kayo_has_call_to_step __k) := by
  unfold __kayo_fn_has_call_to_fuel
  rw [has_call_to_raw_succ]
  cases KayoProg.run (__kayo_body_has_call_to p f) (runFuel kayo_has_call_to_step __k) <;> rfl

theorem has_call_to_dispatch (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_has_call_to_step __k (.call_has_call_to p f) = tagOutcome kayo_has_call_toOut.ret_has_call_to (__kayo_fn_has_call_to_fuel __k p f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_call_to_raw_succ, has_call_to_succ]

theorem has_call_to_return_tag (__k : Nat) (p : KorePattern) (f : String) (__out : kayo_has_call_toOut)
    (__h : runFuel kayo_has_call_to_step __k (.call_has_call_to p f) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_call_to __v ∧ __kayo_fn_has_call_to_fuel __k p f = .ok __v := by
  rw [has_call_to_dispatch] at __h
  cases __r : __kayo_fn_has_call_to_fuel __k p f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_call_to_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.eval (__kayo_req_has_call_to (ε := ε) p f) (runFuel kayo_has_call_to_step __k) =
      match __kayo_fn_has_call_to_fuel __k p f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_call_to KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_call_to_dispatch]
  cases __kayo_fn_has_call_to_fuel __k p f <;> rfl

theorem has_call_to_request_run (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.run (__kayo_req_has_call_to (ε := Empty) p f) (runFuel kayo_has_call_to_step __k) = __kayo_fn_has_call_to_fuel __k p f := by
  unfold KayoProg.run
  rw [has_call_to_request_eval]
  cases __kayo_fn_has_call_to_fuel __k p f <;> rfl


theorem argument_sorts_zero (p : KorePattern) :
    __kayo_fn_argument_sorts_fuel 0 p = .timeout := rfl

theorem argument_sorts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_argument_sorts_step (__k + 1) (.call_argument_sorts p) =
      tagOutcome kayo_argument_sortsOut.ret_argument_sorts (KayoProg.run (__kayo_body_argument_sorts p) (runFuel kayo_argument_sorts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_argument_sorts p) (runFuel kayo_argument_sorts_step __k) kayo_argument_sortsOut.ret_argument_sorts

theorem argument_sorts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_argument_sorts_fuel (__k + 1) p = KayoProg.run (__kayo_body_argument_sorts p) (runFuel kayo_argument_sorts_step __k) := by
  unfold __kayo_fn_argument_sorts_fuel
  rw [argument_sorts_raw_succ]
  cases KayoProg.run (__kayo_body_argument_sorts p) (runFuel kayo_argument_sorts_step __k) <;> rfl

theorem argument_sorts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_argument_sorts_step __k (.call_argument_sorts p) = tagOutcome kayo_argument_sortsOut.ret_argument_sorts (__kayo_fn_argument_sorts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [argument_sorts_raw_succ, argument_sorts_succ]

theorem argument_sorts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_argument_sortsOut)
    (__h : runFuel kayo_argument_sorts_step __k (.call_argument_sorts p) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_argument_sorts __v ∧ __kayo_fn_argument_sorts_fuel __k p = .ok __v := by
  rw [argument_sorts_dispatch] at __h
  cases __r : __kayo_fn_argument_sorts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem argument_sorts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_argument_sorts (ε := ε) p) (runFuel kayo_argument_sorts_step __k) =
      match __kayo_fn_argument_sorts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_argument_sorts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, argument_sorts_dispatch]
  cases __kayo_fn_argument_sorts_fuel __k p <;> rfl

theorem argument_sorts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_argument_sorts (ε := Empty) p) (runFuel kayo_argument_sorts_step __k) = __kayo_fn_argument_sorts_fuel __k p := by
  unfold KayoProg.run
  rw [argument_sorts_request_eval]
  cases __kayo_fn_argument_sorts_fuel __k p <;> rfl


theorem groundless_zero (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    __kayo_fn_groundless_fuel 0 covers waiting = .timeout := rfl

theorem groundless_raw_succ (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    runFuel kayo_groundless_step (__k + 1) (.call_groundless covers waiting) =
      tagOutcome kayo_groundlessOut.ret_groundless (KayoProg.run (__kayo_body_groundless covers waiting) (runFuel kayo_groundless_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_groundless covers waiting) (runFuel kayo_groundless_step __k) kayo_groundlessOut.ret_groundless

theorem groundless_succ (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    __kayo_fn_groundless_fuel (__k + 1) covers waiting = KayoProg.run (__kayo_body_groundless covers waiting) (runFuel kayo_groundless_step __k) := by
  unfold __kayo_fn_groundless_fuel
  rw [groundless_raw_succ]
  cases KayoProg.run (__kayo_body_groundless covers waiting) (runFuel kayo_groundless_step __k) <;> rfl

theorem groundless_dispatch (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    runFuel kayo_groundless_step __k (.call_groundless covers waiting) = tagOutcome kayo_groundlessOut.ret_groundless (__kayo_fn_groundless_fuel __k covers waiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [groundless_raw_succ, groundless_succ]

theorem groundless_return_tag (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) (__out : kayo_groundlessOut)
    (__h : runFuel kayo_groundless_step __k (.call_groundless covers waiting) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_groundless __v ∧ __kayo_fn_groundless_fuel __k covers waiting = .ok __v := by
  rw [groundless_dispatch] at __h
  cases __r : __kayo_fn_groundless_fuel __k covers waiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem groundless_request_eval {ε : Type} (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    KayoProg.eval (__kayo_req_groundless (ε := ε) covers waiting) (runFuel kayo_groundless_step __k) =
      match __kayo_fn_groundless_fuel __k covers waiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_groundless KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, groundless_dispatch]
  cases __kayo_fn_groundless_fuel __k covers waiting <;> rfl

theorem groundless_request_run (__k : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) :
    KayoProg.run (__kayo_req_groundless (ε := Empty) covers waiting) (runFuel kayo_groundless_step __k) = __kayo_fn_groundless_fuel __k covers waiting := by
  unfold KayoProg.run
  rw [groundless_request_eval]
  cases __kayo_fn_groundless_fuel __k covers waiting <;> rfl


theorem holds_rule_zero (p : KorePattern) :
    __kayo_fn_holds_rule_fuel 0 p = .timeout := rfl

theorem holds_rule_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_holds_rule_step (__k + 1) (.call_holds_rule p) =
      tagOutcome kayo_holds_ruleOut.ret_holds_rule (KayoProg.run (__kayo_body_holds_rule p) (runFuel kayo_holds_rule_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_rule p) (runFuel kayo_holds_rule_step __k) kayo_holds_ruleOut.ret_holds_rule

theorem holds_rule_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_holds_rule_fuel (__k + 1) p = KayoProg.run (__kayo_body_holds_rule p) (runFuel kayo_holds_rule_step __k) := by
  unfold __kayo_fn_holds_rule_fuel
  rw [holds_rule_raw_succ]
  cases KayoProg.run (__kayo_body_holds_rule p) (runFuel kayo_holds_rule_step __k) <;> rfl

theorem holds_rule_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_holds_rule_step __k (.call_holds_rule p) = tagOutcome kayo_holds_ruleOut.ret_holds_rule (__kayo_fn_holds_rule_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_rule_raw_succ, holds_rule_succ]

theorem holds_rule_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_holds_ruleOut)
    (__h : runFuel kayo_holds_rule_step __k (.call_holds_rule p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_rule __v ∧ __kayo_fn_holds_rule_fuel __k p = .ok __v := by
  rw [holds_rule_dispatch] at __h
  cases __r : __kayo_fn_holds_rule_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_rule_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_rule (ε := ε) p) (runFuel kayo_holds_rule_step __k) =
      match __kayo_fn_holds_rule_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_rule KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_rule_dispatch]
  cases __kayo_fn_holds_rule_fuel __k p <;> rfl

theorem holds_rule_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_rule (ε := Empty) p) (runFuel kayo_holds_rule_step __k) = __kayo_fn_holds_rule_fuel __k p := by
  unfold KayoProg.run
  rw [holds_rule_request_eval]
  cases __kayo_fn_holds_rule_fuel __k p <;> rfl


end KayoSpec

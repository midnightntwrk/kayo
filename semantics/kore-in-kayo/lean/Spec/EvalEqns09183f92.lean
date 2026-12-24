module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem twice_negated_zero (p : KorePattern) :
    __kayo_fn_twice_negated_fuel 0 p = .timeout := rfl

theorem twice_negated_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_twice_negated_step (__k + 1) (.call_twice_negated p) =
      tagOutcome kayo_twice_negatedOut.ret_twice_negated (KayoProg.run (__kayo_body_twice_negated p) (runFuel kayo_twice_negated_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_twice_negated p) (runFuel kayo_twice_negated_step __k) kayo_twice_negatedOut.ret_twice_negated

theorem twice_negated_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_twice_negated_fuel (__k + 1) p = KayoProg.run (__kayo_body_twice_negated p) (runFuel kayo_twice_negated_step __k) := by
  unfold __kayo_fn_twice_negated_fuel
  rw [twice_negated_raw_succ]
  cases KayoProg.run (__kayo_body_twice_negated p) (runFuel kayo_twice_negated_step __k) <;> rfl

theorem twice_negated_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_twice_negated_step __k (.call_twice_negated p) = tagOutcome kayo_twice_negatedOut.ret_twice_negated (__kayo_fn_twice_negated_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [twice_negated_raw_succ, twice_negated_succ]

theorem twice_negated_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_twice_negatedOut)
    (__h : runFuel kayo_twice_negated_step __k (.call_twice_negated p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_twice_negated __v ∧ __kayo_fn_twice_negated_fuel __k p = .ok __v := by
  rw [twice_negated_dispatch] at __h
  cases __r : __kayo_fn_twice_negated_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem twice_negated_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_twice_negated (ε := ε) p) (runFuel kayo_twice_negated_step __k) =
      match __kayo_fn_twice_negated_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_twice_negated KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, twice_negated_dispatch]
  cases __kayo_fn_twice_negated_fuel __k p <;> rfl

theorem twice_negated_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_twice_negated (ε := Empty) p) (runFuel kayo_twice_negated_step __k) = __kayo_fn_twice_negated_fuel __k p := by
  unfold KayoProg.run
  rw [twice_negated_request_eval]
  cases __kayo_fn_twice_negated_fuel __k p <;> rfl


theorem all_top_zero (p : KorePattern) :
    __kayo_fn_all_top_fuel 0 p = .timeout := rfl

theorem all_top_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_all_top_step (__k + 1) (.call_all_top p) =
      tagOutcome kayo_all_topOut.ret_all_top (KayoProg.run (__kayo_body_all_top p) (runFuel kayo_all_top_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_all_top p) (runFuel kayo_all_top_step __k) kayo_all_topOut.ret_all_top

theorem all_top_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_all_top_fuel (__k + 1) p = KayoProg.run (__kayo_body_all_top p) (runFuel kayo_all_top_step __k) := by
  unfold __kayo_fn_all_top_fuel
  rw [all_top_raw_succ]
  cases KayoProg.run (__kayo_body_all_top p) (runFuel kayo_all_top_step __k) <;> rfl

theorem all_top_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_all_top_step __k (.call_all_top p) = tagOutcome kayo_all_topOut.ret_all_top (__kayo_fn_all_top_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [all_top_raw_succ, all_top_succ]

theorem all_top_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_all_topOut)
    (__h : runFuel kayo_all_top_step __k (.call_all_top p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_all_top __v ∧ __kayo_fn_all_top_fuel __k p = .ok __v := by
  rw [all_top_dispatch] at __h
  cases __r : __kayo_fn_all_top_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem all_top_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_all_top (ε := ε) p) (runFuel kayo_all_top_step __k) =
      match __kayo_fn_all_top_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_all_top KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, all_top_dispatch]
  cases __kayo_fn_all_top_fuel __k p <;> rfl

theorem all_top_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_all_top (ε := Empty) p) (runFuel kayo_all_top_step __k) = __kayo_fn_all_top_fuel __k p := by
  unfold KayoProg.run
  rw [all_top_request_eval]
  cases __kayo_fn_all_top_fuel __k p <;> rfl


theorem absent_parts_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_absent_parts_fuel 0 th p acc = .timeout := rfl

theorem absent_parts_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_absent_parts_step (__k + 1) (.call_absent_parts th p acc) =
      tagOutcome kayo_absent_partsOut.ret_absent_parts (KayoProg.run (__kayo_body_absent_parts th p acc) (runFuel kayo_absent_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_absent_parts th p acc) (runFuel kayo_absent_parts_step __k) kayo_absent_partsOut.ret_absent_parts

theorem absent_parts_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_absent_parts_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_absent_parts th p acc) (runFuel kayo_absent_parts_step __k) := by
  unfold __kayo_fn_absent_parts_fuel
  rw [absent_parts_raw_succ]
  cases KayoProg.run (__kayo_body_absent_parts th p acc) (runFuel kayo_absent_parts_step __k) <;> rfl

theorem absent_parts_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_absent_parts_step __k (.call_absent_parts th p acc) = tagOutcome kayo_absent_partsOut.ret_absent_parts (__kayo_fn_absent_parts_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [absent_parts_raw_succ, absent_parts_succ]

theorem absent_parts_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_absent_partsOut)
    (__h : runFuel kayo_absent_parts_step __k (.call_absent_parts th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_absent_parts __v ∧ __kayo_fn_absent_parts_fuel __k th p acc = .ok __v := by
  rw [absent_parts_dispatch] at __h
  cases __r : __kayo_fn_absent_parts_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem absent_parts_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_absent_parts (ε := ε) th p acc) (runFuel kayo_absent_parts_step __k) =
      match __kayo_fn_absent_parts_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_absent_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, absent_parts_dispatch]
  cases __kayo_fn_absent_parts_fuel __k th p acc <;> rfl

theorem absent_parts_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_absent_parts (ε := Empty) th p acc) (runFuel kayo_absent_parts_step __k) = __kayo_fn_absent_parts_fuel __k th p acc := by
  unfold KayoProg.run
  rw [absent_parts_request_eval]
  cases __kayo_fn_absent_parts_fuel __k th p acc <;> rfl


theorem held_built_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_held_built_fuel 0 th p = .timeout := rfl

theorem held_built_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_built_step (__k + 1) (.call_held_built th p) =
      tagOutcome kayo_held_builtOut.ret_held_built (KayoProg.run (__kayo_body_held_built th p) (runFuel kayo_held_built_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_built th p) (runFuel kayo_held_built_step __k) kayo_held_builtOut.ret_held_built

theorem held_built_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_held_built_fuel (__k + 1) th p = KayoProg.run (__kayo_body_held_built th p) (runFuel kayo_held_built_step __k) := by
  unfold __kayo_fn_held_built_fuel
  rw [held_built_raw_succ]
  cases KayoProg.run (__kayo_body_held_built th p) (runFuel kayo_held_built_step __k) <;> rfl

theorem held_built_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_built_step __k (.call_held_built th p) = tagOutcome kayo_held_builtOut.ret_held_built (__kayo_fn_held_built_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_built_raw_succ, held_built_succ]

theorem held_built_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_held_builtOut)
    (__h : runFuel kayo_held_built_step __k (.call_held_built th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_held_built __v ∧ __kayo_fn_held_built_fuel __k th p = .ok __v := by
  rw [held_built_dispatch] at __h
  cases __r : __kayo_fn_held_built_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_built_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_held_built (ε := ε) th p) (runFuel kayo_held_built_step __k) =
      match __kayo_fn_held_built_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_built KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_built_dispatch]
  cases __kayo_fn_held_built_fuel __k th p <;> rfl

theorem held_built_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_held_built (ε := Empty) th p) (runFuel kayo_held_built_step __k) = __kayo_fn_held_built_fuel __k th p := by
  unfold KayoProg.run
  rw [held_built_request_eval]
  cases __kayo_fn_held_built_fuel __k th p <;> rfl


theorem premise_flat_zero (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    __kayo_fn_premise_flat_fuel 0 env keys cs done = .timeout := rfl

theorem premise_flat_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    runFuel kayo_premise_flat_step (__k + 1) (.call_premise_flat env keys cs done) =
      tagOutcome kayo_premise_flatOut.ret_premise_flat (KayoProg.run (__kayo_body_premise_flat env keys cs done) (runFuel kayo_premise_flat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_flat env keys cs done) (runFuel kayo_premise_flat_step __k) kayo_premise_flatOut.ret_premise_flat

theorem premise_flat_succ (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    __kayo_fn_premise_flat_fuel (__k + 1) env keys cs done = KayoProg.run (__kayo_body_premise_flat env keys cs done) (runFuel kayo_premise_flat_step __k) := by
  unfold __kayo_fn_premise_flat_fuel
  rw [premise_flat_raw_succ]
  cases KayoProg.run (__kayo_body_premise_flat env keys cs done) (runFuel kayo_premise_flat_step __k) <;> rfl

theorem premise_flat_dispatch (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    runFuel kayo_premise_flat_step __k (.call_premise_flat env keys cs done) = tagOutcome kayo_premise_flatOut.ret_premise_flat (__kayo_fn_premise_flat_fuel __k env keys cs done) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_flat_raw_succ, premise_flat_succ]

theorem premise_flat_return_tag (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) (__out : kayo_premise_flatOut)
    (__h : runFuel kayo_premise_flat_step __k (.call_premise_flat env keys cs done) = .ok __out) :
    ∃ __v : ((List String) × (List KorePattern)), __out = .ret_premise_flat __v ∧ __kayo_fn_premise_flat_fuel __k env keys cs done = .ok __v := by
  rw [premise_flat_dispatch] at __h
  cases __r : __kayo_fn_premise_flat_fuel __k env keys cs done <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_flat_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    KayoProg.eval (__kayo_req_premise_flat (ε := ε) env keys cs done) (runFuel kayo_premise_flat_step __k) =
      match __kayo_fn_premise_flat_fuel __k env keys cs done with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_flat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_flat_dispatch]
  cases __kayo_fn_premise_flat_fuel __k env keys cs done <;> rfl

theorem premise_flat_request_run (__k : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) :
    KayoProg.run (__kayo_req_premise_flat (ε := Empty) env keys cs done) (runFuel kayo_premise_flat_step __k) = __kayo_fn_premise_flat_fuel __k env keys cs done := by
  unfold KayoProg.run
  rw [premise_flat_request_eval]
  cases __kayo_fn_premise_flat_fuel __k env keys cs done <;> rfl


end KayoSpec

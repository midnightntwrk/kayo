module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem strictly_inside_zero (x : KorePattern) (p : KorePattern) :
    __kayo_fn_strictly_inside_fuel 0 x p = .timeout := rfl

theorem strictly_inside_raw_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_strictly_inside_step (__k + 1) (.call_strictly_inside x p) =
      tagOutcome kayo_strictly_insideOut.ret_strictly_inside (KayoProg.run (__kayo_body_strictly_inside x p) (runFuel kayo_strictly_inside_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_strictly_inside x p) (runFuel kayo_strictly_inside_step __k) kayo_strictly_insideOut.ret_strictly_inside

theorem strictly_inside_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    __kayo_fn_strictly_inside_fuel (__k + 1) x p = KayoProg.run (__kayo_body_strictly_inside x p) (runFuel kayo_strictly_inside_step __k) := by
  unfold __kayo_fn_strictly_inside_fuel
  rw [strictly_inside_raw_succ]
  cases KayoProg.run (__kayo_body_strictly_inside x p) (runFuel kayo_strictly_inside_step __k) <;> rfl

theorem strictly_inside_dispatch (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_strictly_inside_step __k (.call_strictly_inside x p) = tagOutcome kayo_strictly_insideOut.ret_strictly_inside (__kayo_fn_strictly_inside_fuel __k x p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [strictly_inside_raw_succ, strictly_inside_succ]

theorem strictly_inside_return_tag (__k : Nat) (x : KorePattern) (p : KorePattern) (__out : kayo_strictly_insideOut)
    (__h : runFuel kayo_strictly_inside_step __k (.call_strictly_inside x p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_strictly_inside __v ∧ __kayo_fn_strictly_inside_fuel __k x p = .ok __v := by
  rw [strictly_inside_dispatch] at __h
  cases __r : __kayo_fn_strictly_inside_fuel __k x p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem strictly_inside_request_eval {ε : Type} (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_strictly_inside (ε := ε) x p) (runFuel kayo_strictly_inside_step __k) =
      match __kayo_fn_strictly_inside_fuel __k x p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_strictly_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, strictly_inside_dispatch]
  cases __kayo_fn_strictly_inside_fuel __k x p <;> rfl

theorem strictly_inside_request_run (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_strictly_inside (ε := Empty) x p) (runFuel kayo_strictly_inside_step __k) = __kayo_fn_strictly_inside_fuel __k x p := by
  unfold KayoProg.run
  rw [strictly_inside_request_eval]
  cases __kayo_fn_strictly_inside_fuel __k x p <;> rfl


theorem differing_zero (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_differing_fuel 0 xs ys = .timeout := rfl

theorem differing_raw_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_differing_step (__k + 1) (.call_differing xs ys) =
      tagOutcome kayo_differingOut.ret_differing (KayoProg.run (__kayo_body_differing xs ys) (runFuel kayo_differing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_differing xs ys) (runFuel kayo_differing_step __k) kayo_differingOut.ret_differing

theorem differing_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_differing_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_differing xs ys) (runFuel kayo_differing_step __k) := by
  unfold __kayo_fn_differing_fuel
  rw [differing_raw_succ]
  cases KayoProg.run (__kayo_body_differing xs ys) (runFuel kayo_differing_step __k) <;> rfl

theorem differing_dispatch (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_differing_step __k (.call_differing xs ys) = tagOutcome kayo_differingOut.ret_differing (__kayo_fn_differing_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [differing_raw_succ, differing_succ]

theorem differing_return_tag (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_differingOut)
    (__h : runFuel kayo_differing_step __k (.call_differing xs ys) = .ok __out) :
    ∃ __v : (List (KorePattern × KorePattern)), __out = .ret_differing __v ∧ __kayo_fn_differing_fuel __k xs ys = .ok __v := by
  rw [differing_dispatch] at __h
  cases __r : __kayo_fn_differing_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem differing_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_differing (ε := ε) xs ys) (runFuel kayo_differing_step __k) =
      match __kayo_fn_differing_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_differing KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, differing_dispatch]
  cases __kayo_fn_differing_fuel __k xs ys <;> rfl

theorem differing_request_run (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_differing (ε := Empty) xs ys) (runFuel kayo_differing_step __k) = __kayo_fn_differing_fuel __k xs ys := by
  unfold KayoProg.run
  rw [differing_request_eval]
  cases __kayo_fn_differing_fuel __k xs ys <;> rfl


theorem held_calls_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_held_calls_fuel 0 th p acc = .timeout := rfl

theorem held_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_held_calls_step (__k + 1) (.call_held_calls th p acc) =
      tagOutcome kayo_held_callsOut.ret_held_calls (KayoProg.run (__kayo_body_held_calls th p acc) (runFuel kayo_held_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_calls th p acc) (runFuel kayo_held_calls_step __k) kayo_held_callsOut.ret_held_calls

theorem held_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_held_calls_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_held_calls th p acc) (runFuel kayo_held_calls_step __k) := by
  unfold __kayo_fn_held_calls_fuel
  rw [held_calls_raw_succ]
  cases KayoProg.run (__kayo_body_held_calls th p acc) (runFuel kayo_held_calls_step __k) <;> rfl

theorem held_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_held_calls_step __k (.call_held_calls th p acc) = tagOutcome kayo_held_callsOut.ret_held_calls (__kayo_fn_held_calls_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_calls_raw_succ, held_calls_succ]

theorem held_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_held_callsOut)
    (__h : runFuel kayo_held_calls_step __k (.call_held_calls th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_held_calls __v ∧ __kayo_fn_held_calls_fuel __k th p acc = .ok __v := by
  rw [held_calls_dispatch] at __h
  cases __r : __kayo_fn_held_calls_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_calls (ε := ε) th p acc) (runFuel kayo_held_calls_step __k) =
      match __kayo_fn_held_calls_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_calls_dispatch]
  cases __kayo_fn_held_calls_fuel __k th p acc <;> rfl

theorem held_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_calls (ε := Empty) th p acc) (runFuel kayo_held_calls_step __k) = __kayo_fn_held_calls_fuel __k th p acc := by
  unfold KayoProg.run
  rw [held_calls_request_eval]
  cases __kayo_fn_held_calls_fuel __k th p acc <;> rfl


theorem unbound_zero (env : Env) (p : KorePattern) :
    __kayo_fn_unbound_fuel 0 env p = .timeout := rfl

theorem unbound_raw_succ (__k : Nat) (env : Env) (p : KorePattern) :
    runFuel kayo_unbound_step (__k + 1) (.call_unbound env p) =
      tagOutcome kayo_unboundOut.ret_unbound (KayoProg.run (__kayo_body_unbound env p) (runFuel kayo_unbound_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unbound env p) (runFuel kayo_unbound_step __k) kayo_unboundOut.ret_unbound

theorem unbound_succ (__k : Nat) (env : Env) (p : KorePattern) :
    __kayo_fn_unbound_fuel (__k + 1) env p = KayoProg.run (__kayo_body_unbound env p) (runFuel kayo_unbound_step __k) := by
  unfold __kayo_fn_unbound_fuel
  rw [unbound_raw_succ]
  cases KayoProg.run (__kayo_body_unbound env p) (runFuel kayo_unbound_step __k) <;> rfl

theorem unbound_dispatch (__k : Nat) (env : Env) (p : KorePattern) :
    runFuel kayo_unbound_step __k (.call_unbound env p) = tagOutcome kayo_unboundOut.ret_unbound (__kayo_fn_unbound_fuel __k env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unbound_raw_succ, unbound_succ]

theorem unbound_return_tag (__k : Nat) (env : Env) (p : KorePattern) (__out : kayo_unboundOut)
    (__h : runFuel kayo_unbound_step __k (.call_unbound env p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_unbound __v ∧ __kayo_fn_unbound_fuel __k env p = .ok __v := by
  rw [unbound_dispatch] at __h
  cases __r : __kayo_fn_unbound_fuel __k env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unbound_request_eval {ε : Type} (__k : Nat) (env : Env) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unbound (ε := ε) env p) (runFuel kayo_unbound_step __k) =
      match __kayo_fn_unbound_fuel __k env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unbound KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unbound_dispatch]
  cases __kayo_fn_unbound_fuel __k env p <;> rfl

theorem unbound_request_run (__k : Nat) (env : Env) (p : KorePattern) :
    KayoProg.run (__kayo_req_unbound (ε := Empty) env p) (runFuel kayo_unbound_step __k) = __kayo_fn_unbound_fuel __k env p := by
  unfold KayoProg.run
  rw [unbound_request_eval]
  cases __kayo_fn_unbound_fuel __k env p <;> rfl


theorem mentions_equated_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_mentions_equated_fuel 0 th p = .timeout := rfl

theorem mentions_equated_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_mentions_equated_step (__k + 1) (.call_mentions_equated th p) =
      tagOutcome kayo_mentions_equatedOut.ret_mentions_equated (KayoProg.run (__kayo_body_mentions_equated th p) (runFuel kayo_mentions_equated_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mentions_equated th p) (runFuel kayo_mentions_equated_step __k) kayo_mentions_equatedOut.ret_mentions_equated

theorem mentions_equated_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_mentions_equated_fuel (__k + 1) th p = KayoProg.run (__kayo_body_mentions_equated th p) (runFuel kayo_mentions_equated_step __k) := by
  unfold __kayo_fn_mentions_equated_fuel
  rw [mentions_equated_raw_succ]
  cases KayoProg.run (__kayo_body_mentions_equated th p) (runFuel kayo_mentions_equated_step __k) <;> rfl

theorem mentions_equated_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_mentions_equated_step __k (.call_mentions_equated th p) = tagOutcome kayo_mentions_equatedOut.ret_mentions_equated (__kayo_fn_mentions_equated_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mentions_equated_raw_succ, mentions_equated_succ]

theorem mentions_equated_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_mentions_equatedOut)
    (__h : runFuel kayo_mentions_equated_step __k (.call_mentions_equated th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_mentions_equated __v ∧ __kayo_fn_mentions_equated_fuel __k th p = .ok __v := by
  rw [mentions_equated_dispatch] at __h
  cases __r : __kayo_fn_mentions_equated_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mentions_equated_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_mentions_equated (ε := ε) th p) (runFuel kayo_mentions_equated_step __k) =
      match __kayo_fn_mentions_equated_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mentions_equated KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mentions_equated_dispatch]
  cases __kayo_fn_mentions_equated_fuel __k th p <;> rfl

theorem mentions_equated_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_mentions_equated (ε := Empty) th p) (runFuel kayo_mentions_equated_step __k) = __kayo_fn_mentions_equated_fuel __k th p := by
  unfold KayoProg.run
  rw [mentions_equated_request_eval]
  cases __kayo_fn_mentions_equated_fuel __k th p <;> rfl


end KayoSpec

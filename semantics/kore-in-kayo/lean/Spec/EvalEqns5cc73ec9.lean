module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem marked_inside_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_marked_inside_fuel 0 th p = .timeout := rfl

theorem marked_inside_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_marked_inside_step (__k + 1) (.call_marked_inside th p) =
      tagOutcome kayo_marked_insideOut.ret_marked_inside (KayoProg.run (__kayo_body_marked_inside th p) (runFuel kayo_marked_inside_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_marked_inside th p) (runFuel kayo_marked_inside_step __k) kayo_marked_insideOut.ret_marked_inside

theorem marked_inside_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_marked_inside_fuel (__k + 1) th p = KayoProg.run (__kayo_body_marked_inside th p) (runFuel kayo_marked_inside_step __k) := by
  unfold __kayo_fn_marked_inside_fuel
  rw [marked_inside_raw_succ]
  cases KayoProg.run (__kayo_body_marked_inside th p) (runFuel kayo_marked_inside_step __k) <;> rfl

theorem marked_inside_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_marked_inside_step __k (.call_marked_inside th p) = tagOutcome kayo_marked_insideOut.ret_marked_inside (__kayo_fn_marked_inside_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [marked_inside_raw_succ, marked_inside_succ]

theorem marked_inside_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_marked_insideOut)
    (__h : runFuel kayo_marked_inside_step __k (.call_marked_inside th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_marked_inside __v ∧ __kayo_fn_marked_inside_fuel __k th p = .ok __v := by
  rw [marked_inside_dispatch] at __h
  cases __r : __kayo_fn_marked_inside_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem marked_inside_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_marked_inside (ε := ε) th p) (runFuel kayo_marked_inside_step __k) =
      match __kayo_fn_marked_inside_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_marked_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, marked_inside_dispatch]
  cases __kayo_fn_marked_inside_fuel __k th p <;> rfl

theorem marked_inside_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_marked_inside (ε := Empty) th p) (runFuel kayo_marked_inside_step __k) = __kayo_fn_marked_inside_fuel __k th p := by
  unfold KayoProg.run
  rw [marked_inside_request_eval]
  cases __kayo_fn_marked_inside_fuel __k th p <;> rfl


theorem step_needing_zero (th : Theory) (fuel : Int) (state : KorePattern) :
    __kayo_fn_step_needing_fuel 0 th fuel state = .timeout := rfl

theorem step_needing_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    runFuel kayo_step_needing_step (__k + 1) (.call_step_needing th fuel state) =
      tagOutcome kayo_step_needingOut.ret_step_needing (KayoProg.run (__kayo_body_step_needing th fuel state) (runFuel kayo_step_needing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_step_needing th fuel state) (runFuel kayo_step_needing_step __k) kayo_step_needingOut.ret_step_needing

theorem step_needing_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    __kayo_fn_step_needing_fuel (__k + 1) th fuel state = KayoProg.run (__kayo_body_step_needing th fuel state) (runFuel kayo_step_needing_step __k) := by
  unfold __kayo_fn_step_needing_fuel
  rw [step_needing_raw_succ]
  cases KayoProg.run (__kayo_body_step_needing th fuel state) (runFuel kayo_step_needing_step __k) <;> rfl

theorem step_needing_dispatch (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    runFuel kayo_step_needing_step __k (.call_step_needing th fuel state) = tagOutcome kayo_step_needingOut.ret_step_needing (__kayo_fn_step_needing_fuel __k th fuel state) := by
  cases __k with
  | zero => rfl
  | succ k => rw [step_needing_raw_succ, step_needing_succ]

theorem step_needing_return_tag (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (__out : kayo_step_needingOut)
    (__h : runFuel kayo_step_needing_step __k (.call_step_needing th fuel state) = .ok __out) :
    ∃ __v : (StepOut × Int), __out = .ret_step_needing __v ∧ __kayo_fn_step_needing_fuel __k th fuel state = .ok __v := by
  rw [step_needing_dispatch] at __h
  cases __r : __kayo_fn_step_needing_fuel __k th fuel state <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem step_needing_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    KayoProg.eval (__kayo_req_step_needing (ε := ε) th fuel state) (runFuel kayo_step_needing_step __k) =
      match __kayo_fn_step_needing_fuel __k th fuel state with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_step_needing KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, step_needing_dispatch]
  cases __kayo_fn_step_needing_fuel __k th fuel state <;> rfl

theorem step_needing_request_run (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    KayoProg.run (__kayo_req_step_needing (ε := Empty) th fuel state) (runFuel kayo_step_needing_step __k) = __kayo_fn_step_needing_fuel __k th fuel state := by
  unfold KayoProg.run
  rw [step_needing_request_eval]
  cases __kayo_fn_step_needing_fuel __k th fuel state <;> rfl


theorem bound_keys_zero (p : KorePattern) (acc : (List String)) :
    __kayo_fn_bound_keys_fuel 0 p acc = .timeout := rfl

theorem bound_keys_raw_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_bound_keys_step (__k + 1) (.call_bound_keys p acc) =
      tagOutcome kayo_bound_keysOut.ret_bound_keys (KayoProg.run (__kayo_body_bound_keys p acc) (runFuel kayo_bound_keys_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bound_keys p acc) (runFuel kayo_bound_keys_step __k) kayo_bound_keysOut.ret_bound_keys

theorem bound_keys_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_bound_keys_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_bound_keys p acc) (runFuel kayo_bound_keys_step __k) := by
  unfold __kayo_fn_bound_keys_fuel
  rw [bound_keys_raw_succ]
  cases KayoProg.run (__kayo_body_bound_keys p acc) (runFuel kayo_bound_keys_step __k) <;> rfl

theorem bound_keys_dispatch (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_bound_keys_step __k (.call_bound_keys p acc) = tagOutcome kayo_bound_keysOut.ret_bound_keys (__kayo_fn_bound_keys_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bound_keys_raw_succ, bound_keys_succ]

theorem bound_keys_return_tag (__k : Nat) (p : KorePattern) (acc : (List String)) (__out : kayo_bound_keysOut)
    (__h : runFuel kayo_bound_keys_step __k (.call_bound_keys p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_bound_keys __v ∧ __kayo_fn_bound_keys_fuel __k p acc = .ok __v := by
  rw [bound_keys_dispatch] at __h
  cases __r : __kayo_fn_bound_keys_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bound_keys_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_bound_keys (ε := ε) p acc) (runFuel kayo_bound_keys_step __k) =
      match __kayo_fn_bound_keys_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bound_keys KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bound_keys_dispatch]
  cases __kayo_fn_bound_keys_fuel __k p acc <;> rfl

theorem bound_keys_request_run (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_bound_keys (ε := Empty) p acc) (runFuel kayo_bound_keys_step __k) = __kayo_fn_bound_keys_fuel __k p acc := by
  unfold KayoProg.run
  rw [bound_keys_request_eval]
  cases __kayo_fn_bound_keys_fuel __k p acc <;> rfl


end KayoSpec

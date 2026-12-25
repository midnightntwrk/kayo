module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem loose_raw_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_loose_raw_fuel 0 th p = .timeout := rfl

theorem loose_raw_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_loose_raw_step (__k + 1) (.call_loose_raw th p) =
      tagOutcome kayo_loose_rawOut.ret_loose_raw (KayoProg.run (__kayo_body_loose_raw th p) (runFuel kayo_loose_raw_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_loose_raw th p) (runFuel kayo_loose_raw_step __k) kayo_loose_rawOut.ret_loose_raw

theorem loose_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_loose_raw_fuel (__k + 1) th p = KayoProg.run (__kayo_body_loose_raw th p) (runFuel kayo_loose_raw_step __k) := by
  unfold __kayo_fn_loose_raw_fuel
  rw [loose_raw_raw_succ]
  cases KayoProg.run (__kayo_body_loose_raw th p) (runFuel kayo_loose_raw_step __k) <;> rfl

theorem loose_raw_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_loose_raw_step __k (.call_loose_raw th p) = tagOutcome kayo_loose_rawOut.ret_loose_raw (__kayo_fn_loose_raw_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [loose_raw_raw_succ, loose_raw_succ]

theorem loose_raw_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_loose_rawOut)
    (__h : runFuel kayo_loose_raw_step __k (.call_loose_raw th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_loose_raw __v ∧ __kayo_fn_loose_raw_fuel __k th p = .ok __v := by
  rw [loose_raw_dispatch] at __h
  cases __r : __kayo_fn_loose_raw_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem loose_raw_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_loose_raw (ε := ε) th p) (runFuel kayo_loose_raw_step __k) =
      match __kayo_fn_loose_raw_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_loose_raw KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, loose_raw_dispatch]
  cases __kayo_fn_loose_raw_fuel __k th p <;> rfl

theorem loose_raw_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_loose_raw (ε := Empty) th p) (runFuel kayo_loose_raw_step __k) = __kayo_fn_loose_raw_fuel __k th p := by
  unfold KayoProg.run
  rw [loose_raw_request_eval]
  cases __kayo_fn_loose_raw_fuel __k th p <;> rfl


theorem unread_calls_zero (th : Theory) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_unread_calls_fuel 0 th p acc = .timeout := rfl

theorem unread_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_unread_calls_step (__k + 1) (.call_unread_calls th p acc) =
      tagOutcome kayo_unread_callsOut.ret_unread_calls (KayoProg.run (__kayo_body_unread_calls th p acc) (runFuel kayo_unread_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unread_calls th p acc) (runFuel kayo_unread_calls_step __k) kayo_unread_callsOut.ret_unread_calls

theorem unread_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_unread_calls_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_unread_calls th p acc) (runFuel kayo_unread_calls_step __k) := by
  unfold __kayo_fn_unread_calls_fuel
  rw [unread_calls_raw_succ]
  cases KayoProg.run (__kayo_body_unread_calls th p acc) (runFuel kayo_unread_calls_step __k) <;> rfl

theorem unread_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_unread_calls_step __k (.call_unread_calls th p acc) = tagOutcome kayo_unread_callsOut.ret_unread_calls (__kayo_fn_unread_calls_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unread_calls_raw_succ, unread_calls_succ]

theorem unread_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) (__out : kayo_unread_callsOut)
    (__h : runFuel kayo_unread_calls_step __k (.call_unread_calls th p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_unread_calls __v ∧ __kayo_fn_unread_calls_fuel __k th p acc = .ok __v := by
  rw [unread_calls_dispatch] at __h
  cases __r : __kayo_fn_unread_calls_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unread_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_unread_calls (ε := ε) th p acc) (runFuel kayo_unread_calls_step __k) =
      match __kayo_fn_unread_calls_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unread_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unread_calls_dispatch]
  cases __kayo_fn_unread_calls_fuel __k th p acc <;> rfl

theorem unread_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_unread_calls (ε := Empty) th p acc) (runFuel kayo_unread_calls_step __k) = __kayo_fn_unread_calls_fuel __k th p acc := by
  unfold KayoProg.run
  rw [unread_calls_request_eval]
  cases __kayo_fn_unread_calls_fuel __k th p acc <;> rfl


theorem explore_zero (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    __kayo_fn_explore_fuel 0 th fuel queue seen finals budget = .timeout := rfl

theorem explore_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    runFuel kayo_explore_step (__k + 1) (.call_explore th fuel queue seen finals budget) =
      tagOutcome kayo_exploreOut.ret_explore (KayoProg.run (__kayo_body_explore th fuel queue seen finals budget) (runFuel kayo_explore_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_explore th fuel queue seen finals budget) (runFuel kayo_explore_step __k) kayo_exploreOut.ret_explore

theorem explore_succ (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    __kayo_fn_explore_fuel (__k + 1) th fuel queue seen finals budget = KayoProg.run (__kayo_body_explore th fuel queue seen finals budget) (runFuel kayo_explore_step __k) := by
  unfold __kayo_fn_explore_fuel
  rw [explore_raw_succ]
  cases KayoProg.run (__kayo_body_explore th fuel queue seen finals budget) (runFuel kayo_explore_step __k) <;> rfl

theorem explore_dispatch (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    runFuel kayo_explore_step __k (.call_explore th fuel queue seen finals budget) = tagOutcome kayo_exploreOut.ret_explore (__kayo_fn_explore_fuel __k th fuel queue seen finals budget) := by
  cases __k with
  | zero => rfl
  | succ k => rw [explore_raw_succ, explore_succ]

theorem explore_return_tag (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) (__out : kayo_exploreOut)
    (__h : runFuel kayo_explore_step __k (.call_explore th fuel queue seen finals budget) = .ok __out) :
    ∃ __v : Explored, __out = .ret_explore __v ∧ __kayo_fn_explore_fuel __k th fuel queue seen finals budget = .ok __v := by
  rw [explore_dispatch] at __h
  cases __r : __kayo_fn_explore_fuel __k th fuel queue seen finals budget <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem explore_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    KayoProg.eval (__kayo_req_explore (ε := ε) th fuel queue seen finals budget) (runFuel kayo_explore_step __k) =
      match __kayo_fn_explore_fuel __k th fuel queue seen finals budget with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_explore KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, explore_dispatch]
  cases __kayo_fn_explore_fuel __k th fuel queue seen finals budget <;> rfl

theorem explore_request_run (__k : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) :
    KayoProg.run (__kayo_req_explore (ε := Empty) th fuel queue seen finals budget) (runFuel kayo_explore_step __k) = __kayo_fn_explore_fuel __k th fuel queue seen finals budget := by
  unfold KayoProg.run
  rw [explore_request_eval]
  cases __kayo_fn_explore_fuel __k th fuel queue seen finals budget <;> rfl


end KayoSpec

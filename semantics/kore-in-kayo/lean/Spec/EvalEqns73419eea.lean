module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem withdrawn_zero (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    __kayo_fn_withdrawn_fuel 0 th app p lhs = .timeout := rfl

theorem withdrawn_raw_succ (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    runFuel kayo_withdrawn_step (__k + 1) (.call_withdrawn th app p lhs) =
      tagOutcome kayo_withdrawnOut.ret_withdrawn (KayoProg.run (__kayo_body_withdrawn th app p lhs) (runFuel kayo_withdrawn_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_withdrawn th app p lhs) (runFuel kayo_withdrawn_step __k) kayo_withdrawnOut.ret_withdrawn

theorem withdrawn_succ (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    __kayo_fn_withdrawn_fuel (__k + 1) th app p lhs = KayoProg.run (__kayo_body_withdrawn th app p lhs) (runFuel kayo_withdrawn_step __k) := by
  unfold __kayo_fn_withdrawn_fuel
  rw [withdrawn_raw_succ]
  cases KayoProg.run (__kayo_body_withdrawn th app p lhs) (runFuel kayo_withdrawn_step __k) <;> rfl

theorem withdrawn_dispatch (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    runFuel kayo_withdrawn_step __k (.call_withdrawn th app p lhs) = tagOutcome kayo_withdrawnOut.ret_withdrawn (__kayo_fn_withdrawn_fuel __k th app p lhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [withdrawn_raw_succ, withdrawn_succ]

theorem withdrawn_return_tag (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (__out : kayo_withdrawnOut)
    (__h : runFuel kayo_withdrawn_step __k (.call_withdrawn th app p lhs) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_withdrawn __v ∧ __kayo_fn_withdrawn_fuel __k th app p lhs = .ok __v := by
  rw [withdrawn_dispatch] at __h
  cases __r : __kayo_fn_withdrawn_fuel __k th app p lhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem withdrawn_request_eval {ε : Type} (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    KayoProg.eval (__kayo_req_withdrawn (ε := ε) th app p lhs) (runFuel kayo_withdrawn_step __k) =
      match __kayo_fn_withdrawn_fuel __k th app p lhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_withdrawn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, withdrawn_dispatch]
  cases __kayo_fn_withdrawn_fuel __k th app p lhs <;> rfl

theorem withdrawn_request_run (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) :
    KayoProg.run (__kayo_req_withdrawn (ε := Empty) th app p lhs) (runFuel kayo_withdrawn_step __k) = __kayo_fn_withdrawn_fuel __k th app p lhs := by
  unfold KayoProg.run
  rw [withdrawn_request_eval]
  cases __kayo_fn_withdrawn_fuel __k th app p lhs <;> rfl


theorem witnesses_zero (th : Theory) (s : KoreSort) (depth : Int) :
    __kayo_fn_witnesses_fuel 0 th s depth = .timeout := rfl

theorem witnesses_raw_succ (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) :
    runFuel kayo_witnesses_step (__k + 1) (.call_witnesses th s depth) =
      tagOutcome kayo_witnessesOut.ret_witnesses (KayoProg.run (__kayo_body_witnesses th s depth) (runFuel kayo_witnesses_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_witnesses th s depth) (runFuel kayo_witnesses_step __k) kayo_witnessesOut.ret_witnesses

theorem witnesses_succ (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) :
    __kayo_fn_witnesses_fuel (__k + 1) th s depth = KayoProg.run (__kayo_body_witnesses th s depth) (runFuel kayo_witnesses_step __k) := by
  unfold __kayo_fn_witnesses_fuel
  rw [witnesses_raw_succ]
  cases KayoProg.run (__kayo_body_witnesses th s depth) (runFuel kayo_witnesses_step __k) <;> rfl

theorem witnesses_dispatch (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) :
    runFuel kayo_witnesses_step __k (.call_witnesses th s depth) = tagOutcome kayo_witnessesOut.ret_witnesses (__kayo_fn_witnesses_fuel __k th s depth) := by
  cases __k with
  | zero => rfl
  | succ k => rw [witnesses_raw_succ, witnesses_succ]

theorem witnesses_return_tag (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) (__out : kayo_witnessesOut)
    (__h : runFuel kayo_witnesses_step __k (.call_witnesses th s depth) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_witnesses __v ∧ __kayo_fn_witnesses_fuel __k th s depth = .ok __v := by
  rw [witnesses_dispatch] at __h
  cases __r : __kayo_fn_witnesses_fuel __k th s depth <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem witnesses_request_eval {ε : Type} (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) :
    KayoProg.eval (__kayo_req_witnesses (ε := ε) th s depth) (runFuel kayo_witnesses_step __k) =
      match __kayo_fn_witnesses_fuel __k th s depth with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_witnesses KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, witnesses_dispatch]
  cases __kayo_fn_witnesses_fuel __k th s depth <;> rfl

theorem witnesses_request_run (__k : Nat) (th : Theory) (s : KoreSort) (depth : Int) :
    KayoProg.run (__kayo_req_witnesses (ε := Empty) th s depth) (runFuel kayo_witnesses_step __k) = __kayo_fn_witnesses_fuel __k th s depth := by
  unfold KayoProg.run
  rw [witnesses_request_eval]
  cases __kayo_fn_witnesses_fuel __k th s depth <;> rfl


end KayoSpec

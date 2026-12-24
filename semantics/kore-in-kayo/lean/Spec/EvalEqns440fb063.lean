module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hoisted_zero (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    __kayo_fn_hoisted_fuel 0 cs keys done = .timeout := rfl

theorem hoisted_raw_succ (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    runFuel kayo_hoisted_step (__k + 1) (.call_hoisted cs keys done) =
      tagOutcome kayo_hoistedOut.ret_hoisted (KayoProg.run (__kayo_body_hoisted cs keys done) (runFuel kayo_hoisted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hoisted cs keys done) (runFuel kayo_hoisted_step __k) kayo_hoistedOut.ret_hoisted

theorem hoisted_succ (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    __kayo_fn_hoisted_fuel (__k + 1) cs keys done = KayoProg.run (__kayo_body_hoisted cs keys done) (runFuel kayo_hoisted_step __k) := by
  unfold __kayo_fn_hoisted_fuel
  rw [hoisted_raw_succ]
  cases KayoProg.run (__kayo_body_hoisted cs keys done) (runFuel kayo_hoisted_step __k) <;> rfl

theorem hoisted_dispatch (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    runFuel kayo_hoisted_step __k (.call_hoisted cs keys done) = tagOutcome kayo_hoistedOut.ret_hoisted (__kayo_fn_hoisted_fuel __k cs keys done) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hoisted_raw_succ, hoisted_succ]

theorem hoisted_return_tag (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) (__out : kayo_hoistedOut)
    (__h : runFuel kayo_hoisted_step __k (.call_hoisted cs keys done) = .ok __out) :
    ∃ __v : ((List KorePattern) × (List String)), __out = .ret_hoisted __v ∧ __kayo_fn_hoisted_fuel __k cs keys done = .ok __v := by
  rw [hoisted_dispatch] at __h
  cases __r : __kayo_fn_hoisted_fuel __k cs keys done <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hoisted_request_eval {ε : Type} (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    KayoProg.eval (__kayo_req_hoisted (ε := ε) cs keys done) (runFuel kayo_hoisted_step __k) =
      match __kayo_fn_hoisted_fuel __k cs keys done with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hoisted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hoisted_dispatch]
  cases __kayo_fn_hoisted_fuel __k cs keys done <;> rfl

theorem hoisted_request_run (__k : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) :
    KayoProg.run (__kayo_req_hoisted (ε := Empty) cs keys done) (runFuel kayo_hoisted_step __k) = __kayo_fn_hoisted_fuel __k cs keys done := by
  unfold KayoProg.run
  rw [hoisted_request_eval]
  cases __kayo_fn_hoisted_fuel __k cs keys done <;> rfl


theorem step_zero (th : Theory) (fuel : Int) (state : KorePattern) :
    __kayo_fn_step_fuel 0 th fuel state = .timeout := rfl

theorem step_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    runFuel kayo_step_step (__k + 1) (.call_step th fuel state) =
      tagOutcome kayo_stepOut.ret_step (KayoProg.run (__kayo_body_step th fuel state) (runFuel kayo_step_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_step th fuel state) (runFuel kayo_step_step __k) kayo_stepOut.ret_step

theorem step_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    __kayo_fn_step_fuel (__k + 1) th fuel state = KayoProg.run (__kayo_body_step th fuel state) (runFuel kayo_step_step __k) := by
  unfold __kayo_fn_step_fuel
  rw [step_raw_succ]
  cases KayoProg.run (__kayo_body_step th fuel state) (runFuel kayo_step_step __k) <;> rfl

theorem step_dispatch (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    runFuel kayo_step_step __k (.call_step th fuel state) = tagOutcome kayo_stepOut.ret_step (__kayo_fn_step_fuel __k th fuel state) := by
  cases __k with
  | zero => rfl
  | succ k => rw [step_raw_succ, step_succ]

theorem step_return_tag (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (__out : kayo_stepOut)
    (__h : runFuel kayo_step_step __k (.call_step th fuel state) = .ok __out) :
    ∃ __v : (StepOut × Int), __out = .ret_step __v ∧ __kayo_fn_step_fuel __k th fuel state = .ok __v := by
  rw [step_dispatch] at __h
  cases __r : __kayo_fn_step_fuel __k th fuel state <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem step_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    KayoProg.eval (__kayo_req_step (ε := ε) th fuel state) (runFuel kayo_step_step __k) =
      match __kayo_fn_step_fuel __k th fuel state with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_step KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, step_dispatch]
  cases __kayo_fn_step_fuel __k th fuel state <;> rfl

theorem step_request_run (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) :
    KayoProg.run (__kayo_req_step (ε := Empty) th fuel state) (runFuel kayo_step_step __k) = __kayo_fn_step_fuel __k th fuel state := by
  unfold KayoProg.run
  rw [step_request_eval]
  cases __kayo_fn_step_fuel __k th fuel state <;> rfl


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

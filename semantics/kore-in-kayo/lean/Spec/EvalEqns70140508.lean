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


theorem span_fire_zero (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    __kayo_fn_span_fire_fuel 0 th app p lhs rhs = .timeout := rfl

theorem span_fire_raw_succ (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    runFuel kayo_span_fire_step (__k + 1) (.call_span_fire th app p lhs rhs) =
      tagOutcome kayo_span_fireOut.ret_span_fire (KayoProg.run (__kayo_body_span_fire th app p lhs rhs) (runFuel kayo_span_fire_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_span_fire th app p lhs rhs) (runFuel kayo_span_fire_step __k) kayo_span_fireOut.ret_span_fire

theorem span_fire_succ (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    __kayo_fn_span_fire_fuel (__k + 1) th app p lhs rhs = KayoProg.run (__kayo_body_span_fire th app p lhs rhs) (runFuel kayo_span_fire_step __k) := by
  unfold __kayo_fn_span_fire_fuel
  rw [span_fire_raw_succ]
  cases KayoProg.run (__kayo_body_span_fire th app p lhs rhs) (runFuel kayo_span_fire_step __k) <;> rfl

theorem span_fire_dispatch (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    runFuel kayo_span_fire_step __k (.call_span_fire th app p lhs rhs) = tagOutcome kayo_span_fireOut.ret_span_fire (__kayo_fn_span_fire_fuel __k th app p lhs rhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [span_fire_raw_succ, span_fire_succ]

theorem span_fire_return_tag (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) (__out : kayo_span_fireOut)
    (__h : runFuel kayo_span_fire_step __k (.call_span_fire th app p lhs rhs) = .ok __out) :
    ∃ __v : Fire, __out = .ret_span_fire __v ∧ __kayo_fn_span_fire_fuel __k th app p lhs rhs = .ok __v := by
  rw [span_fire_dispatch] at __h
  cases __r : __kayo_fn_span_fire_fuel __k th app p lhs rhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem span_fire_request_eval {ε : Type} (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    KayoProg.eval (__kayo_req_span_fire (ε := ε) th app p lhs rhs) (runFuel kayo_span_fire_step __k) =
      match __kayo_fn_span_fire_fuel __k th app p lhs rhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_span_fire KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, span_fire_dispatch]
  cases __kayo_fn_span_fire_fuel __k th app p lhs rhs <;> rfl

theorem span_fire_request_run (__k : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) :
    KayoProg.run (__kayo_req_span_fire (ε := Empty) th app p lhs rhs) (runFuel kayo_span_fire_step __k) = __kayo_fn_span_fire_fuel __k th app p lhs rhs := by
  unfold KayoProg.run
  rw [span_fire_request_eval]
  cases __kayo_fn_span_fire_fuel __k th app p lhs rhs <;> rfl


end KayoSpec

module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem spanning_value_zero (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    __kayo_fn_spanning_value_fuel 0 th eqs app = .timeout := rfl

theorem spanning_value_raw_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    runFuel kayo_spanning_value_step (__k + 1) (.call_spanning_value th eqs app) =
      tagOutcome kayo_spanning_valueOut.ret_spanning_value (KayoProg.run (__kayo_body_spanning_value th eqs app) (runFuel kayo_spanning_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_spanning_value th eqs app) (runFuel kayo_spanning_value_step __k) kayo_spanning_valueOut.ret_spanning_value

theorem spanning_value_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    __kayo_fn_spanning_value_fuel (__k + 1) th eqs app = KayoProg.run (__kayo_body_spanning_value th eqs app) (runFuel kayo_spanning_value_step __k) := by
  unfold __kayo_fn_spanning_value_fuel
  rw [spanning_value_raw_succ]
  cases KayoProg.run (__kayo_body_spanning_value th eqs app) (runFuel kayo_spanning_value_step __k) <;> rfl

theorem spanning_value_dispatch (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    runFuel kayo_spanning_value_step __k (.call_spanning_value th eqs app) = tagOutcome kayo_spanning_valueOut.ret_spanning_value (__kayo_fn_spanning_value_fuel __k th eqs app) := by
  cases __k with
  | zero => rfl
  | succ k => rw [spanning_value_raw_succ, spanning_value_succ]

theorem spanning_value_return_tag (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) (__out : kayo_spanning_valueOut)
    (__h : runFuel kayo_spanning_value_step __k (.call_spanning_value th eqs app) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_spanning_value __v ∧ __kayo_fn_spanning_value_fuel __k th eqs app = .ok __v := by
  rw [spanning_value_dispatch] at __h
  cases __r : __kayo_fn_spanning_value_fuel __k th eqs app <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem spanning_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    KayoProg.eval (__kayo_req_spanning_value (ε := ε) th eqs app) (runFuel kayo_spanning_value_step __k) =
      match __kayo_fn_spanning_value_fuel __k th eqs app with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_spanning_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, spanning_value_dispatch]
  cases __kayo_fn_spanning_value_fuel __k th eqs app <;> rfl

theorem spanning_value_request_run (__k : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) :
    KayoProg.run (__kayo_req_spanning_value (ε := Empty) th eqs app) (runFuel kayo_spanning_value_step __k) = __kayo_fn_spanning_value_fuel __k th eqs app := by
  unfold KayoProg.run
  rw [spanning_value_request_eval]
  cases __kayo_fn_spanning_value_fuel __k th eqs app <;> rfl


theorem stray_zero (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel 0 env keys p = .timeout := rfl

theorem stray_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step (__k + 1) (.call_stray env keys p) =
      tagOutcome kayo_strayOut.ret_stray (KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) kayo_strayOut.ret_stray

theorem stray_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel (__k + 1) env keys p = KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) := by
  unfold __kayo_fn_stray_fuel
  rw [stray_raw_succ]
  cases KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) <;> rfl

theorem stray_dispatch (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step __k (.call_stray env keys p) = tagOutcome kayo_strayOut.ret_stray (__kayo_fn_stray_fuel __k env keys p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stray_raw_succ, stray_succ]

theorem stray_return_tag (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) (__out : kayo_strayOut)
    (__h : runFuel kayo_stray_step __k (.call_stray env keys p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stray __v ∧ __kayo_fn_stray_fuel __k env keys p = .ok __v := by
  rw [stray_dispatch] at __h
  cases __r : __kayo_fn_stray_fuel __k env keys p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stray_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stray (ε := ε) env keys p) (runFuel kayo_stray_step __k) =
      match __kayo_fn_stray_fuel __k env keys p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stray KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stray_dispatch]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl

theorem stray_request_run (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_stray (ε := Empty) env keys p) (runFuel kayo_stray_step __k) = __kayo_fn_stray_fuel __k env keys p := by
  unfold KayoProg.run
  rw [stray_request_eval]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl


theorem unsure_parts_zero (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_unsure_parts_fuel 0 th p inside acc = .timeout := rfl

theorem unsure_parts_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_unsure_parts_step (__k + 1) (.call_unsure_parts th p inside acc) =
      tagOutcome kayo_unsure_partsOut.ret_unsure_parts (KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) kayo_unsure_partsOut.ret_unsure_parts

theorem unsure_parts_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_unsure_parts_fuel (__k + 1) th p inside acc = KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) := by
  unfold __kayo_fn_unsure_parts_fuel
  rw [unsure_parts_raw_succ]
  cases KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) <;> rfl

theorem unsure_parts_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_unsure_parts_step __k (.call_unsure_parts th p inside acc) = tagOutcome kayo_unsure_partsOut.ret_unsure_parts (__kayo_fn_unsure_parts_fuel __k th p inside acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsure_parts_raw_succ, unsure_parts_succ]

theorem unsure_parts_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) (__out : kayo_unsure_partsOut)
    (__h : runFuel kayo_unsure_parts_step __k (.call_unsure_parts th p inside acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_unsure_parts __v ∧ __kayo_fn_unsure_parts_fuel __k th p inside acc = .ok __v := by
  rw [unsure_parts_dispatch] at __h
  cases __r : __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsure_parts_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_unsure_parts (ε := ε) th p inside acc) (runFuel kayo_unsure_parts_step __k) =
      match __kayo_fn_unsure_parts_fuel __k th p inside acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsure_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsure_parts_dispatch]
  cases __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rfl

theorem unsure_parts_request_run (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_unsure_parts (ε := Empty) th p inside acc) (runFuel kayo_unsure_parts_step __k) = __kayo_fn_unsure_parts_fuel __k th p inside acc := by
  unfold KayoProg.run
  rw [unsure_parts_request_eval]
  cases __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rfl


end KayoSpec

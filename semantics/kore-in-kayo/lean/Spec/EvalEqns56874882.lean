module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ground_ctor_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_ground_ctor_fuel 0 th p = .timeout := rfl

theorem ground_ctor_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_ground_ctor_step (__k + 1) (.call_ground_ctor th p) =
      tagOutcome kayo_ground_ctorOut.ret_ground_ctor (KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) kayo_ground_ctorOut.ret_ground_ctor

theorem ground_ctor_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_ground_ctor_fuel (__k + 1) th p = KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) := by
  unfold __kayo_fn_ground_ctor_fuel
  rw [ground_ctor_raw_succ]
  cases KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) <;> rfl

theorem ground_ctor_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_ground_ctor_step __k (.call_ground_ctor th p) = tagOutcome kayo_ground_ctorOut.ret_ground_ctor (__kayo_fn_ground_ctor_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ground_ctor_raw_succ, ground_ctor_succ]

theorem ground_ctor_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_ground_ctorOut)
    (__h : runFuel kayo_ground_ctor_step __k (.call_ground_ctor th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ground_ctor __v ∧ __kayo_fn_ground_ctor_fuel __k th p = .ok __v := by
  rw [ground_ctor_dispatch] at __h
  cases __r : __kayo_fn_ground_ctor_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ground_ctor_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_ground_ctor (ε := ε) th p) (runFuel kayo_ground_ctor_step __k) =
      match __kayo_fn_ground_ctor_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ground_ctor KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ground_ctor_dispatch]
  cases __kayo_fn_ground_ctor_fuel __k th p <;> rfl

theorem ground_ctor_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_ground_ctor (ε := Empty) th p) (runFuel kayo_ground_ctor_step __k) = __kayo_fn_ground_ctor_fuel __k th p := by
  unfold KayoProg.run
  rw [ground_ctor_request_eval]
  cases __kayo_fn_ground_ctor_fuel __k th p <;> rfl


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


end KayoSpec

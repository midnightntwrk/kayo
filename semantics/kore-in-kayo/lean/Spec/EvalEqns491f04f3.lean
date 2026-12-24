module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem first_open_zero (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_first_open_fuel 0 env keys p = .timeout := rfl

theorem first_open_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_first_open_step (__k + 1) (.call_first_open env keys p) =
      tagOutcome kayo_first_openOut.ret_first_open (KayoProg.run (__kayo_body_first_open env keys p) (runFuel kayo_first_open_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_first_open env keys p) (runFuel kayo_first_open_step __k) kayo_first_openOut.ret_first_open

theorem first_open_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_first_open_fuel (__k + 1) env keys p = KayoProg.run (__kayo_body_first_open env keys p) (runFuel kayo_first_open_step __k) := by
  unfold __kayo_fn_first_open_fuel
  rw [first_open_raw_succ]
  cases KayoProg.run (__kayo_body_first_open env keys p) (runFuel kayo_first_open_step __k) <;> rfl

theorem first_open_dispatch (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_first_open_step __k (.call_first_open env keys p) = tagOutcome kayo_first_openOut.ret_first_open (__kayo_fn_first_open_fuel __k env keys p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [first_open_raw_succ, first_open_succ]

theorem first_open_return_tag (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) (__out : kayo_first_openOut)
    (__h : runFuel kayo_first_open_step __k (.call_first_open env keys p) = .ok __out) :
    ∃ __v : (Option KoreElemVar), __out = .ret_first_open __v ∧ __kayo_fn_first_open_fuel __k env keys p = .ok __v := by
  rw [first_open_dispatch] at __h
  cases __r : __kayo_fn_first_open_fuel __k env keys p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem first_open_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_first_open (ε := ε) env keys p) (runFuel kayo_first_open_step __k) =
      match __kayo_fn_first_open_fuel __k env keys p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_first_open KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, first_open_dispatch]
  cases __kayo_fn_first_open_fuel __k env keys p <;> rfl

theorem first_open_request_run (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_first_open (ε := Empty) env keys p) (runFuel kayo_first_open_step __k) = __kayo_fn_first_open_fuel __k env keys p := by
  unfold KayoProg.run
  rw [first_open_request_eval]
  cases __kayo_fn_first_open_fuel __k env keys p <;> rfl


theorem held_app_zero (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    __kayo_fn_held_app_fuel 0 th k f ss ps = .timeout := rfl

theorem held_app_raw_succ (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_held_app_step (__k + 1) (.call_held_app th k f ss ps) =
      tagOutcome kayo_held_appOut.ret_held_app (KayoProg.run (__kayo_body_held_app th k f ss ps) (runFuel kayo_held_app_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_app th k f ss ps) (runFuel kayo_held_app_step __k) kayo_held_appOut.ret_held_app

theorem held_app_succ (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    __kayo_fn_held_app_fuel (__k + 1) th k f ss ps = KayoProg.run (__kayo_body_held_app th k f ss ps) (runFuel kayo_held_app_step __k) := by
  unfold __kayo_fn_held_app_fuel
  rw [held_app_raw_succ]
  cases KayoProg.run (__kayo_body_held_app th k f ss ps) (runFuel kayo_held_app_step __k) <;> rfl

theorem held_app_dispatch (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_held_app_step __k (.call_held_app th k f ss ps) = tagOutcome kayo_held_appOut.ret_held_app (__kayo_fn_held_app_fuel __k th k f ss ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_app_raw_succ, held_app_succ]

theorem held_app_return_tag (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) (__out : kayo_held_appOut)
    (__h : runFuel kayo_held_app_step __k (.call_held_app th k f ss ps) = .ok __out) :
    ∃ __v : Bool, __out = .ret_held_app __v ∧ __kayo_fn_held_app_fuel __k th k f ss ps = .ok __v := by
  rw [held_app_dispatch] at __h
  cases __r : __kayo_fn_held_app_fuel __k th k f ss ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_app_request_eval {ε : Type} (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_app (ε := ε) th k f ss ps) (runFuel kayo_held_app_step __k) =
      match __kayo_fn_held_app_fuel __k th k f ss ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_app_dispatch]
  cases __kayo_fn_held_app_fuel __k th k f ss ps <;> rfl

theorem held_app_request_run (__k : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_app (ε := Empty) th k f ss ps) (runFuel kayo_held_app_step __k) = __kayo_fn_held_app_fuel __k th k f ss ps := by
  unfold KayoProg.run
  rw [held_app_request_eval]
  cases __kayo_fn_held_app_fuel __k th k f ss ps <;> rfl


end KayoSpec

module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem held_literals_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_held_literals_fuel 0 th p acc = .timeout := rfl

theorem held_literals_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_held_literals_step (__k + 1) (.call_held_literals th p acc) =
      tagOutcome kayo_held_literalsOut.ret_held_literals (KayoProg.run (__kayo_body_held_literals th p acc) (runFuel kayo_held_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_literals th p acc) (runFuel kayo_held_literals_step __k) kayo_held_literalsOut.ret_held_literals

theorem held_literals_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_held_literals_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_held_literals th p acc) (runFuel kayo_held_literals_step __k) := by
  unfold __kayo_fn_held_literals_fuel
  rw [held_literals_raw_succ]
  cases KayoProg.run (__kayo_body_held_literals th p acc) (runFuel kayo_held_literals_step __k) <;> rfl

theorem held_literals_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_held_literals_step __k (.call_held_literals th p acc) = tagOutcome kayo_held_literalsOut.ret_held_literals (__kayo_fn_held_literals_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_literals_raw_succ, held_literals_succ]

theorem held_literals_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_held_literalsOut)
    (__h : runFuel kayo_held_literals_step __k (.call_held_literals th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_held_literals __v ∧ __kayo_fn_held_literals_fuel __k th p acc = .ok __v := by
  rw [held_literals_dispatch] at __h
  cases __r : __kayo_fn_held_literals_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_literals_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_literals (ε := ε) th p acc) (runFuel kayo_held_literals_step __k) =
      match __kayo_fn_held_literals_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_literals_dispatch]
  cases __kayo_fn_held_literals_fuel __k th p acc <;> rfl

theorem held_literals_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_literals (ε := Empty) th p acc) (runFuel kayo_held_literals_step __k) = __kayo_fn_held_literals_fuel __k th p acc := by
  unfold KayoProg.run
  rw [held_literals_request_eval]
  cases __kayo_fn_held_literals_fuel __k th p acc <;> rfl


theorem stated_valued_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_stated_valued_fuel 0 th p = .timeout := rfl

theorem stated_valued_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stated_valued_step (__k + 1) (.call_stated_valued th p) =
      tagOutcome kayo_stated_valuedOut.ret_stated_valued (KayoProg.run (__kayo_body_stated_valued th p) (runFuel kayo_stated_valued_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stated_valued th p) (runFuel kayo_stated_valued_step __k) kayo_stated_valuedOut.ret_stated_valued

theorem stated_valued_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_stated_valued_fuel (__k + 1) th p = KayoProg.run (__kayo_body_stated_valued th p) (runFuel kayo_stated_valued_step __k) := by
  unfold __kayo_fn_stated_valued_fuel
  rw [stated_valued_raw_succ]
  cases KayoProg.run (__kayo_body_stated_valued th p) (runFuel kayo_stated_valued_step __k) <;> rfl

theorem stated_valued_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stated_valued_step __k (.call_stated_valued th p) = tagOutcome kayo_stated_valuedOut.ret_stated_valued (__kayo_fn_stated_valued_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stated_valued_raw_succ, stated_valued_succ]

theorem stated_valued_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_stated_valuedOut)
    (__h : runFuel kayo_stated_valued_step __k (.call_stated_valued th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stated_valued __v ∧ __kayo_fn_stated_valued_fuel __k th p = .ok __v := by
  rw [stated_valued_dispatch] at __h
  cases __r : __kayo_fn_stated_valued_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stated_valued_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stated_valued (ε := ε) th p) (runFuel kayo_stated_valued_step __k) =
      match __kayo_fn_stated_valued_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stated_valued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stated_valued_dispatch]
  cases __kayo_fn_stated_valued_fuel __k th p <;> rfl

theorem stated_valued_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_stated_valued (ε := Empty) th p) (runFuel kayo_stated_valued_step __k) = __kayo_fn_stated_valued_fuel __k th p := by
  unfold KayoProg.run
  rw [stated_valued_request_eval]
  cases __kayo_fn_stated_valued_fuel __k th p <;> rfl


theorem tied_values_zero (th : Theory) (app : KorePattern) :
    __kayo_fn_tied_values_fuel 0 th app = .timeout := rfl

theorem tied_values_raw_succ (__k : Nat) (th : Theory) (app : KorePattern) :
    runFuel kayo_tied_values_step (__k + 1) (.call_tied_values th app) =
      tagOutcome kayo_tied_valuesOut.ret_tied_values (KayoProg.run (__kayo_body_tied_values th app) (runFuel kayo_tied_values_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tied_values th app) (runFuel kayo_tied_values_step __k) kayo_tied_valuesOut.ret_tied_values

theorem tied_values_succ (__k : Nat) (th : Theory) (app : KorePattern) :
    __kayo_fn_tied_values_fuel (__k + 1) th app = KayoProg.run (__kayo_body_tied_values th app) (runFuel kayo_tied_values_step __k) := by
  unfold __kayo_fn_tied_values_fuel
  rw [tied_values_raw_succ]
  cases KayoProg.run (__kayo_body_tied_values th app) (runFuel kayo_tied_values_step __k) <;> rfl

theorem tied_values_dispatch (__k : Nat) (th : Theory) (app : KorePattern) :
    runFuel kayo_tied_values_step __k (.call_tied_values th app) = tagOutcome kayo_tied_valuesOut.ret_tied_values (__kayo_fn_tied_values_fuel __k th app) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tied_values_raw_succ, tied_values_succ]

theorem tied_values_return_tag (__k : Nat) (th : Theory) (app : KorePattern) (__out : kayo_tied_valuesOut)
    (__h : runFuel kayo_tied_values_step __k (.call_tied_values th app) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_tied_values __v ∧ __kayo_fn_tied_values_fuel __k th app = .ok __v := by
  rw [tied_values_dispatch] at __h
  cases __r : __kayo_fn_tied_values_fuel __k th app <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tied_values_request_eval {ε : Type} (__k : Nat) (th : Theory) (app : KorePattern) :
    KayoProg.eval (__kayo_req_tied_values (ε := ε) th app) (runFuel kayo_tied_values_step __k) =
      match __kayo_fn_tied_values_fuel __k th app with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tied_values KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tied_values_dispatch]
  cases __kayo_fn_tied_values_fuel __k th app <;> rfl

theorem tied_values_request_run (__k : Nat) (th : Theory) (app : KorePattern) :
    KayoProg.run (__kayo_req_tied_values (ε := Empty) th app) (runFuel kayo_tied_values_step __k) = __kayo_fn_tied_values_fuel __k th app := by
  unfold KayoProg.run
  rw [tied_values_request_eval]
  cases __kayo_fn_tied_values_fuel __k th app <;> rfl


end KayoSpec

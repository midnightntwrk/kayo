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


theorem consult_zero (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    __kayo_fn_consult_fuel 0 th start cited rounds = .timeout := rfl

theorem consult_raw_succ (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    runFuel kayo_consult_step (__k + 1) (.call_consult th start cited rounds) =
      tagOutcome kayo_consultOut.ret_consult (KayoProg.run (__kayo_body_consult th start cited rounds) (runFuel kayo_consult_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consult th start cited rounds) (runFuel kayo_consult_step __k) kayo_consultOut.ret_consult

theorem consult_succ (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    __kayo_fn_consult_fuel (__k + 1) th start cited rounds = KayoProg.run (__kayo_body_consult th start cited rounds) (runFuel kayo_consult_step __k) := by
  unfold __kayo_fn_consult_fuel
  rw [consult_raw_succ]
  cases KayoProg.run (__kayo_body_consult th start cited rounds) (runFuel kayo_consult_step __k) <;> rfl

theorem consult_dispatch (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    runFuel kayo_consult_step __k (.call_consult th start cited rounds) = tagOutcome kayo_consultOut.ret_consult (__kayo_fn_consult_fuel __k th start cited rounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consult_raw_succ, consult_succ]

theorem consult_return_tag (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) (__out : kayo_consultOut)
    (__h : runFuel kayo_consult_step __k (.call_consult th start cited rounds) = .ok __out) :
    ∃ __v : KoreEnd, __out = .ret_consult __v ∧ __kayo_fn_consult_fuel __k th start cited rounds = .ok __v := by
  rw [consult_dispatch] at __h
  cases __r : __kayo_fn_consult_fuel __k th start cited rounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consult_request_eval {ε : Type} (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    KayoProg.eval (__kayo_req_consult (ε := ε) th start cited rounds) (runFuel kayo_consult_step __k) =
      match __kayo_fn_consult_fuel __k th start cited rounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consult KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consult_dispatch]
  cases __kayo_fn_consult_fuel __k th start cited rounds <;> rfl

theorem consult_request_run (__k : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) :
    KayoProg.run (__kayo_req_consult (ε := Empty) th start cited rounds) (runFuel kayo_consult_step __k) = __kayo_fn_consult_fuel __k th start cited rounds := by
  unfold KayoProg.run
  rw [consult_request_eval]
  cases __kayo_fn_consult_fuel __k th start cited rounds <;> rfl


theorem count_var_zero (k : String) (p : KorePattern) :
    __kayo_fn_count_var_fuel 0 k p = .timeout := rfl

theorem count_var_raw_succ (__k : Nat) (k : String) (p : KorePattern) :
    runFuel kayo_count_var_step (__k + 1) (.call_count_var k p) =
      tagOutcome kayo_count_varOut.ret_count_var (KayoProg.run (__kayo_body_count_var k p) (runFuel kayo_count_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_count_var k p) (runFuel kayo_count_var_step __k) kayo_count_varOut.ret_count_var

theorem count_var_succ (__k : Nat) (k : String) (p : KorePattern) :
    __kayo_fn_count_var_fuel (__k + 1) k p = KayoProg.run (__kayo_body_count_var k p) (runFuel kayo_count_var_step __k) := by
  unfold __kayo_fn_count_var_fuel
  rw [count_var_raw_succ]
  cases KayoProg.run (__kayo_body_count_var k p) (runFuel kayo_count_var_step __k) <;> rfl

theorem count_var_dispatch (__k : Nat) (k : String) (p : KorePattern) :
    runFuel kayo_count_var_step __k (.call_count_var k p) = tagOutcome kayo_count_varOut.ret_count_var (__kayo_fn_count_var_fuel __k k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [count_var_raw_succ, count_var_succ]

theorem count_var_return_tag (__k : Nat) (k : String) (p : KorePattern) (__out : kayo_count_varOut)
    (__h : runFuel kayo_count_var_step __k (.call_count_var k p) = .ok __out) :
    ∃ __v : Int, __out = .ret_count_var __v ∧ __kayo_fn_count_var_fuel __k k p = .ok __v := by
  rw [count_var_dispatch] at __h
  cases __r : __kayo_fn_count_var_fuel __k k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem count_var_request_eval {ε : Type} (__k : Nat) (k : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_count_var (ε := ε) k p) (runFuel kayo_count_var_step __k) =
      match __kayo_fn_count_var_fuel __k k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_count_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, count_var_dispatch]
  cases __kayo_fn_count_var_fuel __k k p <;> rfl

theorem count_var_request_run (__k : Nat) (k : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_count_var (ε := Empty) k p) (runFuel kayo_count_var_step __k) = __kayo_fn_count_var_fuel __k k p := by
  unfold KayoProg.run
  rw [count_var_request_eval]
  cases __kayo_fn_count_var_fuel __k k p <;> rfl


end KayoSpec

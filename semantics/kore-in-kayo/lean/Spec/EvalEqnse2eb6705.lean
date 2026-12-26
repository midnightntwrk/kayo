module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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

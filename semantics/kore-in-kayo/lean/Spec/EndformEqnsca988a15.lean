module
public import Spec.Endform

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ef_number_zero (free : (List String)) (n : Int) :
    __kayo_fn_ef_number_fuel 0 free n = .timeout := rfl

theorem ef_number_raw_succ (__k : Nat) (free : (List String)) (n : Int) :
    runFuel kayo_ef_number_step (__k + 1) (.call_ef_number free n) =
      tagOutcome kayo_ef_numberOut.ret_ef_number (KayoProg.run (__kayo_body_ef_number free n) (runFuel kayo_ef_number_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ef_number free n) (runFuel kayo_ef_number_step __k) kayo_ef_numberOut.ret_ef_number

theorem ef_number_succ (__k : Nat) (free : (List String)) (n : Int) :
    __kayo_fn_ef_number_fuel (__k + 1) free n = KayoProg.run (__kayo_body_ef_number free n) (runFuel kayo_ef_number_step __k) := by
  unfold __kayo_fn_ef_number_fuel
  rw [ef_number_raw_succ]
  cases KayoProg.run (__kayo_body_ef_number free n) (runFuel kayo_ef_number_step __k) <;> rfl

theorem ef_number_dispatch (__k : Nat) (free : (List String)) (n : Int) :
    runFuel kayo_ef_number_step __k (.call_ef_number free n) = tagOutcome kayo_ef_numberOut.ret_ef_number (__kayo_fn_ef_number_fuel __k free n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ef_number_raw_succ, ef_number_succ]

theorem ef_number_return_tag (__k : Nat) (free : (List String)) (n : Int) (__out : kayo_ef_numberOut)
    (__h : runFuel kayo_ef_number_step __k (.call_ef_number free n) = .ok __out) :
    ∃ __v : Int, __out = .ret_ef_number __v ∧ __kayo_fn_ef_number_fuel __k free n = .ok __v := by
  rw [ef_number_dispatch] at __h
  cases __r : __kayo_fn_ef_number_fuel __k free n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ef_number_request_eval {ε : Type} (__k : Nat) (free : (List String)) (n : Int) :
    KayoProg.eval (__kayo_req_ef_number (ε := ε) free n) (runFuel kayo_ef_number_step __k) =
      match __kayo_fn_ef_number_fuel __k free n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ef_number KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ef_number_dispatch]
  cases __kayo_fn_ef_number_fuel __k free n <;> rfl

theorem ef_number_request_run (__k : Nat) (free : (List String)) (n : Int) :
    KayoProg.run (__kayo_req_ef_number (ε := Empty) free n) (runFuel kayo_ef_number_step __k) = __kayo_fn_ef_number_fuel __k free n := by
  unfold KayoProg.run
  rw [ef_number_request_eval]
  cases __kayo_fn_ef_number_fuel __k free n <;> rfl


theorem end_pattern_zero (p : KorePattern) :
    __kayo_fn_end_pattern_fuel 0 p = .timeout := rfl

theorem end_pattern_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_end_pattern_step (__k + 1) (.call_end_pattern p) =
      tagOutcome kayo_end_patternOut.ret_end_pattern (KayoProg.run (__kayo_body_end_pattern p) (runFuel kayo_end_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_end_pattern p) (runFuel kayo_end_pattern_step __k) kayo_end_patternOut.ret_end_pattern

theorem end_pattern_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_end_pattern_fuel (__k + 1) p = KayoProg.run (__kayo_body_end_pattern p) (runFuel kayo_end_pattern_step __k) := by
  unfold __kayo_fn_end_pattern_fuel
  rw [end_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_end_pattern p) (runFuel kayo_end_pattern_step __k) <;> rfl

theorem end_pattern_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_end_pattern_step __k (.call_end_pattern p) = tagOutcome kayo_end_patternOut.ret_end_pattern (__kayo_fn_end_pattern_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [end_pattern_raw_succ, end_pattern_succ]

theorem end_pattern_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_end_patternOut)
    (__h : runFuel kayo_end_pattern_step __k (.call_end_pattern p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_end_pattern __v ∧ __kayo_fn_end_pattern_fuel __k p = .ok __v := by
  rw [end_pattern_dispatch] at __h
  cases __r : __kayo_fn_end_pattern_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem end_pattern_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_end_pattern (ε := ε) p) (runFuel kayo_end_pattern_step __k) =
      match __kayo_fn_end_pattern_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_end_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, end_pattern_dispatch]
  cases __kayo_fn_end_pattern_fuel __k p <;> rfl

theorem end_pattern_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_end_pattern (ε := Empty) p) (runFuel kayo_end_pattern_step __k) = __kayo_fn_end_pattern_fuel __k p := by
  unfold KayoProg.run
  rw [end_pattern_request_eval]
  cases __kayo_fn_end_pattern_fuel __k p <;> rfl


end KayoSpec

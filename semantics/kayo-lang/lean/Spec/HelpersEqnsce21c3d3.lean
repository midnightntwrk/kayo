module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem parse_float_magnitude_bits_zero (text : String) (is_f32 : Bool) :
    __kayo_fn_parse_float_magnitude_bits_fuel 0 text is_f32 = .timeout := rfl

theorem parse_float_magnitude_bits_raw_succ (__k : Nat) (text : String) (is_f32 : Bool) :
    runFuel kayo_parse_float_magnitude_bits_step (__k + 1) (.call_parse_float_magnitude_bits text is_f32) =
      tagOutcome kayo_parse_float_magnitude_bitsOut.ret_parse_float_magnitude_bits (KayoProg.run (__kayo_body_parse_float_magnitude_bits text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_float_magnitude_bits text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k) kayo_parse_float_magnitude_bitsOut.ret_parse_float_magnitude_bits

theorem parse_float_magnitude_bits_succ (__k : Nat) (text : String) (is_f32 : Bool) :
    __kayo_fn_parse_float_magnitude_bits_fuel (__k + 1) text is_f32 = KayoProg.run (__kayo_body_parse_float_magnitude_bits text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k) := by
  unfold __kayo_fn_parse_float_magnitude_bits_fuel
  rw [parse_float_magnitude_bits_raw_succ]
  cases KayoProg.run (__kayo_body_parse_float_magnitude_bits text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k) <;> rfl

theorem parse_float_magnitude_bits_dispatch (__k : Nat) (text : String) (is_f32 : Bool) :
    runFuel kayo_parse_float_magnitude_bits_step __k (.call_parse_float_magnitude_bits text is_f32) = tagOutcome kayo_parse_float_magnitude_bitsOut.ret_parse_float_magnitude_bits (__kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_float_magnitude_bits_raw_succ, parse_float_magnitude_bits_succ]

theorem parse_float_magnitude_bits_return_tag (__k : Nat) (text : String) (is_f32 : Bool) (__out : kayo_parse_float_magnitude_bitsOut)
    (__h : runFuel kayo_parse_float_magnitude_bits_step __k (.call_parse_float_magnitude_bits text is_f32) = .ok __out) :
    ∃ __v : Int, __out = .ret_parse_float_magnitude_bits __v ∧ __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 = .ok __v := by
  rw [parse_float_magnitude_bits_dispatch] at __h
  cases __r : __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_float_magnitude_bits_request_eval {ε : Type} (__k : Nat) (text : String) (is_f32 : Bool) :
    KayoProg.eval (__kayo_req_parse_float_magnitude_bits (ε := ε) text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k) =
      match __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_float_magnitude_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_float_magnitude_bits_dispatch]
  cases __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 <;> rfl

theorem parse_float_magnitude_bits_request_run (__k : Nat) (text : String) (is_f32 : Bool) :
    KayoProg.run (__kayo_req_parse_float_magnitude_bits (ε := Empty) text is_f32) (runFuel kayo_parse_float_magnitude_bits_step __k) = __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 := by
  unfold KayoProg.run
  rw [parse_float_magnitude_bits_request_eval]
  cases __kayo_fn_parse_float_magnitude_bits_fuel __k text is_f32 <;> rfl


end KayoSpec

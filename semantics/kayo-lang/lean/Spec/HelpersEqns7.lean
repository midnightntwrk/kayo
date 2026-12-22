module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem pow_nat_zero (base : Int) (exp : Int) :
    __kayo_fn_pow_nat_fuel 0 base exp = .timeout := rfl

theorem pow_nat_raw_succ (__k : Nat) (base : Int) (exp : Int) :
    runFuel kayo_pow_nat_step (__k + 1) (.call_pow_nat base exp) =
      tagOutcome kayo_pow_natOut.ret_pow_nat (KayoProg.run (__kayo_body_pow_nat base exp) (runFuel kayo_pow_nat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pow_nat base exp) (runFuel kayo_pow_nat_step __k) kayo_pow_natOut.ret_pow_nat

theorem pow_nat_succ (__k : Nat) (base : Int) (exp : Int) :
    __kayo_fn_pow_nat_fuel (__k + 1) base exp = KayoProg.run (__kayo_body_pow_nat base exp) (runFuel kayo_pow_nat_step __k) := by
  unfold __kayo_fn_pow_nat_fuel
  rw [pow_nat_raw_succ]
  cases KayoProg.run (__kayo_body_pow_nat base exp) (runFuel kayo_pow_nat_step __k) <;> rfl

theorem pow_nat_dispatch (__k : Nat) (base : Int) (exp : Int) :
    runFuel kayo_pow_nat_step __k (.call_pow_nat base exp) = tagOutcome kayo_pow_natOut.ret_pow_nat (__kayo_fn_pow_nat_fuel __k base exp) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pow_nat_raw_succ, pow_nat_succ]

theorem pow_nat_return_tag (__k : Nat) (base : Int) (exp : Int) (__out : kayo_pow_natOut)
    (__h : runFuel kayo_pow_nat_step __k (.call_pow_nat base exp) = .ok __out) :
    ∃ __v : Int, __out = .ret_pow_nat __v ∧ __kayo_fn_pow_nat_fuel __k base exp = .ok __v := by
  rw [pow_nat_dispatch] at __h
  cases __r : __kayo_fn_pow_nat_fuel __k base exp <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pow_nat_request_eval {ε : Type} (__k : Nat) (base : Int) (exp : Int) :
    KayoProg.eval (__kayo_req_pow_nat (ε := ε) base exp) (runFuel kayo_pow_nat_step __k) =
      match __kayo_fn_pow_nat_fuel __k base exp with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pow_nat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pow_nat_dispatch]
  cases __kayo_fn_pow_nat_fuel __k base exp <;> rfl

theorem pow_nat_request_run (__k : Nat) (base : Int) (exp : Int) :
    KayoProg.run (__kayo_req_pow_nat (ε := Empty) base exp) (runFuel kayo_pow_nat_step __k) = __kayo_fn_pow_nat_fuel __k base exp := by
  unfold KayoProg.run
  rw [pow_nat_request_eval]
  cases __kayo_fn_pow_nat_fuel __k base exp <;> rfl


theorem parse_dec_float_digits_zero (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    __kayo_fn_parse_dec_float_digits_fuel 0 s pos len in_frac mant frac_digits = .timeout := rfl

theorem parse_dec_float_digits_raw_succ (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    runFuel kayo_parse_dec_float_digits_step (__k + 1) (.call_parse_dec_float_digits s pos len in_frac mant frac_digits) =
      tagOutcome kayo_parse_dec_float_digitsOut.ret_parse_dec_float_digits (KayoProg.run (__kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k) kayo_parse_dec_float_digitsOut.ret_parse_dec_float_digits

theorem parse_dec_float_digits_succ (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    __kayo_fn_parse_dec_float_digits_fuel (__k + 1) s pos len in_frac mant frac_digits = KayoProg.run (__kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k) := by
  unfold __kayo_fn_parse_dec_float_digits_fuel
  rw [parse_dec_float_digits_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k) <;> rfl

theorem parse_dec_float_digits_dispatch (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    runFuel kayo_parse_dec_float_digits_step __k (.call_parse_dec_float_digits s pos len in_frac mant frac_digits) = tagOutcome kayo_parse_dec_float_digitsOut.ret_parse_dec_float_digits (__kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_float_digits_raw_succ, parse_dec_float_digits_succ]

theorem parse_dec_float_digits_return_tag (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) (__out : kayo_parse_dec_float_digitsOut)
    (__h : runFuel kayo_parse_dec_float_digits_step __k (.call_parse_dec_float_digits s pos len in_frac mant frac_digits) = .ok __out) :
    ∃ __v : (Int × (Int × UInt64)), __out = .ret_parse_dec_float_digits __v ∧ __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits = .ok __v := by
  rw [parse_dec_float_digits_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_float_digits_request_eval {ε : Type} (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    KayoProg.eval (__kayo_req_parse_dec_float_digits (ε := ε) s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k) =
      match __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_float_digits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_float_digits_dispatch]
  cases __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits <;> rfl

theorem parse_dec_float_digits_request_run (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) :
    KayoProg.run (__kayo_req_parse_dec_float_digits (ε := Empty) s pos len in_frac mant frac_digits) (runFuel kayo_parse_dec_float_digits_step __k) = __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits := by
  unfold KayoProg.run
  rw [parse_dec_float_digits_request_eval]
  cases __kayo_fn_parse_dec_float_digits_fuel __k s pos len in_frac mant frac_digits <;> rfl


end KayoSpec

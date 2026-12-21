module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hex_integer_loop_zero (text : String) (pos : UInt64) (acc : Int) :
    __kayo_fn_hex_integer_loop_fuel 0 text pos acc = .timeout := rfl

theorem hex_integer_loop_raw_succ (__k : Nat) (text : String) (pos : UInt64) (acc : Int) :
    runFuel kayo_hex_integer_loop_step (__k + 1) (.call_hex_integer_loop text pos acc) =
      tagOutcome kayo_hex_integer_loopOut.ret_hex_integer_loop (KayoProg.run (__kayo_body_hex_integer_loop text pos acc) (runFuel kayo_hex_integer_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hex_integer_loop text pos acc) (runFuel kayo_hex_integer_loop_step __k) kayo_hex_integer_loopOut.ret_hex_integer_loop

theorem hex_integer_loop_succ (__k : Nat) (text : String) (pos : UInt64) (acc : Int) :
    __kayo_fn_hex_integer_loop_fuel (__k + 1) text pos acc = KayoProg.run (__kayo_body_hex_integer_loop text pos acc) (runFuel kayo_hex_integer_loop_step __k) := by
  unfold __kayo_fn_hex_integer_loop_fuel
  rw [hex_integer_loop_raw_succ]
  cases KayoProg.run (__kayo_body_hex_integer_loop text pos acc) (runFuel kayo_hex_integer_loop_step __k) <;> rfl

theorem hex_integer_loop_dispatch (__k : Nat) (text : String) (pos : UInt64) (acc : Int) :
    runFuel kayo_hex_integer_loop_step __k (.call_hex_integer_loop text pos acc) = tagOutcome kayo_hex_integer_loopOut.ret_hex_integer_loop (__kayo_fn_hex_integer_loop_fuel __k text pos acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hex_integer_loop_raw_succ, hex_integer_loop_succ]

theorem hex_integer_loop_return_tag (__k : Nat) (text : String) (pos : UInt64) (acc : Int) (__out : kayo_hex_integer_loopOut)
    (__h : runFuel kayo_hex_integer_loop_step __k (.call_hex_integer_loop text pos acc) = .ok __out) :
    ∃ __v : Int, __out = .ret_hex_integer_loop __v ∧ __kayo_fn_hex_integer_loop_fuel __k text pos acc = .ok __v := by
  rw [hex_integer_loop_dispatch] at __h
  cases __r : __kayo_fn_hex_integer_loop_fuel __k text pos acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hex_integer_loop_request_eval {ε : Type} (__k : Nat) (text : String) (pos : UInt64) (acc : Int) :
    KayoProg.eval (__kayo_req_hex_integer_loop (ε := ε) text pos acc) (runFuel kayo_hex_integer_loop_step __k) =
      match __kayo_fn_hex_integer_loop_fuel __k text pos acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hex_integer_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hex_integer_loop_dispatch]
  cases __kayo_fn_hex_integer_loop_fuel __k text pos acc <;> rfl

theorem hex_integer_loop_request_run (__k : Nat) (text : String) (pos : UInt64) (acc : Int) :
    KayoProg.run (__kayo_req_hex_integer_loop (ε := Empty) text pos acc) (runFuel kayo_hex_integer_loop_step __k) = __kayo_fn_hex_integer_loop_fuel __k text pos acc := by
  unfold KayoProg.run
  rw [hex_integer_loop_request_eval]
  cases __kayo_fn_hex_integer_loop_fuel __k text pos acc <;> rfl


theorem parse_dec_exp_digits_zero (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    __kayo_fn_parse_dec_exp_digits_fuel 0 s pos len acc = .timeout := rfl

theorem parse_dec_exp_digits_raw_succ (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    runFuel kayo_parse_dec_exp_digits_step (__k + 1) (.call_parse_dec_exp_digits s pos len acc) =
      tagOutcome kayo_parse_dec_exp_digitsOut.ret_parse_dec_exp_digits (KayoProg.run (__kayo_body_parse_dec_exp_digits s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_exp_digits s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k) kayo_parse_dec_exp_digitsOut.ret_parse_dec_exp_digits

theorem parse_dec_exp_digits_succ (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    __kayo_fn_parse_dec_exp_digits_fuel (__k + 1) s pos len acc = KayoProg.run (__kayo_body_parse_dec_exp_digits s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k) := by
  unfold __kayo_fn_parse_dec_exp_digits_fuel
  rw [parse_dec_exp_digits_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_exp_digits s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k) <;> rfl

theorem parse_dec_exp_digits_dispatch (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    runFuel kayo_parse_dec_exp_digits_step __k (.call_parse_dec_exp_digits s pos len acc) = tagOutcome kayo_parse_dec_exp_digitsOut.ret_parse_dec_exp_digits (__kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_exp_digits_raw_succ, parse_dec_exp_digits_succ]

theorem parse_dec_exp_digits_return_tag (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) (__out : kayo_parse_dec_exp_digitsOut)
    (__h : runFuel kayo_parse_dec_exp_digits_step __k (.call_parse_dec_exp_digits s pos len acc) = .ok __out) :
    ∃ __v : Int, __out = .ret_parse_dec_exp_digits __v ∧ __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc = .ok __v := by
  rw [parse_dec_exp_digits_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_exp_digits_request_eval {ε : Type} (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    KayoProg.eval (__kayo_req_parse_dec_exp_digits (ε := ε) s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k) =
      match __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_exp_digits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_exp_digits_dispatch]
  cases __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc <;> rfl

theorem parse_dec_exp_digits_request_run (__k : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) :
    KayoProg.run (__kayo_req_parse_dec_exp_digits (ε := Empty) s pos len acc) (runFuel kayo_parse_dec_exp_digits_step __k) = __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc := by
  unfold KayoProg.run
  rw [parse_dec_exp_digits_request_eval]
  cases __kayo_fn_parse_dec_exp_digits_fuel __k s pos len acc <;> rfl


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


theorem bit_len_pos_zero (n : Int) :
    __kayo_fn_bit_len_pos_fuel 0 n = .timeout := rfl

theorem bit_len_pos_raw_succ (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step (__k + 1) (.call_bit_len_pos n) =
      tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) kayo_bit_len_posOut.ret_bit_len_pos

theorem bit_len_pos_succ (__k : Nat) (n : Int) :
    __kayo_fn_bit_len_pos_fuel (__k + 1) n = KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) := by
  unfold __kayo_fn_bit_len_pos_fuel
  rw [bit_len_pos_raw_succ]
  cases KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) <;> rfl

theorem bit_len_pos_dispatch (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (__kayo_fn_bit_len_pos_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bit_len_pos_raw_succ, bit_len_pos_succ]

theorem bit_len_pos_return_tag (__k : Nat) (n : Int) (__out : kayo_bit_len_posOut)
    (__h : runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = .ok __out) :
    ∃ __v : Int, __out = .ret_bit_len_pos __v ∧ __kayo_fn_bit_len_pos_fuel __k n = .ok __v := by
  rw [bit_len_pos_dispatch] at __h
  cases __r : __kayo_fn_bit_len_pos_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bit_len_pos_request_eval {ε : Type} (__k : Nat) (n : Int) :
    KayoProg.eval (__kayo_req_bit_len_pos (ε := ε) n) (runFuel kayo_bit_len_pos_step __k) =
      match __kayo_fn_bit_len_pos_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bit_len_pos KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bit_len_pos_dispatch]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl

theorem bit_len_pos_request_run (__k : Nat) (n : Int) :
    KayoProg.run (__kayo_req_bit_len_pos (ε := Empty) n) (runFuel kayo_bit_len_pos_step __k) = __kayo_fn_bit_len_pos_fuel __k n := by
  unfold KayoProg.run
  rw [bit_len_pos_request_eval]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl


theorem round_pos_ratio_to_ieee_bits_zero (num : Int) (den : Int) (prec : Int) (emax : Int) :
    __kayo_fn_round_pos_ratio_to_ieee_bits_fuel 0 num den prec emax = .timeout := rfl

theorem round_pos_ratio_to_ieee_bits_raw_succ (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) :
    runFuel kayo_round_pos_ratio_to_ieee_bits_step (__k + 1) (.call_round_pos_ratio_to_ieee_bits num den prec emax) =
      tagOutcome kayo_round_pos_ratio_to_ieee_bitsOut.ret_round_pos_ratio_to_ieee_bits (KayoProg.run (__kayo_body_round_pos_ratio_to_ieee_bits num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_round_pos_ratio_to_ieee_bits num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k) kayo_round_pos_ratio_to_ieee_bitsOut.ret_round_pos_ratio_to_ieee_bits

theorem round_pos_ratio_to_ieee_bits_succ (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) :
    __kayo_fn_round_pos_ratio_to_ieee_bits_fuel (__k + 1) num den prec emax = KayoProg.run (__kayo_body_round_pos_ratio_to_ieee_bits num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k) := by
  unfold __kayo_fn_round_pos_ratio_to_ieee_bits_fuel
  rw [round_pos_ratio_to_ieee_bits_raw_succ]
  cases KayoProg.run (__kayo_body_round_pos_ratio_to_ieee_bits num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k) <;> rfl

theorem round_pos_ratio_to_ieee_bits_dispatch (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) :
    runFuel kayo_round_pos_ratio_to_ieee_bits_step __k (.call_round_pos_ratio_to_ieee_bits num den prec emax) = tagOutcome kayo_round_pos_ratio_to_ieee_bitsOut.ret_round_pos_ratio_to_ieee_bits (__kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax) := by
  cases __k with
  | zero => rfl
  | succ k => rw [round_pos_ratio_to_ieee_bits_raw_succ, round_pos_ratio_to_ieee_bits_succ]

theorem round_pos_ratio_to_ieee_bits_return_tag (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) (__out : kayo_round_pos_ratio_to_ieee_bitsOut)
    (__h : runFuel kayo_round_pos_ratio_to_ieee_bits_step __k (.call_round_pos_ratio_to_ieee_bits num den prec emax) = .ok __out) :
    ∃ __v : Int, __out = .ret_round_pos_ratio_to_ieee_bits __v ∧ __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax = .ok __v := by
  rw [round_pos_ratio_to_ieee_bits_dispatch] at __h
  cases __r : __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem round_pos_ratio_to_ieee_bits_request_eval {ε : Type} (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) :
    KayoProg.eval (__kayo_req_round_pos_ratio_to_ieee_bits (ε := ε) num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k) =
      match __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_round_pos_ratio_to_ieee_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, round_pos_ratio_to_ieee_bits_dispatch]
  cases __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax <;> rfl

theorem round_pos_ratio_to_ieee_bits_request_run (__k : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) :
    KayoProg.run (__kayo_req_round_pos_ratio_to_ieee_bits (ε := Empty) num den prec emax) (runFuel kayo_round_pos_ratio_to_ieee_bits_step __k) = __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax := by
  unfold KayoProg.run
  rw [round_pos_ratio_to_ieee_bits_request_eval]
  cases __kayo_fn_round_pos_ratio_to_ieee_bits_fuel __k num den prec emax <;> rfl


theorem parse_float_lit_bits_zero (text : String) (is_f32 : Bool) :
    __kayo_fn_parse_float_lit_bits_fuel 0 text is_f32 = .timeout := rfl

theorem parse_float_lit_bits_raw_succ (__k : Nat) (text : String) (is_f32 : Bool) :
    runFuel kayo_parse_float_lit_bits_step (__k + 1) (.call_parse_float_lit_bits text is_f32) =
      tagOutcome kayo_parse_float_lit_bitsOut.ret_parse_float_lit_bits (KayoProg.run (__kayo_body_parse_float_lit_bits text is_f32) (runFuel kayo_parse_float_lit_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_float_lit_bits text is_f32) (runFuel kayo_parse_float_lit_bits_step __k) kayo_parse_float_lit_bitsOut.ret_parse_float_lit_bits

theorem parse_float_lit_bits_succ (__k : Nat) (text : String) (is_f32 : Bool) :
    __kayo_fn_parse_float_lit_bits_fuel (__k + 1) text is_f32 = KayoProg.run (__kayo_body_parse_float_lit_bits text is_f32) (runFuel kayo_parse_float_lit_bits_step __k) := by
  unfold __kayo_fn_parse_float_lit_bits_fuel
  rw [parse_float_lit_bits_raw_succ]
  cases KayoProg.run (__kayo_body_parse_float_lit_bits text is_f32) (runFuel kayo_parse_float_lit_bits_step __k) <;> rfl

theorem parse_float_lit_bits_dispatch (__k : Nat) (text : String) (is_f32 : Bool) :
    runFuel kayo_parse_float_lit_bits_step __k (.call_parse_float_lit_bits text is_f32) = tagOutcome kayo_parse_float_lit_bitsOut.ret_parse_float_lit_bits (__kayo_fn_parse_float_lit_bits_fuel __k text is_f32) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_float_lit_bits_raw_succ, parse_float_lit_bits_succ]

theorem parse_float_lit_bits_return_tag (__k : Nat) (text : String) (is_f32 : Bool) (__out : kayo_parse_float_lit_bitsOut)
    (__h : runFuel kayo_parse_float_lit_bits_step __k (.call_parse_float_lit_bits text is_f32) = .ok __out) :
    ∃ __v : Int, __out = .ret_parse_float_lit_bits __v ∧ __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 = .ok __v := by
  rw [parse_float_lit_bits_dispatch] at __h
  cases __r : __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_float_lit_bits_request_eval {ε : Type} (__k : Nat) (text : String) (is_f32 : Bool) :
    KayoProg.eval (__kayo_req_parse_float_lit_bits (ε := ε) text is_f32) (runFuel kayo_parse_float_lit_bits_step __k) =
      match __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_float_lit_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_float_lit_bits_dispatch]
  cases __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 <;> rfl

theorem parse_float_lit_bits_request_run (__k : Nat) (text : String) (is_f32 : Bool) :
    KayoProg.run (__kayo_req_parse_float_lit_bits (ε := Empty) text is_f32) (runFuel kayo_parse_float_lit_bits_step __k) = __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 := by
  unfold KayoProg.run
  rw [parse_float_lit_bits_request_eval]
  cases __kayo_fn_parse_float_lit_bits_fuel __k text is_f32 <;> rfl


theorem escape_canon_str_loop_zero (s : String) (start : UInt64) (idx : UInt64) :
    __kayo_fn_escape_canon_str_loop_fuel 0 s start idx = .timeout := rfl

theorem escape_canon_str_loop_raw_succ (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) :
    runFuel kayo_escape_canon_str_loop_step (__k + 1) (.call_escape_canon_str_loop s start idx) =
      tagOutcome kayo_escape_canon_str_loopOut.ret_escape_canon_str_loop (KayoProg.run (__kayo_body_escape_canon_str_loop s start idx) (runFuel kayo_escape_canon_str_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_escape_canon_str_loop s start idx) (runFuel kayo_escape_canon_str_loop_step __k) kayo_escape_canon_str_loopOut.ret_escape_canon_str_loop

theorem escape_canon_str_loop_succ (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) :
    __kayo_fn_escape_canon_str_loop_fuel (__k + 1) s start idx = KayoProg.run (__kayo_body_escape_canon_str_loop s start idx) (runFuel kayo_escape_canon_str_loop_step __k) := by
  unfold __kayo_fn_escape_canon_str_loop_fuel
  rw [escape_canon_str_loop_raw_succ]
  cases KayoProg.run (__kayo_body_escape_canon_str_loop s start idx) (runFuel kayo_escape_canon_str_loop_step __k) <;> rfl

theorem escape_canon_str_loop_dispatch (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) :
    runFuel kayo_escape_canon_str_loop_step __k (.call_escape_canon_str_loop s start idx) = tagOutcome kayo_escape_canon_str_loopOut.ret_escape_canon_str_loop (__kayo_fn_escape_canon_str_loop_fuel __k s start idx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [escape_canon_str_loop_raw_succ, escape_canon_str_loop_succ]

theorem escape_canon_str_loop_return_tag (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) (__out : kayo_escape_canon_str_loopOut)
    (__h : runFuel kayo_escape_canon_str_loop_step __k (.call_escape_canon_str_loop s start idx) = .ok __out) :
    ∃ __v : String, __out = .ret_escape_canon_str_loop __v ∧ __kayo_fn_escape_canon_str_loop_fuel __k s start idx = .ok __v := by
  rw [escape_canon_str_loop_dispatch] at __h
  cases __r : __kayo_fn_escape_canon_str_loop_fuel __k s start idx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem escape_canon_str_loop_request_eval {ε : Type} (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) :
    KayoProg.eval (__kayo_req_escape_canon_str_loop (ε := ε) s start idx) (runFuel kayo_escape_canon_str_loop_step __k) =
      match __kayo_fn_escape_canon_str_loop_fuel __k s start idx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_escape_canon_str_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, escape_canon_str_loop_dispatch]
  cases __kayo_fn_escape_canon_str_loop_fuel __k s start idx <;> rfl

theorem escape_canon_str_loop_request_run (__k : Nat) (s : String) (start : UInt64) (idx : UInt64) :
    KayoProg.run (__kayo_req_escape_canon_str_loop (ε := Empty) s start idx) (runFuel kayo_escape_canon_str_loop_step __k) = __kayo_fn_escape_canon_str_loop_fuel __k s start idx := by
  unfold KayoProg.run
  rw [escape_canon_str_loop_request_eval]
  cases __kayo_fn_escape_canon_str_loop_fuel __k s start idx <;> rfl


theorem format_bytes_dec_zero (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    __kayo_fn_format_bytes_dec_fuel 0 bs idx len acc = .timeout := rfl

theorem format_bytes_dec_raw_succ (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    runFuel kayo_format_bytes_dec_step (__k + 1) (.call_format_bytes_dec bs idx len acc) =
      tagOutcome kayo_format_bytes_decOut.ret_format_bytes_dec (KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) kayo_format_bytes_decOut.ret_format_bytes_dec

theorem format_bytes_dec_succ (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    __kayo_fn_format_bytes_dec_fuel (__k + 1) bs idx len acc = KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) := by
  unfold __kayo_fn_format_bytes_dec_fuel
  rw [format_bytes_dec_raw_succ]
  cases KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) <;> rfl

theorem format_bytes_dec_dispatch (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    runFuel kayo_format_bytes_dec_step __k (.call_format_bytes_dec bs idx len acc) = tagOutcome kayo_format_bytes_decOut.ret_format_bytes_dec (__kayo_fn_format_bytes_dec_fuel __k bs idx len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_bytes_dec_raw_succ, format_bytes_dec_succ]

theorem format_bytes_dec_return_tag (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) (__out : kayo_format_bytes_decOut)
    (__h : runFuel kayo_format_bytes_dec_step __k (.call_format_bytes_dec bs idx len acc) = .ok __out) :
    ∃ __v : String, __out = .ret_format_bytes_dec __v ∧ __kayo_fn_format_bytes_dec_fuel __k bs idx len acc = .ok __v := by
  rw [format_bytes_dec_dispatch] at __h
  cases __r : __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_bytes_dec_request_eval {ε : Type} (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    KayoProg.eval (__kayo_req_format_bytes_dec (ε := ε) bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) =
      match __kayo_fn_format_bytes_dec_fuel __k bs idx len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_bytes_dec KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_bytes_dec_dispatch]
  cases __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rfl

theorem format_bytes_dec_request_run (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    KayoProg.run (__kayo_req_format_bytes_dec (ε := Empty) bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) = __kayo_fn_format_bytes_dec_fuel __k bs idx len acc := by
  unfold KayoProg.run
  rw [format_bytes_dec_request_eval]
  cases __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rfl


theorem hex_fixed_lower_zero (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_lower_fuel 0 n digits = .timeout := rfl

theorem hex_fixed_lower_raw_succ (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_lower_step (__k + 1) (.call_hex_fixed_lower n digits) =
      tagOutcome kayo_hex_fixed_lowerOut.ret_hex_fixed_lower (KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) kayo_hex_fixed_lowerOut.ret_hex_fixed_lower

theorem hex_fixed_lower_succ (__k : Nat) (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_lower_fuel (__k + 1) n digits = KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) := by
  unfold __kayo_fn_hex_fixed_lower_fuel
  rw [hex_fixed_lower_raw_succ]
  cases KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) <;> rfl

theorem hex_fixed_lower_dispatch (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_lower_step __k (.call_hex_fixed_lower n digits) = tagOutcome kayo_hex_fixed_lowerOut.ret_hex_fixed_lower (__kayo_fn_hex_fixed_lower_fuel __k n digits) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hex_fixed_lower_raw_succ, hex_fixed_lower_succ]

theorem hex_fixed_lower_return_tag (__k : Nat) (n : Int) (digits : Int) (__out : kayo_hex_fixed_lowerOut)
    (__h : runFuel kayo_hex_fixed_lower_step __k (.call_hex_fixed_lower n digits) = .ok __out) :
    ∃ __v : String, __out = .ret_hex_fixed_lower __v ∧ __kayo_fn_hex_fixed_lower_fuel __k n digits = .ok __v := by
  rw [hex_fixed_lower_dispatch] at __h
  cases __r : __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hex_fixed_lower_request_eval {ε : Type} (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.eval (__kayo_req_hex_fixed_lower (ε := ε) n digits) (runFuel kayo_hex_fixed_lower_step __k) =
      match __kayo_fn_hex_fixed_lower_fuel __k n digits with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hex_fixed_lower KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hex_fixed_lower_dispatch]
  cases __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rfl

theorem hex_fixed_lower_request_run (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.run (__kayo_req_hex_fixed_lower (ε := Empty) n digits) (runFuel kayo_hex_fixed_lower_step __k) = __kayo_fn_hex_fixed_lower_fuel __k n digits := by
  unfold KayoProg.run
  rw [hex_fixed_lower_request_eval]
  cases __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rfl


theorem byte_key_before_zero (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_byte_key_before_fuel 0 a b i = .timeout := rfl

theorem byte_key_before_raw_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_byte_key_before_step (__k + 1) (.call_byte_key_before a b i) =
      tagOutcome kayo_byte_key_beforeOut.ret_byte_key_before (KayoProg.run (__kayo_body_byte_key_before a b i) (runFuel kayo_byte_key_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_byte_key_before a b i) (runFuel kayo_byte_key_before_step __k) kayo_byte_key_beforeOut.ret_byte_key_before

theorem byte_key_before_succ (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    __kayo_fn_byte_key_before_fuel (__k + 1) a b i = KayoProg.run (__kayo_body_byte_key_before a b i) (runFuel kayo_byte_key_before_step __k) := by
  unfold __kayo_fn_byte_key_before_fuel
  rw [byte_key_before_raw_succ]
  cases KayoProg.run (__kayo_body_byte_key_before a b i) (runFuel kayo_byte_key_before_step __k) <;> rfl

theorem byte_key_before_dispatch (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    runFuel kayo_byte_key_before_step __k (.call_byte_key_before a b i) = tagOutcome kayo_byte_key_beforeOut.ret_byte_key_before (__kayo_fn_byte_key_before_fuel __k a b i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [byte_key_before_raw_succ, byte_key_before_succ]

theorem byte_key_before_return_tag (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) (__out : kayo_byte_key_beforeOut)
    (__h : runFuel kayo_byte_key_before_step __k (.call_byte_key_before a b i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_byte_key_before __v ∧ __kayo_fn_byte_key_before_fuel __k a b i = .ok __v := by
  rw [byte_key_before_dispatch] at __h
  cases __r : __kayo_fn_byte_key_before_fuel __k a b i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem byte_key_before_request_eval {ε : Type} (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_byte_key_before (ε := ε) a b i) (runFuel kayo_byte_key_before_step __k) =
      match __kayo_fn_byte_key_before_fuel __k a b i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_byte_key_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, byte_key_before_dispatch]
  cases __kayo_fn_byte_key_before_fuel __k a b i <;> rfl

theorem byte_key_before_request_run (__k : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_byte_key_before (ε := Empty) a b i) (runFuel kayo_byte_key_before_step __k) = __kayo_fn_byte_key_before_fuel __k a b i := by
  unfold KayoProg.run
  rw [byte_key_before_request_eval]
  cases __kayo_fn_byte_key_before_fuel __k a b i <;> rfl


theorem keys_before_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel 0 xs ys = .timeout := rfl

theorem keys_before_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_keys_before_step (__k + 1) (.call_keys_before xs ys) =
      tagOutcome kayo_keys_beforeOut.ret_keys_before (KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) kayo_keys_beforeOut.ret_keys_before

theorem keys_before_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) := by
  unfold __kayo_fn_keys_before_fuel
  rw [keys_before_raw_succ]
  cases KayoProg.run (__kayo_body_keys_before xs ys) (runFuel kayo_keys_before_step __k) <;> rfl

theorem keys_before_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_keys_before_step __k (.call_keys_before xs ys) = tagOutcome kayo_keys_beforeOut.ret_keys_before (__kayo_fn_keys_before_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [keys_before_raw_succ, keys_before_succ]

theorem keys_before_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_keys_beforeOut)
    (__h : runFuel kayo_keys_before_step __k (.call_keys_before xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_keys_before __v ∧ __kayo_fn_keys_before_fuel __k xs ys = .ok __v := by
  rw [keys_before_dispatch] at __h
  cases __r : __kayo_fn_keys_before_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem keys_before_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_keys_before (ε := ε) xs ys) (runFuel kayo_keys_before_step __k) =
      match __kayo_fn_keys_before_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_keys_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, keys_before_dispatch]
  cases __kayo_fn_keys_before_fuel __k xs ys <;> rfl

theorem keys_before_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_keys_before (ε := Empty) xs ys) (runFuel kayo_keys_before_step __k) = __kayo_fn_keys_before_fuel __k xs ys := by
  unfold KayoProg.run
  rw [keys_before_request_eval]
  cases __kayo_fn_keys_before_fuel __k xs ys <;> rfl


theorem key_before_zero (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel 0 a b = .timeout := rfl

theorem key_before_raw_succ (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_keys_before_step (__k + 1) (.call_key_before a b) =
      tagOutcome kayo_keys_beforeOut.ret_key_before (KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) kayo_keys_beforeOut.ret_key_before

theorem key_before_succ (__k : Nat) (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel (__k + 1) a b = KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) := by
  unfold __kayo_fn_key_before_fuel
  rw [key_before_raw_succ]
  cases KayoProg.run (__kayo_body_key_before a b) (runFuel kayo_keys_before_step __k) <;> rfl

theorem key_before_dispatch (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_keys_before_step __k (.call_key_before a b) = tagOutcome kayo_keys_beforeOut.ret_key_before (__kayo_fn_key_before_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_before_raw_succ, key_before_succ]

theorem key_before_return_tag (__k : Nat) (a : KVal) (b : KVal) (__out : kayo_keys_beforeOut)
    (__h : runFuel kayo_keys_before_step __k (.call_key_before a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_key_before __v ∧ __kayo_fn_key_before_fuel __k a b = .ok __v := by
  rw [key_before_dispatch] at __h
  cases __r : __kayo_fn_key_before_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_before_request_eval {ε : Type} (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_key_before (ε := ε) a b) (runFuel kayo_keys_before_step __k) =
      match __kayo_fn_key_before_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_before_dispatch]
  cases __kayo_fn_key_before_fuel __k a b <;> rfl

theorem key_before_request_run (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_key_before (ε := Empty) a b) (runFuel kayo_keys_before_step __k) = __kayo_fn_key_before_fuel __k a b := by
  unfold KayoProg.run
  rw [key_before_request_eval]
  cases __kayo_fn_key_before_fuel __k a b <;> rfl


theorem format_val_list_zero (xs : (List KVal)) :
    __kayo_fn_format_val_list_fuel 0 xs = .timeout := rfl

theorem format_val_list_raw_succ (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_val_list xs) =
      tagOutcome kayo_format_val_listOut.ret_format_val_list (KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_val_list

theorem format_val_list_succ (__k : Nat) (xs : (List KVal)) :
    __kayo_fn_format_val_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_val_list_fuel
  rw [format_val_list_raw_succ]
  cases KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_val_list_dispatch (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step __k (.call_format_val_list xs) = tagOutcome kayo_format_val_listOut.ret_format_val_list (__kayo_fn_format_val_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_val_list_raw_succ, format_val_list_succ]

theorem format_val_list_return_tag (__k : Nat) (xs : (List KVal)) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_val_list xs) = .ok __out) :
    ∃ __v : String, __out = .ret_format_val_list __v ∧ __kayo_fn_format_val_list_fuel __k xs = .ok __v := by
  rw [format_val_list_dispatch] at __h
  cases __r : __kayo_fn_format_val_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_val_list_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) :
    KayoProg.eval (__kayo_req_format_val_list (ε := ε) xs) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_val_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_val_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_val_list_dispatch]
  cases __kayo_fn_format_val_list_fuel __k xs <;> rfl

theorem format_val_list_request_run (__k : Nat) (xs : (List KVal)) :
    KayoProg.run (__kayo_req_format_val_list (ε := Empty) xs) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_val_list_fuel __k xs := by
  unfold KayoProg.run
  rw [format_val_list_request_eval]
  cases __kayo_fn_format_val_list_fuel __k xs <;> rfl


theorem format_set_entries_zero (entries : (List (KVal × Bool))) :
    __kayo_fn_format_set_entries_fuel 0 entries = .timeout := rfl

theorem format_set_entries_raw_succ (__k : Nat) (entries : (List (KVal × Bool))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_set_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_set_entries (KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_set_entries

theorem format_set_entries_succ (__k : Nat) (entries : (List (KVal × Bool))) :
    __kayo_fn_format_set_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_set_entries_fuel
  rw [format_set_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_set_entries_dispatch (__k : Nat) (entries : (List (KVal × Bool))) :
    runFuel kayo_format_val_list_step __k (.call_format_set_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_set_entries (__kayo_fn_format_set_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_set_entries_raw_succ, format_set_entries_succ]

theorem format_set_entries_return_tag (__k : Nat) (entries : (List (KVal × Bool))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_set_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_set_entries __v ∧ __kayo_fn_format_set_entries_fuel __k entries = .ok __v := by
  rw [format_set_entries_dispatch] at __h
  cases __r : __kayo_fn_format_set_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_set_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (KVal × Bool))) :
    KayoProg.eval (__kayo_req_format_set_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_set_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_set_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_set_entries_dispatch]
  cases __kayo_fn_format_set_entries_fuel __k entries <;> rfl

theorem format_set_entries_request_run (__k : Nat) (entries : (List (KVal × Bool))) :
    KayoProg.run (__kayo_req_format_set_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_set_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_set_entries_request_eval]
  cases __kayo_fn_format_set_entries_fuel __k entries <;> rfl


theorem format_struct_fields_zero (entries : (List (String × KVal))) :
    __kayo_fn_format_struct_fields_fuel 0 entries = .timeout := rfl

theorem format_struct_fields_raw_succ (__k : Nat) (entries : (List (String × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_struct_fields entries) =
      tagOutcome kayo_format_val_listOut.ret_format_struct_fields (KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_struct_fields

theorem format_struct_fields_succ (__k : Nat) (entries : (List (String × KVal))) :
    __kayo_fn_format_struct_fields_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_struct_fields_fuel
  rw [format_struct_fields_raw_succ]
  cases KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_struct_fields_dispatch (__k : Nat) (entries : (List (String × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_struct_fields entries) = tagOutcome kayo_format_val_listOut.ret_format_struct_fields (__kayo_fn_format_struct_fields_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_struct_fields_raw_succ, format_struct_fields_succ]

theorem format_struct_fields_return_tag (__k : Nat) (entries : (List (String × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_struct_fields entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_struct_fields __v ∧ __kayo_fn_format_struct_fields_fuel __k entries = .ok __v := by
  rw [format_struct_fields_dispatch] at __h
  cases __r : __kayo_fn_format_struct_fields_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_struct_fields_request_eval {ε : Type} (__k : Nat) (entries : (List (String × KVal))) :
    KayoProg.eval (__kayo_req_format_struct_fields (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_struct_fields_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_struct_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_struct_fields_dispatch]
  cases __kayo_fn_format_struct_fields_fuel __k entries <;> rfl

theorem format_struct_fields_request_run (__k : Nat) (entries : (List (String × KVal))) :
    KayoProg.run (__kayo_req_format_struct_fields (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_struct_fields_fuel __k entries := by
  unfold KayoProg.run
  rw [format_struct_fields_request_eval]
  cases __kayo_fn_format_struct_fields_fuel __k entries <;> rfl


theorem format_pool_item_zero (v : KVal) :
    __kayo_fn_format_pool_item_fuel 0 v = .timeout := rfl

theorem format_pool_item_raw_succ (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_pool_item v) =
      tagOutcome kayo_format_val_listOut.ret_format_pool_item (KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_pool_item

theorem format_pool_item_succ (__k : Nat) (v : KVal) :
    __kayo_fn_format_pool_item_fuel (__k + 1) v = KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_pool_item_fuel
  rw [format_pool_item_raw_succ]
  cases KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_pool_item_dispatch (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step __k (.call_format_pool_item v) = tagOutcome kayo_format_val_listOut.ret_format_pool_item (__kayo_fn_format_pool_item_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_pool_item_raw_succ, format_pool_item_succ]

theorem format_pool_item_return_tag (__k : Nat) (v : KVal) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_pool_item v) = .ok __out) :
    ∃ __v : String, __out = .ret_format_pool_item __v ∧ __kayo_fn_format_pool_item_fuel __k v = .ok __v := by
  rw [format_pool_item_dispatch] at __h
  cases __r : __kayo_fn_format_pool_item_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_pool_item_request_eval {ε : Type} (__k : Nat) (v : KVal) :
    KayoProg.eval (__kayo_req_format_pool_item (ε := ε) v) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_pool_item_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_pool_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_pool_item_dispatch]
  cases __kayo_fn_format_pool_item_fuel __k v <;> rfl

theorem format_pool_item_request_run (__k : Nat) (v : KVal) :
    KayoProg.run (__kayo_req_format_pool_item (ε := Empty) v) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_pool_item_fuel __k v := by
  unfold KayoProg.run
  rw [format_pool_item_request_eval]
  cases __kayo_fn_format_pool_item_fuel __k v <;> rfl


theorem format_pool_entries_zero (entries : (List (Int × KVal))) :
    __kayo_fn_format_pool_entries_fuel 0 entries = .timeout := rfl

theorem format_pool_entries_raw_succ (__k : Nat) (entries : (List (Int × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_pool_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_pool_entries (KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_pool_entries

theorem format_pool_entries_succ (__k : Nat) (entries : (List (Int × KVal))) :
    __kayo_fn_format_pool_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_pool_entries_fuel
  rw [format_pool_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_pool_entries_dispatch (__k : Nat) (entries : (List (Int × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_pool_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_pool_entries (__kayo_fn_format_pool_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_pool_entries_raw_succ, format_pool_entries_succ]

theorem format_pool_entries_return_tag (__k : Nat) (entries : (List (Int × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_pool_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_pool_entries __v ∧ __kayo_fn_format_pool_entries_fuel __k entries = .ok __v := by
  rw [format_pool_entries_dispatch] at __h
  cases __r : __kayo_fn_format_pool_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_pool_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (Int × KVal))) :
    KayoProg.eval (__kayo_req_format_pool_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_pool_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_pool_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_pool_entries_dispatch]
  cases __kayo_fn_format_pool_entries_fuel __k entries <;> rfl

theorem format_pool_entries_request_run (__k : Nat) (entries : (List (Int × KVal))) :
    KayoProg.run (__kayo_req_format_pool_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_pool_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_pool_entries_request_eval]
  cases __kayo_fn_format_pool_entries_fuel __k entries <;> rfl


theorem format_ntuple_zero (xs : (List KVal)) :
    __kayo_fn_format_ntuple_fuel 0 xs = .timeout := rfl

theorem format_ntuple_raw_succ (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_ntuple xs) =
      tagOutcome kayo_format_val_listOut.ret_format_ntuple (KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_ntuple

theorem format_ntuple_succ (__k : Nat) (xs : (List KVal)) :
    __kayo_fn_format_ntuple_fuel (__k + 1) xs = KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_ntuple_fuel
  rw [format_ntuple_raw_succ]
  cases KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_ntuple_dispatch (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step __k (.call_format_ntuple xs) = tagOutcome kayo_format_val_listOut.ret_format_ntuple (__kayo_fn_format_ntuple_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_ntuple_raw_succ, format_ntuple_succ]

theorem format_ntuple_return_tag (__k : Nat) (xs : (List KVal)) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_ntuple xs) = .ok __out) :
    ∃ __v : String, __out = .ret_format_ntuple __v ∧ __kayo_fn_format_ntuple_fuel __k xs = .ok __v := by
  rw [format_ntuple_dispatch] at __h
  cases __r : __kayo_fn_format_ntuple_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_ntuple_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) :
    KayoProg.eval (__kayo_req_format_ntuple (ε := ε) xs) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_ntuple_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_ntuple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_ntuple_dispatch]
  cases __kayo_fn_format_ntuple_fuel __k xs <;> rfl

theorem format_ntuple_request_run (__k : Nat) (xs : (List KVal)) :
    KayoProg.run (__kayo_req_format_ntuple (ε := Empty) xs) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_ntuple_fuel __k xs := by
  unfold KayoProg.run
  rw [format_ntuple_request_eval]
  cases __kayo_fn_format_ntuple_fuel __k xs <;> rfl


theorem format_map_entries_zero (entries : (List (KVal × KVal))) :
    __kayo_fn_format_map_entries_fuel 0 entries = .timeout := rfl

theorem format_map_entries_raw_succ (__k : Nat) (entries : (List (KVal × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_map_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_map_entries (KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_map_entries

theorem format_map_entries_succ (__k : Nat) (entries : (List (KVal × KVal))) :
    __kayo_fn_format_map_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_map_entries_fuel
  rw [format_map_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_map_entries_dispatch (__k : Nat) (entries : (List (KVal × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_map_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_map_entries (__kayo_fn_format_map_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_map_entries_raw_succ, format_map_entries_succ]

theorem format_map_entries_return_tag (__k : Nat) (entries : (List (KVal × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_map_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_map_entries __v ∧ __kayo_fn_format_map_entries_fuel __k entries = .ok __v := by
  rw [format_map_entries_dispatch] at __h
  cases __r : __kayo_fn_format_map_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_map_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (KVal × KVal))) :
    KayoProg.eval (__kayo_req_format_map_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_map_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_map_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_map_entries_dispatch]
  cases __kayo_fn_format_map_entries_fuel __k entries <;> rfl

theorem format_map_entries_request_run (__k : Nat) (entries : (List (KVal × KVal))) :
    KayoProg.run (__kayo_req_format_map_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_map_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_map_entries_request_eval]
  cases __kayo_fn_format_map_entries_fuel __k entries <;> rfl


theorem format_val_zero (v : KVal) :
    __kayo_fn_format_val_fuel 0 v = .timeout := rfl

theorem format_val_raw_succ (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_val v) =
      tagOutcome kayo_format_val_listOut.ret_format_val (KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_val

theorem format_val_succ (__k : Nat) (v : KVal) :
    __kayo_fn_format_val_fuel (__k + 1) v = KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_val_fuel
  rw [format_val_raw_succ]
  cases KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_val_dispatch (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step __k (.call_format_val v) = tagOutcome kayo_format_val_listOut.ret_format_val (__kayo_fn_format_val_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_val_raw_succ, format_val_succ]

theorem format_val_return_tag (__k : Nat) (v : KVal) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_val v) = .ok __out) :
    ∃ __v : String, __out = .ret_format_val __v ∧ __kayo_fn_format_val_fuel __k v = .ok __v := by
  rw [format_val_dispatch] at __h
  cases __r : __kayo_fn_format_val_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_val_request_eval {ε : Type} (__k : Nat) (v : KVal) :
    KayoProg.eval (__kayo_req_format_val (ε := ε) v) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_val_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_val KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_val_dispatch]
  cases __kayo_fn_format_val_fuel __k v <;> rfl

theorem format_val_request_run (__k : Nat) (v : KVal) :
    KayoProg.run (__kayo_req_format_val (ε := Empty) v) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_val_fuel __k v := by
  unfold KayoProg.run
  rw [format_val_request_eval]
  cases __kayo_fn_format_val_fuel __k v <;> rfl


theorem resolve_return_zero (b : KBlock) (ty : KType) :
    __kayo_fn_resolve_return_fuel 0 b ty = .timeout := rfl

theorem resolve_return_raw_succ (__k : Nat) (b : KBlock) (ty : KType) :
    runFuel kayo_resolve_return_step (__k + 1) (.call_resolve_return b ty) =
      tagOutcome kayo_resolve_returnOut.ret_resolve_return (KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_resolve_return_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_return b ty) (runFuel kayo_resolve_return_step __k) kayo_resolve_returnOut.ret_resolve_return

theorem resolve_return_succ (__k : Nat) (b : KBlock) (ty : KType) :
    __kayo_fn_resolve_return_fuel (__k + 1) b ty = KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_resolve_return_step __k) := by
  unfold __kayo_fn_resolve_return_fuel
  rw [resolve_return_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_return b ty) (runFuel kayo_resolve_return_step __k) <;> rfl

theorem resolve_return_dispatch (__k : Nat) (b : KBlock) (ty : KType) :
    runFuel kayo_resolve_return_step __k (.call_resolve_return b ty) = tagOutcome kayo_resolve_returnOut.ret_resolve_return (__kayo_fn_resolve_return_fuel __k b ty) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_return_raw_succ, resolve_return_succ]

theorem resolve_return_return_tag (__k : Nat) (b : KBlock) (ty : KType) (__out : kayo_resolve_returnOut)
    (__h : runFuel kayo_resolve_return_step __k (.call_resolve_return b ty) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_resolve_return __v ∧ __kayo_fn_resolve_return_fuel __k b ty = .ok __v := by
  rw [resolve_return_dispatch] at __h
  cases __r : __kayo_fn_resolve_return_fuel __k b ty <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_return_request_eval {ε : Type} (__k : Nat) (b : KBlock) (ty : KType) :
    KayoProg.eval (__kayo_req_resolve_return (ε := ε) b ty) (runFuel kayo_resolve_return_step __k) =
      match __kayo_fn_resolve_return_fuel __k b ty with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_return KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_return_dispatch]
  cases __kayo_fn_resolve_return_fuel __k b ty <;> rfl

theorem resolve_return_request_run (__k : Nat) (b : KBlock) (ty : KType) :
    KayoProg.run (__kayo_req_resolve_return (ε := Empty) b ty) (runFuel kayo_resolve_return_step __k) = __kayo_fn_resolve_return_fuel __k b ty := by
  unfold KayoProg.run
  rw [resolve_return_request_eval]
  cases __kayo_fn_resolve_return_fuel __k b ty <;> rfl


theorem resolve_list_literals_zero (xs : (List KListElem)) (t : KType) :
    __kayo_fn_resolve_list_literals_fuel 0 xs t = .timeout := rfl

theorem resolve_list_literals_raw_succ (__k : Nat) (xs : (List KListElem)) (t : KType) :
    runFuel kayo_resolve_return_step (__k + 1) (.call_resolve_list_literals xs t) =
      tagOutcome kayo_resolve_returnOut.ret_resolve_list_literals (KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_resolve_return_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_list_literals xs t) (runFuel kayo_resolve_return_step __k) kayo_resolve_returnOut.ret_resolve_list_literals

theorem resolve_list_literals_succ (__k : Nat) (xs : (List KListElem)) (t : KType) :
    __kayo_fn_resolve_list_literals_fuel (__k + 1) xs t = KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_resolve_return_step __k) := by
  unfold __kayo_fn_resolve_list_literals_fuel
  rw [resolve_list_literals_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_list_literals xs t) (runFuel kayo_resolve_return_step __k) <;> rfl

theorem resolve_list_literals_dispatch (__k : Nat) (xs : (List KListElem)) (t : KType) :
    runFuel kayo_resolve_return_step __k (.call_resolve_list_literals xs t) = tagOutcome kayo_resolve_returnOut.ret_resolve_list_literals (__kayo_fn_resolve_list_literals_fuel __k xs t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_list_literals_raw_succ, resolve_list_literals_succ]

theorem resolve_list_literals_return_tag (__k : Nat) (xs : (List KListElem)) (t : KType) (__out : kayo_resolve_returnOut)
    (__h : runFuel kayo_resolve_return_step __k (.call_resolve_list_literals xs t) = .ok __out) :
    ∃ __v : (List KListElem), __out = .ret_resolve_list_literals __v ∧ __kayo_fn_resolve_list_literals_fuel __k xs t = .ok __v := by
  rw [resolve_list_literals_dispatch] at __h
  cases __r : __kayo_fn_resolve_list_literals_fuel __k xs t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_list_literals_request_eval {ε : Type} (__k : Nat) (xs : (List KListElem)) (t : KType) :
    KayoProg.eval (__kayo_req_resolve_list_literals (ε := ε) xs t) (runFuel kayo_resolve_return_step __k) =
      match __kayo_fn_resolve_list_literals_fuel __k xs t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_list_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_list_literals_dispatch]
  cases __kayo_fn_resolve_list_literals_fuel __k xs t <;> rfl

theorem resolve_list_literals_request_run (__k : Nat) (xs : (List KListElem)) (t : KType) :
    KayoProg.run (__kayo_req_resolve_list_literals (ε := Empty) xs t) (runFuel kayo_resolve_return_step __k) = __kayo_fn_resolve_list_literals_fuel __k xs t := by
  unfold KayoProg.run
  rw [resolve_list_literals_request_eval]
  cases __kayo_fn_resolve_list_literals_fuel __k xs t <;> rfl


theorem fixed_literals_zero (e : KExpr) (t : KType) :
    __kayo_fn_fixed_literals_fuel 0 e t = .timeout := rfl

theorem fixed_literals_raw_succ (__k : Nat) (e : KExpr) (t : KType) :
    runFuel kayo_resolve_return_step (__k + 1) (.call_fixed_literals e t) =
      tagOutcome kayo_resolve_returnOut.ret_fixed_literals (KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_resolve_return_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fixed_literals e t) (runFuel kayo_resolve_return_step __k) kayo_resolve_returnOut.ret_fixed_literals

theorem fixed_literals_succ (__k : Nat) (e : KExpr) (t : KType) :
    __kayo_fn_fixed_literals_fuel (__k + 1) e t = KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_resolve_return_step __k) := by
  unfold __kayo_fn_fixed_literals_fuel
  rw [fixed_literals_raw_succ]
  cases KayoProg.run (__kayo_body_fixed_literals e t) (runFuel kayo_resolve_return_step __k) <;> rfl

theorem fixed_literals_dispatch (__k : Nat) (e : KExpr) (t : KType) :
    runFuel kayo_resolve_return_step __k (.call_fixed_literals e t) = tagOutcome kayo_resolve_returnOut.ret_fixed_literals (__kayo_fn_fixed_literals_fuel __k e t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fixed_literals_raw_succ, fixed_literals_succ]

theorem fixed_literals_return_tag (__k : Nat) (e : KExpr) (t : KType) (__out : kayo_resolve_returnOut)
    (__h : runFuel kayo_resolve_return_step __k (.call_fixed_literals e t) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_fixed_literals __v ∧ __kayo_fn_fixed_literals_fuel __k e t = .ok __v := by
  rw [fixed_literals_dispatch] at __h
  cases __r : __kayo_fn_fixed_literals_fuel __k e t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fixed_literals_request_eval {ε : Type} (__k : Nat) (e : KExpr) (t : KType) :
    KayoProg.eval (__kayo_req_fixed_literals (ε := ε) e t) (runFuel kayo_resolve_return_step __k) =
      match __kayo_fn_fixed_literals_fuel __k e t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fixed_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fixed_literals_dispatch]
  cases __kayo_fn_fixed_literals_fuel __k e t <;> rfl

theorem fixed_literals_request_run (__k : Nat) (e : KExpr) (t : KType) :
    KayoProg.run (__kayo_req_fixed_literals (ε := Empty) e t) (runFuel kayo_resolve_return_step __k) = __kayo_fn_fixed_literals_fuel __k e t := by
  unfold KayoProg.run
  rw [fixed_literals_request_eval]
  cases __kayo_fn_fixed_literals_fuel __k e t <;> rfl


theorem resolve_literals_zero (e : KExpr) (expected : (Option KType)) :
    __kayo_fn_resolve_literals_fuel 0 e expected = .timeout := rfl

theorem resolve_literals_raw_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    runFuel kayo_resolve_return_step (__k + 1) (.call_resolve_literals e expected) =
      tagOutcome kayo_resolve_returnOut.ret_resolve_literals (KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_resolve_return_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_literals e expected) (runFuel kayo_resolve_return_step __k) kayo_resolve_returnOut.ret_resolve_literals

theorem resolve_literals_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    __kayo_fn_resolve_literals_fuel (__k + 1) e expected = KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_resolve_return_step __k) := by
  unfold __kayo_fn_resolve_literals_fuel
  rw [resolve_literals_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_literals e expected) (runFuel kayo_resolve_return_step __k) <;> rfl

theorem resolve_literals_dispatch (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    runFuel kayo_resolve_return_step __k (.call_resolve_literals e expected) = tagOutcome kayo_resolve_returnOut.ret_resolve_literals (__kayo_fn_resolve_literals_fuel __k e expected) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_literals_raw_succ, resolve_literals_succ]

theorem resolve_literals_return_tag (__k : Nat) (e : KExpr) (expected : (Option KType)) (__out : kayo_resolve_returnOut)
    (__h : runFuel kayo_resolve_return_step __k (.call_resolve_literals e expected) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_resolve_literals __v ∧ __kayo_fn_resolve_literals_fuel __k e expected = .ok __v := by
  rw [resolve_literals_dispatch] at __h
  cases __r : __kayo_fn_resolve_literals_fuel __k e expected <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_literals_request_eval {ε : Type} (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    KayoProg.eval (__kayo_req_resolve_literals (ε := ε) e expected) (runFuel kayo_resolve_return_step __k) =
      match __kayo_fn_resolve_literals_fuel __k e expected with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_literals_dispatch]
  cases __kayo_fn_resolve_literals_fuel __k e expected <;> rfl

theorem resolve_literals_request_run (__k : Nat) (e : KExpr) (expected : (Option KType)) :
    KayoProg.run (__kayo_req_resolve_literals (ε := Empty) e expected) (runFuel kayo_resolve_return_step __k) = __kayo_fn_resolve_literals_fuel __k e expected := by
  unfold KayoProg.run
  rw [resolve_literals_request_eval]
  cases __kayo_fn_resolve_literals_fuel __k e expected <;> rfl


theorem width_hint_zero (e : KExpr) (scope : (KayoMap String WidthHint)) :
    __kayo_fn_width_hint_fuel 0 e scope = .timeout := rfl

theorem width_hint_raw_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    runFuel kayo_width_hint_step (__k + 1) (.call_width_hint e scope) =
      tagOutcome kayo_width_hintOut.ret_width_hint (KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) kayo_width_hintOut.ret_width_hint

theorem width_hint_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    __kayo_fn_width_hint_fuel (__k + 1) e scope = KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) := by
  unfold __kayo_fn_width_hint_fuel
  rw [width_hint_raw_succ]
  cases KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) <;> rfl

theorem width_hint_dispatch (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    runFuel kayo_width_hint_step __k (.call_width_hint e scope) = tagOutcome kayo_width_hintOut.ret_width_hint (__kayo_fn_width_hint_fuel __k e scope) := by
  cases __k with
  | zero => rfl
  | succ k => rw [width_hint_raw_succ, width_hint_succ]

theorem width_hint_return_tag (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) (__out : kayo_width_hintOut)
    (__h : runFuel kayo_width_hint_step __k (.call_width_hint e scope) = .ok __out) :
    ∃ __v : WidthHint, __out = .ret_width_hint __v ∧ __kayo_fn_width_hint_fuel __k e scope = .ok __v := by
  rw [width_hint_dispatch] at __h
  cases __r : __kayo_fn_width_hint_fuel __k e scope <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem width_hint_request_eval {ε : Type} (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    KayoProg.eval (__kayo_req_width_hint (ε := ε) e scope) (runFuel kayo_width_hint_step __k) =
      match __kayo_fn_width_hint_fuel __k e scope with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_width_hint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, width_hint_dispatch]
  cases __kayo_fn_width_hint_fuel __k e scope <;> rfl

theorem width_hint_request_run (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    KayoProg.run (__kayo_req_width_hint (ε := Empty) e scope) (runFuel kayo_width_hint_step __k) = __kayo_fn_width_hint_fuel __k e scope := by
  unfold KayoProg.run
  rw [width_hint_request_eval]
  cases __kayo_fn_width_hint_fuel __k e scope <;> rfl


theorem parse_float_lit_val_zero (text : String) :
    __kayo_fn_parse_float_lit_val_fuel 0 text = .timeout := rfl

theorem parse_float_lit_val_raw_succ (__k : Nat) (text : String) :
    runFuel kayo_parse_float_lit_val_step (__k + 1) (.call_parse_float_lit_val text) =
      tagOutcome kayo_parse_float_lit_valOut.ret_parse_float_lit_val (KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) kayo_parse_float_lit_valOut.ret_parse_float_lit_val

theorem parse_float_lit_val_succ (__k : Nat) (text : String) :
    __kayo_fn_parse_float_lit_val_fuel (__k + 1) text = KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) := by
  unfold __kayo_fn_parse_float_lit_val_fuel
  rw [parse_float_lit_val_raw_succ]
  cases KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) <;> rfl

theorem parse_float_lit_val_dispatch (__k : Nat) (text : String) :
    runFuel kayo_parse_float_lit_val_step __k (.call_parse_float_lit_val text) = tagOutcome kayo_parse_float_lit_valOut.ret_parse_float_lit_val (__kayo_fn_parse_float_lit_val_fuel __k text) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_float_lit_val_raw_succ, parse_float_lit_val_succ]

theorem parse_float_lit_val_return_tag (__k : Nat) (text : String) (__out : kayo_parse_float_lit_valOut)
    (__h : runFuel kayo_parse_float_lit_val_step __k (.call_parse_float_lit_val text) = .ok __out) :
    ∃ __v : KVal, __out = .ret_parse_float_lit_val __v ∧ __kayo_fn_parse_float_lit_val_fuel __k text = .ok __v := by
  rw [parse_float_lit_val_dispatch] at __h
  cases __r : __kayo_fn_parse_float_lit_val_fuel __k text <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_float_lit_val_request_eval {ε : Type} (__k : Nat) (text : String) :
    KayoProg.eval (__kayo_req_parse_float_lit_val (ε := ε) text) (runFuel kayo_parse_float_lit_val_step __k) =
      match __kayo_fn_parse_float_lit_val_fuel __k text with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_float_lit_val KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_float_lit_val_dispatch]
  cases __kayo_fn_parse_float_lit_val_fuel __k text <;> rfl

theorem parse_float_lit_val_request_run (__k : Nat) (text : String) :
    KayoProg.run (__kayo_req_parse_float_lit_val (ε := Empty) text) (runFuel kayo_parse_float_lit_val_step __k) = __kayo_fn_parse_float_lit_val_fuel __k text := by
  unfold KayoProg.run
  rw [parse_float_lit_val_request_eval]
  cases __kayo_fn_parse_float_lit_val_fuel __k text <;> rfl


theorem list_elem_to_pat_zero (el : KListElem) :
    __kayo_fn_list_elem_to_pat_fuel 0 el = .timeout := rfl

theorem list_elem_to_pat_raw_succ (__k : Nat) (el : KListElem) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_list_elem_to_pat el) =
      tagOutcome kayo_list_elem_to_patOut.ret_list_elem_to_pat (KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_list_elem_to_pat

theorem list_elem_to_pat_succ (__k : Nat) (el : KListElem) :
    __kayo_fn_list_elem_to_pat_fuel (__k + 1) el = KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_list_elem_to_pat_fuel
  rw [list_elem_to_pat_raw_succ]
  cases KayoProg.run (__kayo_body_list_elem_to_pat el) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem list_elem_to_pat_dispatch (__k : Nat) (el : KListElem) :
    runFuel kayo_list_elem_to_pat_step __k (.call_list_elem_to_pat el) = tagOutcome kayo_list_elem_to_patOut.ret_list_elem_to_pat (__kayo_fn_list_elem_to_pat_fuel __k el) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_elem_to_pat_raw_succ, list_elem_to_pat_succ]

theorem list_elem_to_pat_return_tag (__k : Nat) (el : KListElem) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_list_elem_to_pat el) = .ok __out) :
    ∃ __v : KListPatElem, __out = .ret_list_elem_to_pat __v ∧ __kayo_fn_list_elem_to_pat_fuel __k el = .ok __v := by
  rw [list_elem_to_pat_dispatch] at __h
  cases __r : __kayo_fn_list_elem_to_pat_fuel __k el <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_elem_to_pat_request_eval {ε : Type} (__k : Nat) (el : KListElem) :
    KayoProg.eval (__kayo_req_list_elem_to_pat (ε := ε) el) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_list_elem_to_pat_fuel __k el with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_elem_to_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_elem_to_pat_dispatch]
  cases __kayo_fn_list_elem_to_pat_fuel __k el <;> rfl

theorem list_elem_to_pat_request_run (__k : Nat) (el : KListElem) :
    KayoProg.run (__kayo_req_list_elem_to_pat (ε := Empty) el) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_list_elem_to_pat_fuel __k el := by
  unfold KayoProg.run
  rw [list_elem_to_pat_request_eval]
  cases __kayo_fn_list_elem_to_pat_fuel __k el <;> rfl


theorem list_elems_to_pat_list_zero (xs : (List KListElem)) :
    __kayo_fn_list_elems_to_pat_list_fuel 0 xs = .timeout := rfl

theorem list_elems_to_pat_list_raw_succ (__k : Nat) (xs : (List KListElem)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_list_elems_to_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_list_elems_to_pat_list (KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_list_elems_to_pat_list

theorem list_elems_to_pat_list_succ (__k : Nat) (xs : (List KListElem)) :
    __kayo_fn_list_elems_to_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_list_elems_to_pat_list_fuel
  rw [list_elems_to_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_list_elems_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem list_elems_to_pat_list_dispatch (__k : Nat) (xs : (List KListElem)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_list_elems_to_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_list_elems_to_pat_list (__kayo_fn_list_elems_to_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_elems_to_pat_list_raw_succ, list_elems_to_pat_list_succ]

theorem list_elems_to_pat_list_return_tag (__k : Nat) (xs : (List KListElem)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_list_elems_to_pat_list xs) = .ok __out) :
    ∃ __v : KListPatElemList, __out = .ret_list_elems_to_pat_list __v ∧ __kayo_fn_list_elems_to_pat_list_fuel __k xs = .ok __v := by
  rw [list_elems_to_pat_list_dispatch] at __h
  cases __r : __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_elems_to_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KListElem)) :
    KayoProg.eval (__kayo_req_list_elems_to_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_list_elems_to_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_elems_to_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_elems_to_pat_list_dispatch]
  cases __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rfl

theorem list_elems_to_pat_list_request_run (__k : Nat) (xs : (List KListElem)) :
    KayoProg.run (__kayo_req_list_elems_to_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_list_elems_to_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [list_elems_to_pat_list_request_eval]
  cases __kayo_fn_list_elems_to_pat_list_fuel __k xs <;> rfl


theorem inits_to_field_pat_list_zero (xs : (List KFieldInit)) :
    __kayo_fn_inits_to_field_pat_list_fuel 0 xs = .timeout := rfl

theorem inits_to_field_pat_list_raw_succ (__k : Nat) (xs : (List KFieldInit)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_inits_to_field_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_inits_to_field_pat_list (KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_inits_to_field_pat_list

theorem inits_to_field_pat_list_succ (__k : Nat) (xs : (List KFieldInit)) :
    __kayo_fn_inits_to_field_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_inits_to_field_pat_list_fuel
  rw [inits_to_field_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_inits_to_field_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem inits_to_field_pat_list_dispatch (__k : Nat) (xs : (List KFieldInit)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_inits_to_field_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_inits_to_field_pat_list (__kayo_fn_inits_to_field_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inits_to_field_pat_list_raw_succ, inits_to_field_pat_list_succ]

theorem inits_to_field_pat_list_return_tag (__k : Nat) (xs : (List KFieldInit)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_inits_to_field_pat_list xs) = .ok __out) :
    ∃ __v : KFieldPatList, __out = .ret_inits_to_field_pat_list __v ∧ __kayo_fn_inits_to_field_pat_list_fuel __k xs = .ok __v := by
  rw [inits_to_field_pat_list_dispatch] at __h
  cases __r : __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inits_to_field_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KFieldInit)) :
    KayoProg.eval (__kayo_req_inits_to_field_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_inits_to_field_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inits_to_field_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inits_to_field_pat_list_dispatch]
  cases __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rfl

theorem inits_to_field_pat_list_request_run (__k : Nat) (xs : (List KFieldInit)) :
    KayoProg.run (__kayo_req_inits_to_field_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_inits_to_field_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [inits_to_field_pat_list_request_eval]
  cases __kayo_fn_inits_to_field_pat_list_fuel __k xs <;> rfl


theorem exprs_to_pat_list_zero (xs : (List KExpr)) :
    __kayo_fn_exprs_to_pat_list_fuel 0 xs = .timeout := rfl

theorem exprs_to_pat_list_raw_succ (__k : Nat) (xs : (List KExpr)) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_exprs_to_pat_list xs) =
      tagOutcome kayo_list_elem_to_patOut.ret_exprs_to_pat_list (KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_exprs_to_pat_list

theorem exprs_to_pat_list_succ (__k : Nat) (xs : (List KExpr)) :
    __kayo_fn_exprs_to_pat_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_exprs_to_pat_list_fuel
  rw [exprs_to_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_to_pat_list xs) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem exprs_to_pat_list_dispatch (__k : Nat) (xs : (List KExpr)) :
    runFuel kayo_list_elem_to_pat_step __k (.call_exprs_to_pat_list xs) = tagOutcome kayo_list_elem_to_patOut.ret_exprs_to_pat_list (__kayo_fn_exprs_to_pat_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_to_pat_list_raw_succ, exprs_to_pat_list_succ]

theorem exprs_to_pat_list_return_tag (__k : Nat) (xs : (List KExpr)) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_exprs_to_pat_list xs) = .ok __out) :
    ∃ __v : KPatList, __out = .ret_exprs_to_pat_list __v ∧ __kayo_fn_exprs_to_pat_list_fuel __k xs = .ok __v := by
  rw [exprs_to_pat_list_dispatch] at __h
  cases __r : __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_to_pat_list_request_eval {ε : Type} (__k : Nat) (xs : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_to_pat_list (ε := ε) xs) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_exprs_to_pat_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_to_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_to_pat_list_dispatch]
  cases __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rfl

theorem exprs_to_pat_list_request_run (__k : Nat) (xs : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_to_pat_list (ε := Empty) xs) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_exprs_to_pat_list_fuel __k xs := by
  unfold KayoProg.run
  rw [exprs_to_pat_list_request_eval]
  cases __kayo_fn_exprs_to_pat_list_fuel __k xs <;> rfl


theorem expr_to_pat_zero (e : KExpr) :
    __kayo_fn_expr_to_pat_fuel 0 e = .timeout := rfl

theorem expr_to_pat_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_list_elem_to_pat_step (__k + 1) (.call_expr_to_pat e) =
      tagOutcome kayo_list_elem_to_patOut.ret_expr_to_pat (KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) kayo_list_elem_to_patOut.ret_expr_to_pat

theorem expr_to_pat_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_expr_to_pat_fuel (__k + 1) e = KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) := by
  unfold __kayo_fn_expr_to_pat_fuel
  rw [expr_to_pat_raw_succ]
  cases KayoProg.run (__kayo_body_expr_to_pat e) (runFuel kayo_list_elem_to_pat_step __k) <;> rfl

theorem expr_to_pat_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_list_elem_to_pat_step __k (.call_expr_to_pat e) = tagOutcome kayo_list_elem_to_patOut.ret_expr_to_pat (__kayo_fn_expr_to_pat_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_to_pat_raw_succ, expr_to_pat_succ]

theorem expr_to_pat_return_tag (__k : Nat) (e : KExpr) (__out : kayo_list_elem_to_patOut)
    (__h : runFuel kayo_list_elem_to_pat_step __k (.call_expr_to_pat e) = .ok __out) :
    ∃ __v : KPat, __out = .ret_expr_to_pat __v ∧ __kayo_fn_expr_to_pat_fuel __k e = .ok __v := by
  rw [expr_to_pat_dispatch] at __h
  cases __r : __kayo_fn_expr_to_pat_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_to_pat_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_expr_to_pat (ε := ε) e) (runFuel kayo_list_elem_to_pat_step __k) =
      match __kayo_fn_expr_to_pat_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_to_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_to_pat_dispatch]
  cases __kayo_fn_expr_to_pat_fuel __k e <;> rfl

theorem expr_to_pat_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_expr_to_pat (ε := Empty) e) (runFuel kayo_list_elem_to_pat_step __k) = __kayo_fn_expr_to_pat_fuel __k e := by
  unfold KayoProg.run
  rw [expr_to_pat_request_eval]
  cases __kayo_fn_expr_to_pat_fuel __k e <;> rfl


end KayoSpec

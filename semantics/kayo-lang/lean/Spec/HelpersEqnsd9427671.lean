module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


end KayoSpec

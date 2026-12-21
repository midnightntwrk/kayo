module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


end KayoSpec

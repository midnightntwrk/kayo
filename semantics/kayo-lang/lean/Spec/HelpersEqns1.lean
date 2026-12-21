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


end KayoSpec

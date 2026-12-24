module
public import Spec.BuiltinsInt

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem int_pow_zero (a : Int) (b : Int) :
    __kayo_fn_int_pow_fuel 0 a b = .timeout := rfl

theorem int_pow_raw_succ (__k : Nat) (a : Int) (b : Int) :
    runFuel kayo_int_pow_step (__k + 1) (.call_int_pow a b) =
      tagOutcome kayo_int_powOut.ret_int_pow (KayoProg.run (__kayo_body_int_pow a b) (runFuel kayo_int_pow_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_int_pow a b) (runFuel kayo_int_pow_step __k) kayo_int_powOut.ret_int_pow

theorem int_pow_succ (__k : Nat) (a : Int) (b : Int) :
    __kayo_fn_int_pow_fuel (__k + 1) a b = KayoProg.run (__kayo_body_int_pow a b) (runFuel kayo_int_pow_step __k) := by
  unfold __kayo_fn_int_pow_fuel
  rw [int_pow_raw_succ]
  cases KayoProg.run (__kayo_body_int_pow a b) (runFuel kayo_int_pow_step __k) <;> rfl

theorem int_pow_dispatch (__k : Nat) (a : Int) (b : Int) :
    runFuel kayo_int_pow_step __k (.call_int_pow a b) = tagOutcome kayo_int_powOut.ret_int_pow (__kayo_fn_int_pow_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [int_pow_raw_succ, int_pow_succ]

theorem int_pow_return_tag (__k : Nat) (a : Int) (b : Int) (__out : kayo_int_powOut)
    (__h : runFuel kayo_int_pow_step __k (.call_int_pow a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_int_pow __v ∧ __kayo_fn_int_pow_fuel __k a b = .ok __v := by
  rw [int_pow_dispatch] at __h
  cases __r : __kayo_fn_int_pow_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem int_pow_request_eval {ε : Type} (__k : Nat) (a : Int) (b : Int) :
    KayoProg.eval (__kayo_req_int_pow (ε := ε) a b) (runFuel kayo_int_pow_step __k) =
      match __kayo_fn_int_pow_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_int_pow KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, int_pow_dispatch]
  cases __kayo_fn_int_pow_fuel __k a b <;> rfl

theorem int_pow_request_run (__k : Nat) (a : Int) (b : Int) :
    KayoProg.run (__kayo_req_int_pow (ε := Empty) a b) (runFuel kayo_int_pow_step __k) = __kayo_fn_int_pow_fuel __k a b := by
  unfold KayoProg.run
  rw [int_pow_request_eval]
  cases __kayo_fn_int_pow_fuel __k a b <;> rfl


theorem small_bits_zero (a : Int) (acc : Int) :
    __kayo_fn_small_bits_fuel 0 a acc = .timeout := rfl

theorem small_bits_raw_succ (__k : Nat) (a : Int) (acc : Int) :
    runFuel kayo_small_bits_step (__k + 1) (.call_small_bits a acc) =
      tagOutcome kayo_small_bitsOut.ret_small_bits (KayoProg.run (__kayo_body_small_bits a acc) (runFuel kayo_small_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_small_bits a acc) (runFuel kayo_small_bits_step __k) kayo_small_bitsOut.ret_small_bits

theorem small_bits_succ (__k : Nat) (a : Int) (acc : Int) :
    __kayo_fn_small_bits_fuel (__k + 1) a acc = KayoProg.run (__kayo_body_small_bits a acc) (runFuel kayo_small_bits_step __k) := by
  unfold __kayo_fn_small_bits_fuel
  rw [small_bits_raw_succ]
  cases KayoProg.run (__kayo_body_small_bits a acc) (runFuel kayo_small_bits_step __k) <;> rfl

theorem small_bits_dispatch (__k : Nat) (a : Int) (acc : Int) :
    runFuel kayo_small_bits_step __k (.call_small_bits a acc) = tagOutcome kayo_small_bitsOut.ret_small_bits (__kayo_fn_small_bits_fuel __k a acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [small_bits_raw_succ, small_bits_succ]

theorem small_bits_return_tag (__k : Nat) (a : Int) (acc : Int) (__out : kayo_small_bitsOut)
    (__h : runFuel kayo_small_bits_step __k (.call_small_bits a acc) = .ok __out) :
    ∃ __v : Int, __out = .ret_small_bits __v ∧ __kayo_fn_small_bits_fuel __k a acc = .ok __v := by
  rw [small_bits_dispatch] at __h
  cases __r : __kayo_fn_small_bits_fuel __k a acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem small_bits_request_eval {ε : Type} (__k : Nat) (a : Int) (acc : Int) :
    KayoProg.eval (__kayo_req_small_bits (ε := ε) a acc) (runFuel kayo_small_bits_step __k) =
      match __kayo_fn_small_bits_fuel __k a acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_small_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, small_bits_dispatch]
  cases __kayo_fn_small_bits_fuel __k a acc <;> rfl

theorem small_bits_request_run (__k : Nat) (a : Int) (acc : Int) :
    KayoProg.run (__kayo_req_small_bits (ε := Empty) a acc) (runFuel kayo_small_bits_step __k) = __kayo_fn_small_bits_fuel __k a acc := by
  unfold KayoProg.run
  rw [small_bits_request_eval]
  cases __kayo_fn_small_bits_fuel __k a acc <;> rfl


theorem int_bitwise_zero (op : Int) (a : Int) (b : Int) :
    __kayo_fn_int_bitwise_fuel 0 op a b = .timeout := rfl

theorem int_bitwise_raw_succ (__k : Nat) (op : Int) (a : Int) (b : Int) :
    runFuel kayo_int_bitwise_step (__k + 1) (.call_int_bitwise op a b) =
      tagOutcome kayo_int_bitwiseOut.ret_int_bitwise (KayoProg.run (__kayo_body_int_bitwise op a b) (runFuel kayo_int_bitwise_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_int_bitwise op a b) (runFuel kayo_int_bitwise_step __k) kayo_int_bitwiseOut.ret_int_bitwise

theorem int_bitwise_succ (__k : Nat) (op : Int) (a : Int) (b : Int) :
    __kayo_fn_int_bitwise_fuel (__k + 1) op a b = KayoProg.run (__kayo_body_int_bitwise op a b) (runFuel kayo_int_bitwise_step __k) := by
  unfold __kayo_fn_int_bitwise_fuel
  rw [int_bitwise_raw_succ]
  cases KayoProg.run (__kayo_body_int_bitwise op a b) (runFuel kayo_int_bitwise_step __k) <;> rfl

theorem int_bitwise_dispatch (__k : Nat) (op : Int) (a : Int) (b : Int) :
    runFuel kayo_int_bitwise_step __k (.call_int_bitwise op a b) = tagOutcome kayo_int_bitwiseOut.ret_int_bitwise (__kayo_fn_int_bitwise_fuel __k op a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [int_bitwise_raw_succ, int_bitwise_succ]

theorem int_bitwise_return_tag (__k : Nat) (op : Int) (a : Int) (b : Int) (__out : kayo_int_bitwiseOut)
    (__h : runFuel kayo_int_bitwise_step __k (.call_int_bitwise op a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_int_bitwise __v ∧ __kayo_fn_int_bitwise_fuel __k op a b = .ok __v := by
  rw [int_bitwise_dispatch] at __h
  cases __r : __kayo_fn_int_bitwise_fuel __k op a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem int_bitwise_request_eval {ε : Type} (__k : Nat) (op : Int) (a : Int) (b : Int) :
    KayoProg.eval (__kayo_req_int_bitwise (ε := ε) op a b) (runFuel kayo_int_bitwise_step __k) =
      match __kayo_fn_int_bitwise_fuel __k op a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_int_bitwise KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, int_bitwise_dispatch]
  cases __kayo_fn_int_bitwise_fuel __k op a b <;> rfl

theorem int_bitwise_request_run (__k : Nat) (op : Int) (a : Int) (b : Int) :
    KayoProg.run (__kayo_req_int_bitwise (ε := Empty) op a b) (runFuel kayo_int_bitwise_step __k) = __kayo_fn_int_bitwise_fuel __k op a b := by
  unfold KayoProg.run
  rw [int_bitwise_request_eval]
  cases __kayo_fn_int_bitwise_fuel __k op a b <;> rfl


theorem magnitude_bits_zero (a : Int) (acc : Int) :
    __kayo_fn_magnitude_bits_fuel 0 a acc = .timeout := rfl

theorem magnitude_bits_raw_succ (__k : Nat) (a : Int) (acc : Int) :
    runFuel kayo_magnitude_bits_step (__k + 1) (.call_magnitude_bits a acc) =
      tagOutcome kayo_magnitude_bitsOut.ret_magnitude_bits (KayoProg.run (__kayo_body_magnitude_bits a acc) (runFuel kayo_magnitude_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_magnitude_bits a acc) (runFuel kayo_magnitude_bits_step __k) kayo_magnitude_bitsOut.ret_magnitude_bits

theorem magnitude_bits_succ (__k : Nat) (a : Int) (acc : Int) :
    __kayo_fn_magnitude_bits_fuel (__k + 1) a acc = KayoProg.run (__kayo_body_magnitude_bits a acc) (runFuel kayo_magnitude_bits_step __k) := by
  unfold __kayo_fn_magnitude_bits_fuel
  rw [magnitude_bits_raw_succ]
  cases KayoProg.run (__kayo_body_magnitude_bits a acc) (runFuel kayo_magnitude_bits_step __k) <;> rfl

theorem magnitude_bits_dispatch (__k : Nat) (a : Int) (acc : Int) :
    runFuel kayo_magnitude_bits_step __k (.call_magnitude_bits a acc) = tagOutcome kayo_magnitude_bitsOut.ret_magnitude_bits (__kayo_fn_magnitude_bits_fuel __k a acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [magnitude_bits_raw_succ, magnitude_bits_succ]

theorem magnitude_bits_return_tag (__k : Nat) (a : Int) (acc : Int) (__out : kayo_magnitude_bitsOut)
    (__h : runFuel kayo_magnitude_bits_step __k (.call_magnitude_bits a acc) = .ok __out) :
    ∃ __v : Int, __out = .ret_magnitude_bits __v ∧ __kayo_fn_magnitude_bits_fuel __k a acc = .ok __v := by
  rw [magnitude_bits_dispatch] at __h
  cases __r : __kayo_fn_magnitude_bits_fuel __k a acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem magnitude_bits_request_eval {ε : Type} (__k : Nat) (a : Int) (acc : Int) :
    KayoProg.eval (__kayo_req_magnitude_bits (ε := ε) a acc) (runFuel kayo_magnitude_bits_step __k) =
      match __kayo_fn_magnitude_bits_fuel __k a acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_magnitude_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, magnitude_bits_dispatch]
  cases __kayo_fn_magnitude_bits_fuel __k a acc <;> rfl

theorem magnitude_bits_request_run (__k : Nat) (a : Int) (acc : Int) :
    KayoProg.run (__kayo_req_magnitude_bits (ε := Empty) a acc) (runFuel kayo_magnitude_bits_step __k) = __kayo_fn_magnitude_bits_fuel __k a acc := by
  unfold KayoProg.run
  rw [magnitude_bits_request_eval]
  cases __kayo_fn_magnitude_bits_fuel __k a acc <;> rfl


theorem digits_value_zero (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    __kayo_worker_digits_value 0 s i acc __prev = .timeout := rfl

theorem digits_value_raw_succ (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    runFuel kayo_digits_value_step (__k + 1) (.call_digits_value s i acc __prev) =
      tagOutcome kayo_digits_valueOut.ret_digits_value (KayoProg.run (__kayo_body_digits_value s i acc __prev) (runFuel kayo_digits_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_digits_value s i acc __prev) (runFuel kayo_digits_value_step __k) kayo_digits_valueOut.ret_digits_value

theorem digits_value_succ (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    __kayo_worker_digits_value (__k + 1) s i acc __prev = KayoProg.run (__kayo_body_digits_value s i acc __prev) (runFuel kayo_digits_value_step __k) := by
  unfold __kayo_worker_digits_value
  rw [digits_value_raw_succ]
  cases KayoProg.run (__kayo_body_digits_value s i acc __prev) (runFuel kayo_digits_value_step __k) <;> rfl

theorem digits_value_dispatch (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    runFuel kayo_digits_value_step __k (.call_digits_value s i acc __prev) = tagOutcome kayo_digits_valueOut.ret_digits_value (__kayo_worker_digits_value __k s i acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [digits_value_raw_succ, digits_value_succ]

theorem digits_value_return_tag (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) (__out : kayo_digits_valueOut)
    (__h : runFuel kayo_digits_value_step __k (.call_digits_value s i acc __prev) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_digits_value __v ∧ __kayo_worker_digits_value __k s i acc __prev = .ok __v := by
  rw [digits_value_dispatch] at __h
  cases __r : __kayo_worker_digits_value __k s i acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem digits_value_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_digits_value (ε := ε) s i acc __prev) (runFuel kayo_digits_value_step __k) =
      match __kayo_worker_digits_value __k s i acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_digits_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, digits_value_dispatch]
  cases __kayo_worker_digits_value __k s i acc __prev <;> rfl

theorem digits_value_request_run (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    KayoProg.run (__kayo_req_digits_value (ε := Empty) s i acc __prev) (runFuel kayo_digits_value_step __k) = __kayo_worker_digits_value __k s i acc __prev := by
  unfold KayoProg.run
  rw [digits_value_request_eval]
  cases __kayo_worker_digits_value __k s i acc __prev <;> rfl


end KayoSpec

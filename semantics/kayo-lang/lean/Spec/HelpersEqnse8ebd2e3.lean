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


theorem ctor_key_before_zero (ord : DeclOrder) (a : KVal) (b : KVal) :
    __kayo_fn_ctor_key_before_fuel 0 ord a b = .timeout := rfl

theorem ctor_key_before_raw_succ (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    runFuel kayo_ctor_key_before_step (__k + 1) (.call_ctor_key_before ord a b) =
      tagOutcome kayo_ctor_key_beforeOut.ret_ctor_key_before (KayoProg.run (__kayo_body_ctor_key_before ord a b) (runFuel kayo_ctor_key_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) kayo_ctor_key_beforeOut.ret_ctor_key_before

theorem ctor_key_before_succ (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    __kayo_fn_ctor_key_before_fuel (__k + 1) ord a b = KayoProg.run (__kayo_body_ctor_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) := by
  unfold __kayo_fn_ctor_key_before_fuel
  rw [ctor_key_before_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) <;> rfl

theorem ctor_key_before_dispatch (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    runFuel kayo_ctor_key_before_step __k (.call_ctor_key_before ord a b) = tagOutcome kayo_ctor_key_beforeOut.ret_ctor_key_before (__kayo_fn_ctor_key_before_fuel __k ord a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_key_before_raw_succ, ctor_key_before_succ]

theorem ctor_key_before_return_tag (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) (__out : kayo_ctor_key_beforeOut)
    (__h : runFuel kayo_ctor_key_before_step __k (.call_ctor_key_before ord a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ctor_key_before __v ∧ __kayo_fn_ctor_key_before_fuel __k ord a b = .ok __v := by
  rw [ctor_key_before_dispatch] at __h
  cases __r : __kayo_fn_ctor_key_before_fuel __k ord a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_key_before_request_eval {ε : Type} (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_ctor_key_before (ε := ε) ord a b) (runFuel kayo_ctor_key_before_step __k) =
      match __kayo_fn_ctor_key_before_fuel __k ord a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_key_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_key_before_dispatch]
  cases __kayo_fn_ctor_key_before_fuel __k ord a b <;> rfl

theorem ctor_key_before_request_run (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_ctor_key_before (ε := Empty) ord a b) (runFuel kayo_ctor_key_before_step __k) = __kayo_fn_ctor_key_before_fuel __k ord a b := by
  unfold KayoProg.run
  rw [ctor_key_before_request_eval]
  cases __kayo_fn_ctor_key_before_fuel __k ord a b <;> rfl


theorem key_before_zero (ord : DeclOrder) (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel 0 ord a b = .timeout := rfl

theorem key_before_raw_succ (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    runFuel kayo_ctor_key_before_step (__k + 1) (.call_key_before ord a b) =
      tagOutcome kayo_ctor_key_beforeOut.ret_key_before (KayoProg.run (__kayo_body_key_before ord a b) (runFuel kayo_ctor_key_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) kayo_ctor_key_beforeOut.ret_key_before

theorem key_before_succ (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    __kayo_fn_key_before_fuel (__k + 1) ord a b = KayoProg.run (__kayo_body_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) := by
  unfold __kayo_fn_key_before_fuel
  rw [key_before_raw_succ]
  cases KayoProg.run (__kayo_body_key_before ord a b) (runFuel kayo_ctor_key_before_step __k) <;> rfl

theorem key_before_dispatch (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    runFuel kayo_ctor_key_before_step __k (.call_key_before ord a b) = tagOutcome kayo_ctor_key_beforeOut.ret_key_before (__kayo_fn_key_before_fuel __k ord a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_before_raw_succ, key_before_succ]

theorem key_before_return_tag (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) (__out : kayo_ctor_key_beforeOut)
    (__h : runFuel kayo_ctor_key_before_step __k (.call_key_before ord a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_key_before __v ∧ __kayo_fn_key_before_fuel __k ord a b = .ok __v := by
  rw [key_before_dispatch] at __h
  cases __r : __kayo_fn_key_before_fuel __k ord a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_before_request_eval {ε : Type} (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_key_before (ε := ε) ord a b) (runFuel kayo_ctor_key_before_step __k) =
      match __kayo_fn_key_before_fuel __k ord a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_before_dispatch]
  cases __kayo_fn_key_before_fuel __k ord a b <;> rfl

theorem key_before_request_run (__k : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_key_before (ε := Empty) ord a b) (runFuel kayo_ctor_key_before_step __k) = __kayo_fn_key_before_fuel __k ord a b := by
  unfold KayoProg.run
  rw [key_before_request_eval]
  cases __kayo_fn_key_before_fuel __k ord a b <;> rfl


theorem keys_before_zero (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel 0 ord xs ys = .timeout := rfl

theorem keys_before_raw_succ (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_ctor_key_before_step (__k + 1) (.call_keys_before ord xs ys) =
      tagOutcome kayo_ctor_key_beforeOut.ret_keys_before (KayoProg.run (__kayo_body_keys_before ord xs ys) (runFuel kayo_ctor_key_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_keys_before ord xs ys) (runFuel kayo_ctor_key_before_step __k) kayo_ctor_key_beforeOut.ret_keys_before

theorem keys_before_succ (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_keys_before_fuel (__k + 1) ord xs ys = KayoProg.run (__kayo_body_keys_before ord xs ys) (runFuel kayo_ctor_key_before_step __k) := by
  unfold __kayo_fn_keys_before_fuel
  rw [keys_before_raw_succ]
  cases KayoProg.run (__kayo_body_keys_before ord xs ys) (runFuel kayo_ctor_key_before_step __k) <;> rfl

theorem keys_before_dispatch (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_ctor_key_before_step __k (.call_keys_before ord xs ys) = tagOutcome kayo_ctor_key_beforeOut.ret_keys_before (__kayo_fn_keys_before_fuel __k ord xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [keys_before_raw_succ, keys_before_succ]

theorem keys_before_return_tag (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_ctor_key_beforeOut)
    (__h : runFuel kayo_ctor_key_before_step __k (.call_keys_before ord xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_keys_before __v ∧ __kayo_fn_keys_before_fuel __k ord xs ys = .ok __v := by
  rw [keys_before_dispatch] at __h
  cases __r : __kayo_fn_keys_before_fuel __k ord xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem keys_before_request_eval {ε : Type} (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_keys_before (ε := ε) ord xs ys) (runFuel kayo_ctor_key_before_step __k) =
      match __kayo_fn_keys_before_fuel __k ord xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_keys_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, keys_before_dispatch]
  cases __kayo_fn_keys_before_fuel __k ord xs ys <;> rfl

theorem keys_before_request_run (__k : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_keys_before (ε := Empty) ord xs ys) (runFuel kayo_ctor_key_before_step __k) = __kayo_fn_keys_before_fuel __k ord xs ys := by
  unfold KayoProg.run
  rw [keys_before_request_eval]
  cases __kayo_fn_keys_before_fuel __k ord xs ys <;> rfl


end KayoSpec

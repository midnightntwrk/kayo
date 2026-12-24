module
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem base_digits_zero (n : Int) (b : Int) (acc : (List Int)) :
    __kayo_fn_base_digits_fuel 0 n b acc = .timeout := rfl

theorem base_digits_raw_succ (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) :
    runFuel kayo_base_digits_step (__k + 1) (.call_base_digits n b acc) =
      tagOutcome kayo_base_digitsOut.ret_base_digits (KayoProg.run (__kayo_body_base_digits n b acc) (runFuel kayo_base_digits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_base_digits n b acc) (runFuel kayo_base_digits_step __k) kayo_base_digitsOut.ret_base_digits

theorem base_digits_succ (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) :
    __kayo_fn_base_digits_fuel (__k + 1) n b acc = KayoProg.run (__kayo_body_base_digits n b acc) (runFuel kayo_base_digits_step __k) := by
  unfold __kayo_fn_base_digits_fuel
  rw [base_digits_raw_succ]
  cases KayoProg.run (__kayo_body_base_digits n b acc) (runFuel kayo_base_digits_step __k) <;> rfl

theorem base_digits_dispatch (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) :
    runFuel kayo_base_digits_step __k (.call_base_digits n b acc) = tagOutcome kayo_base_digitsOut.ret_base_digits (__kayo_fn_base_digits_fuel __k n b acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [base_digits_raw_succ, base_digits_succ]

theorem base_digits_return_tag (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) (__out : kayo_base_digitsOut)
    (__h : runFuel kayo_base_digits_step __k (.call_base_digits n b acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_base_digits __v ∧ __kayo_fn_base_digits_fuel __k n b acc = .ok __v := by
  rw [base_digits_dispatch] at __h
  cases __r : __kayo_fn_base_digits_fuel __k n b acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem base_digits_request_eval {ε : Type} (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_base_digits (ε := ε) n b acc) (runFuel kayo_base_digits_step __k) =
      match __kayo_fn_base_digits_fuel __k n b acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_base_digits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, base_digits_dispatch]
  cases __kayo_fn_base_digits_fuel __k n b acc <;> rfl

theorem base_digits_request_run (__k : Nat) (n : Int) (b : Int) (acc : (List Int)) :
    KayoProg.run (__kayo_req_base_digits (ε := Empty) n b acc) (runFuel kayo_base_digits_step __k) = __kayo_fn_base_digits_fuel __k n b acc := by
  unfold KayoProg.run
  rw [base_digits_request_eval]
  cases __kayo_fn_base_digits_fuel __k n b acc <;> rfl


theorem codes_lt_zero (a : (List Int)) (b : (List Int)) :
    __kayo_fn_codes_lt_fuel 0 a b = .timeout := rfl

theorem codes_lt_raw_succ (__k : Nat) (a : (List Int)) (b : (List Int)) :
    runFuel kayo_codes_lt_step (__k + 1) (.call_codes_lt a b) =
      tagOutcome kayo_codes_ltOut.ret_codes_lt (KayoProg.run (__kayo_body_codes_lt a b) (runFuel kayo_codes_lt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_codes_lt a b) (runFuel kayo_codes_lt_step __k) kayo_codes_ltOut.ret_codes_lt

theorem codes_lt_succ (__k : Nat) (a : (List Int)) (b : (List Int)) :
    __kayo_fn_codes_lt_fuel (__k + 1) a b = KayoProg.run (__kayo_body_codes_lt a b) (runFuel kayo_codes_lt_step __k) := by
  unfold __kayo_fn_codes_lt_fuel
  rw [codes_lt_raw_succ]
  cases KayoProg.run (__kayo_body_codes_lt a b) (runFuel kayo_codes_lt_step __k) <;> rfl

theorem codes_lt_dispatch (__k : Nat) (a : (List Int)) (b : (List Int)) :
    runFuel kayo_codes_lt_step __k (.call_codes_lt a b) = tagOutcome kayo_codes_ltOut.ret_codes_lt (__kayo_fn_codes_lt_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [codes_lt_raw_succ, codes_lt_succ]

theorem codes_lt_return_tag (__k : Nat) (a : (List Int)) (b : (List Int)) (__out : kayo_codes_ltOut)
    (__h : runFuel kayo_codes_lt_step __k (.call_codes_lt a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_codes_lt __v ∧ __kayo_fn_codes_lt_fuel __k a b = .ok __v := by
  rw [codes_lt_dispatch] at __h
  cases __r : __kayo_fn_codes_lt_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem codes_lt_request_eval {ε : Type} (__k : Nat) (a : (List Int)) (b : (List Int)) :
    KayoProg.eval (__kayo_req_codes_lt (ε := ε) a b) (runFuel kayo_codes_lt_step __k) =
      match __kayo_fn_codes_lt_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_codes_lt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, codes_lt_dispatch]
  cases __kayo_fn_codes_lt_fuel __k a b <;> rfl

theorem codes_lt_request_run (__k : Nat) (a : (List Int)) (b : (List Int)) :
    KayoProg.run (__kayo_req_codes_lt (ε := Empty) a b) (runFuel kayo_codes_lt_step __k) = __kayo_fn_codes_lt_fuel __k a b := by
  unfold KayoProg.run
  rw [codes_lt_request_eval]
  cases __kayo_fn_codes_lt_fuel __k a b <;> rfl


theorem count_n_zero (s : (List Int)) (t : (List Int)) (c : Int) :
    __kayo_fn_count_n_fuel 0 s t c = .timeout := rfl

theorem count_n_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) :
    runFuel kayo_count_n_step (__k + 1) (.call_count_n s t c) =
      tagOutcome kayo_count_nOut.ret_count_n (KayoProg.run (__kayo_body_count_n s t c) (runFuel kayo_count_n_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_count_n s t c) (runFuel kayo_count_n_step __k) kayo_count_nOut.ret_count_n

theorem count_n_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) :
    __kayo_fn_count_n_fuel (__k + 1) s t c = KayoProg.run (__kayo_body_count_n s t c) (runFuel kayo_count_n_step __k) := by
  unfold __kayo_fn_count_n_fuel
  rw [count_n_raw_succ]
  cases KayoProg.run (__kayo_body_count_n s t c) (runFuel kayo_count_n_step __k) <;> rfl

theorem count_n_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) :
    runFuel kayo_count_n_step __k (.call_count_n s t c) = tagOutcome kayo_count_nOut.ret_count_n (__kayo_fn_count_n_fuel __k s t c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [count_n_raw_succ, count_n_succ]

theorem count_n_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) (__out : kayo_count_nOut)
    (__h : runFuel kayo_count_n_step __k (.call_count_n s t c) = .ok __out) :
    ∃ __v : Int, __out = .ret_count_n __v ∧ __kayo_fn_count_n_fuel __k s t c = .ok __v := by
  rw [count_n_dispatch] at __h
  cases __r : __kayo_fn_count_n_fuel __k s t c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem count_n_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) :
    KayoProg.eval (__kayo_req_count_n (ε := ε) s t c) (runFuel kayo_count_n_step __k) =
      match __kayo_fn_count_n_fuel __k s t c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_count_n KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, count_n_dispatch]
  cases __kayo_fn_count_n_fuel __k s t c <;> rfl

theorem count_n_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (c : Int) :
    KayoProg.run (__kayo_req_count_n (ε := Empty) s t c) (runFuel kayo_count_n_step __k) = __kayo_fn_count_n_fuel __k s t c := by
  unfold KayoProg.run
  rw [count_n_request_eval]
  cases __kayo_fn_count_n_fuel __k s t c <;> rfl


theorem starts_with_codes_zero (s : (List Int)) (t : (List Int)) :
    __kayo_fn_starts_with_codes_fuel 0 s t = .timeout := rfl

theorem starts_with_codes_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) :
    runFuel kayo_starts_with_codes_step (__k + 1) (.call_starts_with_codes s t) =
      tagOutcome kayo_starts_with_codesOut.ret_starts_with_codes (KayoProg.run (__kayo_body_starts_with_codes s t) (runFuel kayo_starts_with_codes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_starts_with_codes s t) (runFuel kayo_starts_with_codes_step __k) kayo_starts_with_codesOut.ret_starts_with_codes

theorem starts_with_codes_succ (__k : Nat) (s : (List Int)) (t : (List Int)) :
    __kayo_fn_starts_with_codes_fuel (__k + 1) s t = KayoProg.run (__kayo_body_starts_with_codes s t) (runFuel kayo_starts_with_codes_step __k) := by
  unfold __kayo_fn_starts_with_codes_fuel
  rw [starts_with_codes_raw_succ]
  cases KayoProg.run (__kayo_body_starts_with_codes s t) (runFuel kayo_starts_with_codes_step __k) <;> rfl

theorem starts_with_codes_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) :
    runFuel kayo_starts_with_codes_step __k (.call_starts_with_codes s t) = tagOutcome kayo_starts_with_codesOut.ret_starts_with_codes (__kayo_fn_starts_with_codes_fuel __k s t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [starts_with_codes_raw_succ, starts_with_codes_succ]

theorem starts_with_codes_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (__out : kayo_starts_with_codesOut)
    (__h : runFuel kayo_starts_with_codes_step __k (.call_starts_with_codes s t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_starts_with_codes __v ∧ __kayo_fn_starts_with_codes_fuel __k s t = .ok __v := by
  rw [starts_with_codes_dispatch] at __h
  cases __r : __kayo_fn_starts_with_codes_fuel __k s t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem starts_with_codes_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) :
    KayoProg.eval (__kayo_req_starts_with_codes (ε := ε) s t) (runFuel kayo_starts_with_codes_step __k) =
      match __kayo_fn_starts_with_codes_fuel __k s t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_starts_with_codes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, starts_with_codes_dispatch]
  cases __kayo_fn_starts_with_codes_fuel __k s t <;> rfl

theorem starts_with_codes_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) :
    KayoProg.run (__kayo_req_starts_with_codes (ε := Empty) s t) (runFuel kayo_starts_with_codes_step __k) = __kayo_fn_starts_with_codes_fuel __k s t := by
  unfold KayoProg.run
  rw [starts_with_codes_request_eval]
  cases __kayo_fn_starts_with_codes_fuel __k s t <;> rfl


end KayoSpec

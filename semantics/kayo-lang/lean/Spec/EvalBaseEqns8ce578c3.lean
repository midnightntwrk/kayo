module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem scan_digits_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel 0 s idx len = .timeout := rfl

theorem scan_digits_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step (__k + 1) (.call_scan_digits_end s idx len) =
      tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) kayo_scan_digits_endOut.ret_scan_digits_end

theorem scan_digits_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) := by
  unfold __kayo_fn_scan_digits_end_fuel
  rw [scan_digits_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) <;> rfl

theorem scan_digits_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (__kayo_fn_scan_digits_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_digits_end_raw_succ, scan_digits_end_succ]

theorem scan_digits_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_digits_endOut)
    (__h : runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_digits_end __v ∧ __kayo_fn_scan_digits_end_fuel __k s idx len = .ok __v := by
  rw [scan_digits_end_dispatch] at __h
  cases __r : __kayo_fn_scan_digits_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_digits_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_digits_end (ε := ε) s idx len) (runFuel kayo_scan_digits_end_step __k) =
      match __kayo_fn_scan_digits_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_digits_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_digits_end_dispatch]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl

theorem scan_digits_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_digits_end (ε := Empty) s idx len) (runFuel kayo_scan_digits_end_step __k) = __kayo_fn_scan_digits_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_digits_end_request_eval]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl


theorem parse_dec_str_loop_zero (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel 0 s idx len radix acc saw_digit = .timeout := rfl

theorem parse_dec_str_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step (__k + 1) (.call_parse_dec_str_loop s idx len radix acc saw_digit) =
      tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop

theorem parse_dec_str_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel (__k + 1) s idx len radix acc saw_digit = KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) := by
  unfold __kayo_fn_parse_dec_str_loop_fuel
  rw [parse_dec_str_loop_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) <;> rfl

theorem parse_dec_str_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (__kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_str_loop_raw_succ, parse_dec_str_loop_succ]

theorem parse_dec_str_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) (__out : kayo_parse_dec_str_loopOut)
    (__h : runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_parse_dec_str_loop __v ∧ __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit = .ok __v := by
  rw [parse_dec_str_loop_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_str_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.eval (__kayo_req_parse_dec_str_loop (ε := ε) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) =
      match __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_str_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_str_loop_dispatch]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl

theorem parse_dec_str_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.run (__kayo_req_parse_dec_str_loop (ε := Empty) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) = __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit := by
  unfold KayoProg.run
  rw [parse_dec_str_loop_request_eval]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl


theorem re_parse_class_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    __kayo_fn_re_parse_class_loop_fuel 0 pat idx len first neg acc has_non_ascii mb_atoms neg_mb = .timeout := rfl

theorem re_parse_class_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    runFuel kayo_re_parse_class_loop_step (__k + 1) (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) =
      tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) kayo_re_parse_class_loopOut.ret_re_parse_class_loop

theorem re_parse_class_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    __kayo_fn_re_parse_class_loop_fuel (__k + 1) pat idx len first neg acc has_non_ascii mb_atoms neg_mb = KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) := by
  unfold __kayo_fn_re_parse_class_loop_fuel
  rw [re_parse_class_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) <;> rfl

theorem re_parse_class_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) = tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (__kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_class_loop_raw_succ, re_parse_class_loop_succ]

theorem re_parse_class_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) (__out : kayo_re_parse_class_loopOut)
    (__h : runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) = .ok __out) :
    ∃ __v : (Option ((List (UInt8 × UInt8)) × (Bool × ((List Re) × ((List (List UInt8)) × UInt64))))), __out = .ret_re_parse_class_loop __v ∧ __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb = .ok __v := by
  rw [re_parse_class_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_class_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    KayoProg.eval (__kayo_req_re_parse_class_loop (ε := ε) pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) =
      match __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_class_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_class_loop_dispatch]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rfl

theorem re_parse_class_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    KayoProg.run (__kayo_req_re_parse_class_loop (ε := Empty) pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) = __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb := by
  unfold KayoProg.run
  rw [re_parse_class_loop_request_eval]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rfl


end KayoSpec

module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem check_all_ident_chars_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel 0 s idx len = .timeout := rfl

theorem check_all_ident_chars_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step (__k + 1) (.call_check_all_ident_chars s idx len) =
      tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) kayo_check_all_ident_charsOut.ret_check_all_ident_chars

theorem check_all_ident_chars_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) := by
  unfold __kayo_fn_check_all_ident_chars_fuel
  rw [check_all_ident_chars_raw_succ]
  cases KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) <;> rfl

theorem check_all_ident_chars_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (__kayo_fn_check_all_ident_chars_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_all_ident_chars_raw_succ, check_all_ident_chars_succ]

theorem check_all_ident_chars_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_check_all_ident_charsOut)
    (__h : runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_check_all_ident_chars __v ∧ __kayo_fn_check_all_ident_chars_fuel __k s idx len = .ok __v := by
  rw [check_all_ident_chars_dispatch] at __h
  cases __r : __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_all_ident_chars_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_check_all_ident_chars (ε := ε) s idx len) (runFuel kayo_check_all_ident_chars_step __k) =
      match __kayo_fn_check_all_ident_chars_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_all_ident_chars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_all_ident_chars_dispatch]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl

theorem check_all_ident_chars_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_check_all_ident_chars (ε := Empty) s idx len) (runFuel kayo_check_all_ident_chars_step __k) = __kayo_fn_check_all_ident_chars_fuel __k s idx len := by
  unfold KayoProg.run
  rw [check_all_ident_chars_request_eval]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl


theorem fw_popcnt_zero (a : Int) :
    __kayo_fn_fw_popcnt_fuel 0 a = .timeout := rfl

theorem fw_popcnt_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step (__k + 1) (.call_fw_popcnt a) =
      tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) kayo_fw_popcntOut.ret_fw_popcnt

theorem fw_popcnt_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_popcnt_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) := by
  unfold __kayo_fn_fw_popcnt_fuel
  rw [fw_popcnt_raw_succ]
  cases KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) <;> rfl

theorem fw_popcnt_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (__kayo_fn_fw_popcnt_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_popcnt_raw_succ, fw_popcnt_succ]

theorem fw_popcnt_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_popcntOut)
    (__h : runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_popcnt __v ∧ __kayo_fn_fw_popcnt_fuel __k a = .ok __v := by
  rw [fw_popcnt_dispatch] at __h
  cases __r : __kayo_fn_fw_popcnt_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_popcnt_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_popcnt (ε := ε) a) (runFuel kayo_fw_popcnt_step __k) =
      match __kayo_fn_fw_popcnt_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_popcnt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_popcnt_dispatch]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl

theorem fw_popcnt_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_popcnt (ε := Empty) a) (runFuel kayo_fw_popcnt_step __k) = __kayo_fn_fw_popcnt_fuel __k a := by
  unfold KayoProg.run
  rw [fw_popcnt_request_eval]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl


theorem scan_hex_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_hex_end_fuel 0 s idx len = .timeout := rfl

theorem scan_hex_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_hex_end_step (__k + 1) (.call_scan_hex_end s idx len) =
      tagOutcome kayo_scan_hex_endOut.ret_scan_hex_end (KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) kayo_scan_hex_endOut.ret_scan_hex_end

theorem scan_hex_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_hex_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) := by
  unfold __kayo_fn_scan_hex_end_fuel
  rw [scan_hex_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) <;> rfl

theorem scan_hex_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_hex_end_step __k (.call_scan_hex_end s idx len) = tagOutcome kayo_scan_hex_endOut.ret_scan_hex_end (__kayo_fn_scan_hex_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_hex_end_raw_succ, scan_hex_end_succ]

theorem scan_hex_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_hex_endOut)
    (__h : runFuel kayo_scan_hex_end_step __k (.call_scan_hex_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_hex_end __v ∧ __kayo_fn_scan_hex_end_fuel __k s idx len = .ok __v := by
  rw [scan_hex_end_dispatch] at __h
  cases __r : __kayo_fn_scan_hex_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_hex_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_hex_end (ε := ε) s idx len) (runFuel kayo_scan_hex_end_step __k) =
      match __kayo_fn_scan_hex_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_hex_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_hex_end_dispatch]
  cases __kayo_fn_scan_hex_end_fuel __k s idx len <;> rfl

theorem scan_hex_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_hex_end (ε := Empty) s idx len) (runFuel kayo_scan_hex_end_step __k) = __kayo_fn_scan_hex_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_hex_end_request_eval]
  cases __kayo_fn_scan_hex_end_fuel __k s idx len <;> rfl


theorem scan_str_lit_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_str_lit_end_fuel 0 s idx len = .timeout := rfl

theorem scan_str_lit_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_str_lit_end_step (__k + 1) (.call_scan_str_lit_end s idx len) =
      tagOutcome kayo_scan_str_lit_endOut.ret_scan_str_lit_end (KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) kayo_scan_str_lit_endOut.ret_scan_str_lit_end

theorem scan_str_lit_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_str_lit_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) := by
  unfold __kayo_fn_scan_str_lit_end_fuel
  rw [scan_str_lit_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) <;> rfl

theorem scan_str_lit_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_str_lit_end_step __k (.call_scan_str_lit_end s idx len) = tagOutcome kayo_scan_str_lit_endOut.ret_scan_str_lit_end (__kayo_fn_scan_str_lit_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_str_lit_end_raw_succ, scan_str_lit_end_succ]

theorem scan_str_lit_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_str_lit_endOut)
    (__h : runFuel kayo_scan_str_lit_end_step __k (.call_scan_str_lit_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_str_lit_end __v ∧ __kayo_fn_scan_str_lit_end_fuel __k s idx len = .ok __v := by
  rw [scan_str_lit_end_dispatch] at __h
  cases __r : __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_str_lit_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_str_lit_end (ε := ε) s idx len) (runFuel kayo_scan_str_lit_end_step __k) =
      match __kayo_fn_scan_str_lit_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_str_lit_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_str_lit_end_dispatch]
  cases __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rfl

theorem scan_str_lit_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_str_lit_end (ε := Empty) s idx len) (runFuel kayo_scan_str_lit_end_step __k) = __kayo_fn_scan_str_lit_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_str_lit_end_request_eval]
  cases __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rfl


end KayoSpec

module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem mangle_name_from_zero (x : String) (start : UInt64) (pos : UInt64) :
    __kayo_fn_mangle_name_from_fuel 0 x start pos = .timeout := rfl

theorem mangle_name_from_raw_succ (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    runFuel kayo_mangle_name_from_step (__k + 1) (.call_mangle_name_from x start pos) =
      tagOutcome kayo_mangle_name_fromOut.ret_mangle_name_from (KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) kayo_mangle_name_fromOut.ret_mangle_name_from

theorem mangle_name_from_succ (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    __kayo_fn_mangle_name_from_fuel (__k + 1) x start pos = KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) := by
  unfold __kayo_fn_mangle_name_from_fuel
  rw [mangle_name_from_raw_succ]
  cases KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) <;> rfl

theorem mangle_name_from_dispatch (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    runFuel kayo_mangle_name_from_step __k (.call_mangle_name_from x start pos) = tagOutcome kayo_mangle_name_fromOut.ret_mangle_name_from (__kayo_fn_mangle_name_from_fuel __k x start pos) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mangle_name_from_raw_succ, mangle_name_from_succ]

theorem mangle_name_from_return_tag (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) (__out : kayo_mangle_name_fromOut)
    (__h : runFuel kayo_mangle_name_from_step __k (.call_mangle_name_from x start pos) = .ok __out) :
    ∃ __v : String, __out = .ret_mangle_name_from __v ∧ __kayo_fn_mangle_name_from_fuel __k x start pos = .ok __v := by
  rw [mangle_name_from_dispatch] at __h
  cases __r : __kayo_fn_mangle_name_from_fuel __k x start pos <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mangle_name_from_request_eval {ε : Type} (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    KayoProg.eval (__kayo_req_mangle_name_from (ε := ε) x start pos) (runFuel kayo_mangle_name_from_step __k) =
      match __kayo_fn_mangle_name_from_fuel __k x start pos with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mangle_name_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mangle_name_from_dispatch]
  cases __kayo_fn_mangle_name_from_fuel __k x start pos <;> rfl

theorem mangle_name_from_request_run (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    KayoProg.run (__kayo_req_mangle_name_from (ε := Empty) x start pos) (runFuel kayo_mangle_name_from_step __k) = __kayo_fn_mangle_name_from_fuel __k x start pos := by
  unfold KayoProg.run
  rw [mangle_name_from_request_eval]
  cases __kayo_fn_mangle_name_from_fuel __k x start pos <;> rfl


theorem fw_bit_len_zero (a : Int) :
    __kayo_fn_fw_bit_len_fuel 0 a = .timeout := rfl

theorem fw_bit_len_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step (__k + 1) (.call_fw_bit_len a) =
      tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) kayo_fw_bit_lenOut.ret_fw_bit_len

theorem fw_bit_len_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_bit_len_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) := by
  unfold __kayo_fn_fw_bit_len_fuel
  rw [fw_bit_len_raw_succ]
  cases KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) <;> rfl

theorem fw_bit_len_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (__kayo_fn_fw_bit_len_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_bit_len_raw_succ, fw_bit_len_succ]

theorem fw_bit_len_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_bit_lenOut)
    (__h : runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_bit_len __v ∧ __kayo_fn_fw_bit_len_fuel __k a = .ok __v := by
  rw [fw_bit_len_dispatch] at __h
  cases __r : __kayo_fn_fw_bit_len_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_bit_len_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_bit_len (ε := ε) a) (runFuel kayo_fw_bit_len_step __k) =
      match __kayo_fn_fw_bit_len_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_bit_len KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_bit_len_dispatch]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl

theorem fw_bit_len_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_bit_len (ε := Empty) a) (runFuel kayo_fw_bit_len_step __k) = __kayo_fn_fw_bit_len_fuel __k a := by
  unfold KayoProg.run
  rw [fw_bit_len_request_eval]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl


end KayoSpec

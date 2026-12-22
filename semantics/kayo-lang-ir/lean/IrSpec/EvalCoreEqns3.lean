module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem hex_fixed_zero (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_fuel 0 n digits = .timeout := rfl

theorem hex_fixed_raw_succ (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_step (__k + 1) (.call_hex_fixed n digits) =
      tagOutcome kayo_hex_fixedOut.ret_hex_fixed (KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) kayo_hex_fixedOut.ret_hex_fixed

theorem hex_fixed_succ (__k : Nat) (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_fuel (__k + 1) n digits = KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) := by
  unfold __kayo_fn_hex_fixed_fuel
  rw [hex_fixed_raw_succ]
  cases KayoProg.run (__kayo_body_hex_fixed n digits) (runFuel kayo_hex_fixed_step __k) <;> rfl

theorem hex_fixed_dispatch (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_step __k (.call_hex_fixed n digits) = tagOutcome kayo_hex_fixedOut.ret_hex_fixed (__kayo_fn_hex_fixed_fuel __k n digits) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hex_fixed_raw_succ, hex_fixed_succ]

theorem hex_fixed_return_tag (__k : Nat) (n : Int) (digits : Int) (__out : kayo_hex_fixedOut)
    (__h : runFuel kayo_hex_fixed_step __k (.call_hex_fixed n digits) = .ok __out) :
    ∃ __v : String, __out = .ret_hex_fixed __v ∧ __kayo_fn_hex_fixed_fuel __k n digits = .ok __v := by
  rw [hex_fixed_dispatch] at __h
  cases __r : __kayo_fn_hex_fixed_fuel __k n digits <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hex_fixed_request_eval {ε : Type} (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.eval (__kayo_req_hex_fixed (ε := ε) n digits) (runFuel kayo_hex_fixed_step __k) =
      match __kayo_fn_hex_fixed_fuel __k n digits with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hex_fixed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hex_fixed_dispatch]
  cases __kayo_fn_hex_fixed_fuel __k n digits <;> rfl

theorem hex_fixed_request_run (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.run (__kayo_req_hex_fixed (ε := Empty) n digits) (runFuel kayo_hex_fixed_step __k) = __kayo_fn_hex_fixed_fuel __k n digits := by
  unfold KayoProg.run
  rw [hex_fixed_request_eval]
  cases __kayo_fn_hex_fixed_fuel __k n digits <;> rfl


theorem escape_zero (s : String) (start : UInt64) (i : UInt64) :
    __kayo_fn_escape_fuel 0 s start i = .timeout := rfl

theorem escape_raw_succ (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    runFuel kayo_escape_step (__k + 1) (.call_escape s start i) =
      tagOutcome kayo_escapeOut.ret_escape (KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) kayo_escapeOut.ret_escape

theorem escape_succ (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    __kayo_fn_escape_fuel (__k + 1) s start i = KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) := by
  unfold __kayo_fn_escape_fuel
  rw [escape_raw_succ]
  cases KayoProg.run (__kayo_body_escape s start i) (runFuel kayo_escape_step __k) <;> rfl

theorem escape_dispatch (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    runFuel kayo_escape_step __k (.call_escape s start i) = tagOutcome kayo_escapeOut.ret_escape (__kayo_fn_escape_fuel __k s start i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [escape_raw_succ, escape_succ]

theorem escape_return_tag (__k : Nat) (s : String) (start : UInt64) (i : UInt64) (__out : kayo_escapeOut)
    (__h : runFuel kayo_escape_step __k (.call_escape s start i) = .ok __out) :
    ∃ __v : String, __out = .ret_escape __v ∧ __kayo_fn_escape_fuel __k s start i = .ok __v := by
  rw [escape_dispatch] at __h
  cases __r : __kayo_fn_escape_fuel __k s start i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem escape_request_eval {ε : Type} (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    KayoProg.eval (__kayo_req_escape (ε := ε) s start i) (runFuel kayo_escape_step __k) =
      match __kayo_fn_escape_fuel __k s start i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_escape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, escape_dispatch]
  cases __kayo_fn_escape_fuel __k s start i <;> rfl

theorem escape_request_run (__k : Nat) (s : String) (start : UInt64) (i : UInt64) :
    KayoProg.run (__kayo_req_escape (ε := Empty) s start i) (runFuel kayo_escape_step __k) = __kayo_fn_escape_fuel __k s start i := by
  unfold KayoProg.run
  rw [escape_request_eval]
  cases __kayo_fn_escape_fuel __k s start i <;> rfl


theorem fw_pow2_zero (k : Int) :
    __kayo_fn_fw_pow2_fuel 0 k = .timeout := rfl

theorem fw_pow2_raw_succ (__k : Nat) (k : Int) :
    runFuel kayo_fw_pow2_step (__k + 1) (.call_fw_pow2 k) =
      tagOutcome kayo_fw_pow2Out.ret_fw_pow2 (KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) kayo_fw_pow2Out.ret_fw_pow2

theorem fw_pow2_succ (__k : Nat) (k : Int) :
    __kayo_fn_fw_pow2_fuel (__k + 1) k = KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) := by
  unfold __kayo_fn_fw_pow2_fuel
  rw [fw_pow2_raw_succ]
  cases KayoProg.run (__kayo_body_fw_pow2 k) (runFuel kayo_fw_pow2_step __k) <;> rfl

theorem fw_pow2_dispatch (__k : Nat) (k : Int) :
    runFuel kayo_fw_pow2_step __k (.call_fw_pow2 k) = tagOutcome kayo_fw_pow2Out.ret_fw_pow2 (__kayo_fn_fw_pow2_fuel __k k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_pow2_raw_succ, fw_pow2_succ]

theorem fw_pow2_return_tag (__k : Nat) (k : Int) (__out : kayo_fw_pow2Out)
    (__h : runFuel kayo_fw_pow2_step __k (.call_fw_pow2 k) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_pow2 __v ∧ __kayo_fn_fw_pow2_fuel __k k = .ok __v := by
  rw [fw_pow2_dispatch] at __h
  cases __r : __kayo_fn_fw_pow2_fuel __k k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_pow2_request_eval {ε : Type} (__k : Nat) (k : Int) :
    KayoProg.eval (__kayo_req_fw_pow2 (ε := ε) k) (runFuel kayo_fw_pow2_step __k) =
      match __kayo_fn_fw_pow2_fuel __k k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_pow2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_pow2_dispatch]
  cases __kayo_fn_fw_pow2_fuel __k k <;> rfl

theorem fw_pow2_request_run (__k : Nat) (k : Int) :
    KayoProg.run (__kayo_req_fw_pow2 (ε := Empty) k) (runFuel kayo_fw_pow2_step __k) = __kayo_fn_fw_pow2_fuel __k k := by
  unfold KayoProg.run
  rw [fw_pow2_request_eval]
  cases __kayo_fn_fw_pow2_fuel __k k <;> rfl


end KayoSpec.IrSpec

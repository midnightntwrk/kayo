module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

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


theorem render_bytes_zero (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel 0 bs i = .timeout := rfl

theorem render_bytes_raw_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step (__k + 1) (.call_render_bytes bs i) =
      tagOutcome kayo_render_bytesOut.ret_render_bytes (KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) kayo_render_bytesOut.ret_render_bytes

theorem render_bytes_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel (__k + 1) bs i = KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) := by
  unfold __kayo_fn_render_bytes_fuel
  rw [render_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) <;> rfl

theorem render_bytes_dispatch (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = tagOutcome kayo_render_bytesOut.ret_render_bytes (__kayo_fn_render_bytes_fuel __k bs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_bytes_raw_succ, render_bytes_succ]

theorem render_bytes_return_tag (__k : Nat) (bs : KayoBytes) (i : UInt64) (__out : kayo_render_bytesOut)
    (__h : runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = .ok __out) :
    ∃ __v : String, __out = .ret_render_bytes __v ∧ __kayo_fn_render_bytes_fuel __k bs i = .ok __v := by
  rw [render_bytes_dispatch] at __h
  cases __r : __kayo_fn_render_bytes_fuel __k bs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_bytes_request_eval {ε : Type} (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_render_bytes (ε := ε) bs i) (runFuel kayo_render_bytes_step __k) =
      match __kayo_fn_render_bytes_fuel __k bs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_bytes_dispatch]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl

theorem render_bytes_request_run (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_render_bytes (ε := Empty) bs i) (runFuel kayo_render_bytes_step __k) = __kayo_fn_render_bytes_fuel __k bs i := by
  unfold KayoProg.run
  rw [render_bytes_request_eval]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl


end KayoSpec.IrSpec

module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bit_len_pos_zero (n : Int) :
    __kayo_fn_bit_len_pos_fuel 0 n = .timeout := rfl

theorem bit_len_pos_raw_succ (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step (__k + 1) (.call_bit_len_pos n) =
      tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) kayo_bit_len_posOut.ret_bit_len_pos

theorem bit_len_pos_succ (__k : Nat) (n : Int) :
    __kayo_fn_bit_len_pos_fuel (__k + 1) n = KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) := by
  unfold __kayo_fn_bit_len_pos_fuel
  rw [bit_len_pos_raw_succ]
  cases KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) <;> rfl

theorem bit_len_pos_dispatch (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (__kayo_fn_bit_len_pos_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bit_len_pos_raw_succ, bit_len_pos_succ]

theorem bit_len_pos_return_tag (__k : Nat) (n : Int) (__out : kayo_bit_len_posOut)
    (__h : runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = .ok __out) :
    ∃ __v : Int, __out = .ret_bit_len_pos __v ∧ __kayo_fn_bit_len_pos_fuel __k n = .ok __v := by
  rw [bit_len_pos_dispatch] at __h
  cases __r : __kayo_fn_bit_len_pos_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bit_len_pos_request_eval {ε : Type} (__k : Nat) (n : Int) :
    KayoProg.eval (__kayo_req_bit_len_pos (ε := ε) n) (runFuel kayo_bit_len_pos_step __k) =
      match __kayo_fn_bit_len_pos_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bit_len_pos KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bit_len_pos_dispatch]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl

theorem bit_len_pos_request_run (__k : Nat) (n : Int) :
    KayoProg.run (__kayo_req_bit_len_pos (ε := Empty) n) (runFuel kayo_bit_len_pos_step __k) = __kayo_fn_bit_len_pos_fuel __k n := by
  unfold KayoProg.run
  rw [bit_len_pos_request_eval]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl


theorem width_hint_zero (e : KExpr) (scope : (KayoMap String WidthHint)) :
    __kayo_fn_width_hint_fuel 0 e scope = .timeout := rfl

theorem width_hint_raw_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    runFuel kayo_width_hint_step (__k + 1) (.call_width_hint e scope) =
      tagOutcome kayo_width_hintOut.ret_width_hint (KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) kayo_width_hintOut.ret_width_hint

theorem width_hint_succ (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    __kayo_fn_width_hint_fuel (__k + 1) e scope = KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) := by
  unfold __kayo_fn_width_hint_fuel
  rw [width_hint_raw_succ]
  cases KayoProg.run (__kayo_body_width_hint e scope) (runFuel kayo_width_hint_step __k) <;> rfl

theorem width_hint_dispatch (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    runFuel kayo_width_hint_step __k (.call_width_hint e scope) = tagOutcome kayo_width_hintOut.ret_width_hint (__kayo_fn_width_hint_fuel __k e scope) := by
  cases __k with
  | zero => rfl
  | succ k => rw [width_hint_raw_succ, width_hint_succ]

theorem width_hint_return_tag (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) (__out : kayo_width_hintOut)
    (__h : runFuel kayo_width_hint_step __k (.call_width_hint e scope) = .ok __out) :
    ∃ __v : WidthHint, __out = .ret_width_hint __v ∧ __kayo_fn_width_hint_fuel __k e scope = .ok __v := by
  rw [width_hint_dispatch] at __h
  cases __r : __kayo_fn_width_hint_fuel __k e scope <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem width_hint_request_eval {ε : Type} (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    KayoProg.eval (__kayo_req_width_hint (ε := ε) e scope) (runFuel kayo_width_hint_step __k) =
      match __kayo_fn_width_hint_fuel __k e scope with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_width_hint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, width_hint_dispatch]
  cases __kayo_fn_width_hint_fuel __k e scope <;> rfl

theorem width_hint_request_run (__k : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) :
    KayoProg.run (__kayo_req_width_hint (ε := Empty) e scope) (runFuel kayo_width_hint_step __k) = __kayo_fn_width_hint_fuel __k e scope := by
  unfold KayoProg.run
  rw [width_hint_request_eval]
  cases __kayo_fn_width_hint_fuel __k e scope <;> rfl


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


end KayoSpec

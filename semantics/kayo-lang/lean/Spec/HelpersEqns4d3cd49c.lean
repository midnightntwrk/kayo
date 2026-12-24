module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem format_bytes_dec_zero (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    __kayo_fn_format_bytes_dec_fuel 0 bs idx len acc = .timeout := rfl

theorem format_bytes_dec_raw_succ (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    runFuel kayo_format_bytes_dec_step (__k + 1) (.call_format_bytes_dec bs idx len acc) =
      tagOutcome kayo_format_bytes_decOut.ret_format_bytes_dec (KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) kayo_format_bytes_decOut.ret_format_bytes_dec

theorem format_bytes_dec_succ (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    __kayo_fn_format_bytes_dec_fuel (__k + 1) bs idx len acc = KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) := by
  unfold __kayo_fn_format_bytes_dec_fuel
  rw [format_bytes_dec_raw_succ]
  cases KayoProg.run (__kayo_body_format_bytes_dec bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) <;> rfl

theorem format_bytes_dec_dispatch (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    runFuel kayo_format_bytes_dec_step __k (.call_format_bytes_dec bs idx len acc) = tagOutcome kayo_format_bytes_decOut.ret_format_bytes_dec (__kayo_fn_format_bytes_dec_fuel __k bs idx len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_bytes_dec_raw_succ, format_bytes_dec_succ]

theorem format_bytes_dec_return_tag (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) (__out : kayo_format_bytes_decOut)
    (__h : runFuel kayo_format_bytes_dec_step __k (.call_format_bytes_dec bs idx len acc) = .ok __out) :
    ∃ __v : String, __out = .ret_format_bytes_dec __v ∧ __kayo_fn_format_bytes_dec_fuel __k bs idx len acc = .ok __v := by
  rw [format_bytes_dec_dispatch] at __h
  cases __r : __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_bytes_dec_request_eval {ε : Type} (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    KayoProg.eval (__kayo_req_format_bytes_dec (ε := ε) bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) =
      match __kayo_fn_format_bytes_dec_fuel __k bs idx len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_bytes_dec KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_bytes_dec_dispatch]
  cases __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rfl

theorem format_bytes_dec_request_run (__k : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) :
    KayoProg.run (__kayo_req_format_bytes_dec (ε := Empty) bs idx len acc) (runFuel kayo_format_bytes_dec_step __k) = __kayo_fn_format_bytes_dec_fuel __k bs idx len acc := by
  unfold KayoProg.run
  rw [format_bytes_dec_request_eval]
  cases __kayo_fn_format_bytes_dec_fuel __k bs idx len acc <;> rfl


theorem hex_fixed_lower_zero (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_lower_fuel 0 n digits = .timeout := rfl

theorem hex_fixed_lower_raw_succ (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_lower_step (__k + 1) (.call_hex_fixed_lower n digits) =
      tagOutcome kayo_hex_fixed_lowerOut.ret_hex_fixed_lower (KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) kayo_hex_fixed_lowerOut.ret_hex_fixed_lower

theorem hex_fixed_lower_succ (__k : Nat) (n : Int) (digits : Int) :
    __kayo_fn_hex_fixed_lower_fuel (__k + 1) n digits = KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) := by
  unfold __kayo_fn_hex_fixed_lower_fuel
  rw [hex_fixed_lower_raw_succ]
  cases KayoProg.run (__kayo_body_hex_fixed_lower n digits) (runFuel kayo_hex_fixed_lower_step __k) <;> rfl

theorem hex_fixed_lower_dispatch (__k : Nat) (n : Int) (digits : Int) :
    runFuel kayo_hex_fixed_lower_step __k (.call_hex_fixed_lower n digits) = tagOutcome kayo_hex_fixed_lowerOut.ret_hex_fixed_lower (__kayo_fn_hex_fixed_lower_fuel __k n digits) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hex_fixed_lower_raw_succ, hex_fixed_lower_succ]

theorem hex_fixed_lower_return_tag (__k : Nat) (n : Int) (digits : Int) (__out : kayo_hex_fixed_lowerOut)
    (__h : runFuel kayo_hex_fixed_lower_step __k (.call_hex_fixed_lower n digits) = .ok __out) :
    ∃ __v : String, __out = .ret_hex_fixed_lower __v ∧ __kayo_fn_hex_fixed_lower_fuel __k n digits = .ok __v := by
  rw [hex_fixed_lower_dispatch] at __h
  cases __r : __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hex_fixed_lower_request_eval {ε : Type} (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.eval (__kayo_req_hex_fixed_lower (ε := ε) n digits) (runFuel kayo_hex_fixed_lower_step __k) =
      match __kayo_fn_hex_fixed_lower_fuel __k n digits with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hex_fixed_lower KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hex_fixed_lower_dispatch]
  cases __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rfl

theorem hex_fixed_lower_request_run (__k : Nat) (n : Int) (digits : Int) :
    KayoProg.run (__kayo_req_hex_fixed_lower (ε := Empty) n digits) (runFuel kayo_hex_fixed_lower_step __k) = __kayo_fn_hex_fixed_lower_fuel __k n digits := by
  unfold KayoProg.run
  rw [hex_fixed_lower_request_eval]
  cases __kayo_fn_hex_fixed_lower_fuel __k n digits <;> rfl


end KayoSpec

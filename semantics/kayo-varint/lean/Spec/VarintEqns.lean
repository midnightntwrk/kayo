module
public import Spec.Varint

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem varint_encode_loop_zero (v : UInt64) (acc : (List UInt8)) :
    __kayo_fn_varint_encode_loop_fuel 0 v acc = .timeout := rfl

theorem varint_encode_loop_raw_succ (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_encode_loop_step (__k + 1) (.call_varint_encode_loop v acc) =
      tagOutcome kayo_varint_encode_loopOut.ret_varint_encode_loop (KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) kayo_varint_encode_loopOut.ret_varint_encode_loop

theorem varint_encode_loop_succ (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    __kayo_fn_varint_encode_loop_fuel (__k + 1) v acc = KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) := by
  unfold __kayo_fn_varint_encode_loop_fuel
  rw [varint_encode_loop_raw_succ]
  cases KayoProg.run (__kayo_body_varint_encode_loop v acc) (runFuel kayo_varint_encode_loop_step __k) <;> rfl

theorem varint_encode_loop_dispatch (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_encode_loop_step __k (.call_varint_encode_loop v acc) = tagOutcome kayo_varint_encode_loopOut.ret_varint_encode_loop (__kayo_fn_varint_encode_loop_fuel __k v acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varint_encode_loop_raw_succ, varint_encode_loop_succ]

theorem varint_encode_loop_return_tag (__k : Nat) (v : UInt64) (acc : (List UInt8)) (__out : kayo_varint_encode_loopOut)
    (__h : runFuel kayo_varint_encode_loop_step __k (.call_varint_encode_loop v acc) = .ok __out) :
    ∃ __v : (List UInt8), __out = .ret_varint_encode_loop __v ∧ __kayo_fn_varint_encode_loop_fuel __k v acc = .ok __v := by
  rw [varint_encode_loop_dispatch] at __h
  cases __r : __kayo_fn_varint_encode_loop_fuel __k v acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem varint_encode_loop_request_eval {ε : Type} (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    KayoProg.eval (__kayo_req_varint_encode_loop (ε := ε) v acc) (runFuel kayo_varint_encode_loop_step __k) =
      match __kayo_fn_varint_encode_loop_fuel __k v acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varint_encode_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varint_encode_loop_dispatch]
  cases __kayo_fn_varint_encode_loop_fuel __k v acc <;> rfl

theorem varint_encode_loop_request_run (__k : Nat) (v : UInt64) (acc : (List UInt8)) :
    KayoProg.run (__kayo_req_varint_encode_loop (ε := Empty) v acc) (runFuel kayo_varint_encode_loop_step __k) = __kayo_fn_varint_encode_loop_fuel __k v acc := by
  unfold KayoProg.run
  rw [varint_encode_loop_request_eval]
  cases __kayo_fn_varint_encode_loop_fuel __k v acc <;> rfl


theorem varint_parse_hex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    __kayo_fn_varint_parse_hex_loop_fuel 0 s idx len acc = .timeout := rfl

theorem varint_parse_hex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_parse_hex_loop_step (__k + 1) (.call_varint_parse_hex_loop s idx len acc) =
      tagOutcome kayo_varint_parse_hex_loopOut.ret_varint_parse_hex_loop (KayoProg.run (__kayo_body_varint_parse_hex_loop s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varint_parse_hex_loop s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k) kayo_varint_parse_hex_loopOut.ret_varint_parse_hex_loop

theorem varint_parse_hex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    __kayo_fn_varint_parse_hex_loop_fuel (__k + 1) s idx len acc = KayoProg.run (__kayo_body_varint_parse_hex_loop s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k) := by
  unfold __kayo_fn_varint_parse_hex_loop_fuel
  rw [varint_parse_hex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_varint_parse_hex_loop s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k) <;> rfl

theorem varint_parse_hex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    runFuel kayo_varint_parse_hex_loop_step __k (.call_varint_parse_hex_loop s idx len acc) = tagOutcome kayo_varint_parse_hex_loopOut.ret_varint_parse_hex_loop (__kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varint_parse_hex_loop_raw_succ, varint_parse_hex_loop_succ]

theorem varint_parse_hex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) (__out : kayo_varint_parse_hex_loopOut)
    (__h : runFuel kayo_varint_parse_hex_loop_step __k (.call_varint_parse_hex_loop s idx len acc) = .ok __out) :
    ∃ __v : (Except String (List UInt8)), __out = .ret_varint_parse_hex_loop __v ∧ __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc = .ok __v := by
  rw [varint_parse_hex_loop_dispatch] at __h
  cases __r : __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem varint_parse_hex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    KayoProg.eval (__kayo_req_varint_parse_hex_loop (ε := ε) s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k) =
      match __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varint_parse_hex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varint_parse_hex_loop_dispatch]
  cases __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc <;> rfl

theorem varint_parse_hex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : (List UInt8)) :
    KayoProg.run (__kayo_req_varint_parse_hex_loop (ε := Empty) s idx len acc) (runFuel kayo_varint_parse_hex_loop_step __k) = __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc := by
  unfold KayoProg.run
  rw [varint_parse_hex_loop_request_eval]
  cases __kayo_fn_varint_parse_hex_loop_fuel __k s idx len acc <;> rfl


theorem varint_parse_u64_loop_zero (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    __kayo_fn_varint_parse_u64_loop_fuel 0 s idx len acc = .timeout := rfl

theorem varint_parse_u64_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    runFuel kayo_varint_parse_u64_loop_step (__k + 1) (.call_varint_parse_u64_loop s idx len acc) =
      tagOutcome kayo_varint_parse_u64_loopOut.ret_varint_parse_u64_loop (KayoProg.run (__kayo_body_varint_parse_u64_loop s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varint_parse_u64_loop s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k) kayo_varint_parse_u64_loopOut.ret_varint_parse_u64_loop

theorem varint_parse_u64_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    __kayo_fn_varint_parse_u64_loop_fuel (__k + 1) s idx len acc = KayoProg.run (__kayo_body_varint_parse_u64_loop s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k) := by
  unfold __kayo_fn_varint_parse_u64_loop_fuel
  rw [varint_parse_u64_loop_raw_succ]
  cases KayoProg.run (__kayo_body_varint_parse_u64_loop s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k) <;> rfl

theorem varint_parse_u64_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    runFuel kayo_varint_parse_u64_loop_step __k (.call_varint_parse_u64_loop s idx len acc) = tagOutcome kayo_varint_parse_u64_loopOut.ret_varint_parse_u64_loop (__kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varint_parse_u64_loop_raw_succ, varint_parse_u64_loop_succ]

theorem varint_parse_u64_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (__out : kayo_varint_parse_u64_loopOut)
    (__h : runFuel kayo_varint_parse_u64_loop_step __k (.call_varint_parse_u64_loop s idx len acc) = .ok __out) :
    ∃ __v : (Except String UInt64), __out = .ret_varint_parse_u64_loop __v ∧ __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc = .ok __v := by
  rw [varint_parse_u64_loop_dispatch] at __h
  cases __r : __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem varint_parse_u64_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    KayoProg.eval (__kayo_req_varint_parse_u64_loop (ε := ε) s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k) =
      match __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varint_parse_u64_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varint_parse_u64_loop_dispatch]
  cases __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc <;> rfl

theorem varint_parse_u64_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : UInt64) :
    KayoProg.run (__kayo_req_varint_parse_u64_loop (ε := Empty) s idx len acc) (runFuel kayo_varint_parse_u64_loop_step __k) = __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc := by
  unfold KayoProg.run
  rw [varint_parse_u64_loop_request_eval]
  cases __kayo_fn_varint_parse_u64_loop_fuel __k s idx len acc <;> rfl


end KayoSpec

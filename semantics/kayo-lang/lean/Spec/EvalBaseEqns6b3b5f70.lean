module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem coerce_val_list_zero (ts : (List KType)) (vs : (List KVal)) :
    __kayo_fn_coerce_val_list_fuel 0 ts vs = .timeout := rfl

theorem coerce_val_list_raw_succ (__k : Nat) (ts : (List KType)) (vs : (List KVal)) :
    runFuel kayo_coerce_val_list_step (__k + 1) (.call_coerce_val_list ts vs) =
      tagOutcome kayo_coerce_val_listOut.ret_coerce_val_list (KayoProg.run (__kayo_body_coerce_val_list ts vs) (runFuel kayo_coerce_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coerce_val_list ts vs) (runFuel kayo_coerce_val_list_step __k) kayo_coerce_val_listOut.ret_coerce_val_list

theorem coerce_val_list_succ (__k : Nat) (ts : (List KType)) (vs : (List KVal)) :
    __kayo_fn_coerce_val_list_fuel (__k + 1) ts vs = KayoProg.run (__kayo_body_coerce_val_list ts vs) (runFuel kayo_coerce_val_list_step __k) := by
  unfold __kayo_fn_coerce_val_list_fuel
  rw [coerce_val_list_raw_succ]
  cases KayoProg.run (__kayo_body_coerce_val_list ts vs) (runFuel kayo_coerce_val_list_step __k) <;> rfl

theorem coerce_val_list_dispatch (__k : Nat) (ts : (List KType)) (vs : (List KVal)) :
    runFuel kayo_coerce_val_list_step __k (.call_coerce_val_list ts vs) = tagOutcome kayo_coerce_val_listOut.ret_coerce_val_list (__kayo_fn_coerce_val_list_fuel __k ts vs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coerce_val_list_raw_succ, coerce_val_list_succ]

theorem coerce_val_list_return_tag (__k : Nat) (ts : (List KType)) (vs : (List KVal)) (__out : kayo_coerce_val_listOut)
    (__h : runFuel kayo_coerce_val_list_step __k (.call_coerce_val_list ts vs) = .ok __out) :
    ∃ __v : (List KVal), __out = .ret_coerce_val_list __v ∧ __kayo_fn_coerce_val_list_fuel __k ts vs = .ok __v := by
  rw [coerce_val_list_dispatch] at __h
  cases __r : __kayo_fn_coerce_val_list_fuel __k ts vs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coerce_val_list_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (vs : (List KVal)) :
    KayoProg.eval (__kayo_req_coerce_val_list (ε := ε) ts vs) (runFuel kayo_coerce_val_list_step __k) =
      match __kayo_fn_coerce_val_list_fuel __k ts vs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coerce_val_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coerce_val_list_dispatch]
  cases __kayo_fn_coerce_val_list_fuel __k ts vs <;> rfl

theorem coerce_val_list_request_run (__k : Nat) (ts : (List KType)) (vs : (List KVal)) :
    KayoProg.run (__kayo_req_coerce_val_list (ε := Empty) ts vs) (runFuel kayo_coerce_val_list_step __k) = __kayo_fn_coerce_val_list_fuel __k ts vs := by
  unfold KayoProg.run
  rw [coerce_val_list_request_eval]
  cases __kayo_fn_coerce_val_list_fuel __k ts vs <;> rfl


theorem coerce_val_type_zero (ty : KType) (v : KVal) :
    __kayo_fn_coerce_val_type_fuel 0 ty v = .timeout := rfl

theorem coerce_val_type_raw_succ (__k : Nat) (ty : KType) (v : KVal) :
    runFuel kayo_coerce_val_list_step (__k + 1) (.call_coerce_val_type ty v) =
      tagOutcome kayo_coerce_val_listOut.ret_coerce_val_type (KayoProg.run (__kayo_body_coerce_val_type ty v) (runFuel kayo_coerce_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coerce_val_type ty v) (runFuel kayo_coerce_val_list_step __k) kayo_coerce_val_listOut.ret_coerce_val_type

theorem coerce_val_type_succ (__k : Nat) (ty : KType) (v : KVal) :
    __kayo_fn_coerce_val_type_fuel (__k + 1) ty v = KayoProg.run (__kayo_body_coerce_val_type ty v) (runFuel kayo_coerce_val_list_step __k) := by
  unfold __kayo_fn_coerce_val_type_fuel
  rw [coerce_val_type_raw_succ]
  cases KayoProg.run (__kayo_body_coerce_val_type ty v) (runFuel kayo_coerce_val_list_step __k) <;> rfl

theorem coerce_val_type_dispatch (__k : Nat) (ty : KType) (v : KVal) :
    runFuel kayo_coerce_val_list_step __k (.call_coerce_val_type ty v) = tagOutcome kayo_coerce_val_listOut.ret_coerce_val_type (__kayo_fn_coerce_val_type_fuel __k ty v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coerce_val_type_raw_succ, coerce_val_type_succ]

theorem coerce_val_type_return_tag (__k : Nat) (ty : KType) (v : KVal) (__out : kayo_coerce_val_listOut)
    (__h : runFuel kayo_coerce_val_list_step __k (.call_coerce_val_type ty v) = .ok __out) :
    ∃ __v : KVal, __out = .ret_coerce_val_type __v ∧ __kayo_fn_coerce_val_type_fuel __k ty v = .ok __v := by
  rw [coerce_val_type_dispatch] at __h
  cases __r : __kayo_fn_coerce_val_type_fuel __k ty v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coerce_val_type_request_eval {ε : Type} (__k : Nat) (ty : KType) (v : KVal) :
    KayoProg.eval (__kayo_req_coerce_val_type (ε := ε) ty v) (runFuel kayo_coerce_val_list_step __k) =
      match __kayo_fn_coerce_val_type_fuel __k ty v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coerce_val_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coerce_val_type_dispatch]
  cases __kayo_fn_coerce_val_type_fuel __k ty v <;> rfl

theorem coerce_val_type_request_run (__k : Nat) (ty : KType) (v : KVal) :
    KayoProg.run (__kayo_req_coerce_val_type (ε := Empty) ty v) (runFuel kayo_coerce_val_list_step __k) = __kayo_fn_coerce_val_type_fuel __k ty v := by
  unfold KayoProg.run
  rw [coerce_val_type_request_eval]
  cases __kayo_fn_coerce_val_type_fuel __k ty v <;> rfl


theorem scan_block_comment_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_block_comment_end_fuel 0 s idx len = .timeout := rfl

theorem scan_block_comment_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_block_comment_end_step (__k + 1) (.call_scan_block_comment_end s idx len) =
      tagOutcome kayo_scan_block_comment_endOut.ret_scan_block_comment_end (KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) kayo_scan_block_comment_endOut.ret_scan_block_comment_end

theorem scan_block_comment_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_block_comment_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) := by
  unfold __kayo_fn_scan_block_comment_end_fuel
  rw [scan_block_comment_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) <;> rfl

theorem scan_block_comment_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_block_comment_end_step __k (.call_scan_block_comment_end s idx len) = tagOutcome kayo_scan_block_comment_endOut.ret_scan_block_comment_end (__kayo_fn_scan_block_comment_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_block_comment_end_raw_succ, scan_block_comment_end_succ]

theorem scan_block_comment_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_block_comment_endOut)
    (__h : runFuel kayo_scan_block_comment_end_step __k (.call_scan_block_comment_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_block_comment_end __v ∧ __kayo_fn_scan_block_comment_end_fuel __k s idx len = .ok __v := by
  rw [scan_block_comment_end_dispatch] at __h
  cases __r : __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_block_comment_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_block_comment_end (ε := ε) s idx len) (runFuel kayo_scan_block_comment_end_step __k) =
      match __kayo_fn_scan_block_comment_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_block_comment_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_block_comment_end_dispatch]
  cases __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rfl

theorem scan_block_comment_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_block_comment_end (ε := Empty) s idx len) (runFuel kayo_scan_block_comment_end_step __k) = __kayo_fn_scan_block_comment_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_block_comment_end_request_eval]
  cases __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rfl


end KayoSpec

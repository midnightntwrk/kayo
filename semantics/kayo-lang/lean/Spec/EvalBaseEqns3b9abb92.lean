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

theorem pow2_int_zero (k : Int) :
    __kayo_fn_pow2_int_fuel 0 k = .timeout := rfl

theorem pow2_int_raw_succ (__k : Nat) (k : Int) :
    runFuel kayo_pow2_int_step (__k + 1) (.call_pow2_int k) =
      tagOutcome kayo_pow2_intOut.ret_pow2_int (KayoProg.run (__kayo_body_pow2_int k) (runFuel kayo_pow2_int_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pow2_int k) (runFuel kayo_pow2_int_step __k) kayo_pow2_intOut.ret_pow2_int

theorem pow2_int_succ (__k : Nat) (k : Int) :
    __kayo_fn_pow2_int_fuel (__k + 1) k = KayoProg.run (__kayo_body_pow2_int k) (runFuel kayo_pow2_int_step __k) := by
  unfold __kayo_fn_pow2_int_fuel
  rw [pow2_int_raw_succ]
  cases KayoProg.run (__kayo_body_pow2_int k) (runFuel kayo_pow2_int_step __k) <;> rfl

theorem pow2_int_dispatch (__k : Nat) (k : Int) :
    runFuel kayo_pow2_int_step __k (.call_pow2_int k) = tagOutcome kayo_pow2_intOut.ret_pow2_int (__kayo_fn_pow2_int_fuel __k k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pow2_int_raw_succ, pow2_int_succ]

theorem pow2_int_return_tag (__k : Nat) (k : Int) (__out : kayo_pow2_intOut)
    (__h : runFuel kayo_pow2_int_step __k (.call_pow2_int k) = .ok __out) :
    ∃ __v : Int, __out = .ret_pow2_int __v ∧ __kayo_fn_pow2_int_fuel __k k = .ok __v := by
  rw [pow2_int_dispatch] at __h
  cases __r : __kayo_fn_pow2_int_fuel __k k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pow2_int_request_eval {ε : Type} (__k : Nat) (k : Int) :
    KayoProg.eval (__kayo_req_pow2_int (ε := ε) k) (runFuel kayo_pow2_int_step __k) =
      match __kayo_fn_pow2_int_fuel __k k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pow2_int KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pow2_int_dispatch]
  cases __kayo_fn_pow2_int_fuel __k k <;> rfl

theorem pow2_int_request_run (__k : Nat) (k : Int) :
    KayoProg.run (__kayo_req_pow2_int (ε := Empty) k) (runFuel kayo_pow2_int_step __k) = __kayo_fn_pow2_int_fuel __k k := by
  unfold KayoProg.run
  rw [pow2_int_request_eval]
  cases __kayo_fn_pow2_int_fuel __k k <;> rfl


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


end KayoSpec

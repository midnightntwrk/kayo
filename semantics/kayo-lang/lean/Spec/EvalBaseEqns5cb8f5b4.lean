module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem val_lists_eq_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel 0 xs ys = .timeout := rfl

theorem val_lists_eq_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_val_lists_eq xs ys) =
      tagOutcome kayo_val_lists_eqOut.ret_val_lists_eq (KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_val_lists_eq

theorem val_lists_eq_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_val_lists_eq_fuel
  rw [val_lists_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem val_lists_eq_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_val_lists_eq_step __k (.call_val_lists_eq xs ys) = tagOutcome kayo_val_lists_eqOut.ret_val_lists_eq (__kayo_fn_val_lists_eq_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_lists_eq_raw_succ, val_lists_eq_succ]

theorem val_lists_eq_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_val_lists_eq xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_lists_eq __v ∧ __kayo_fn_val_lists_eq_fuel __k xs ys = .ok __v := by
  rw [val_lists_eq_dispatch] at __h
  cases __r : __kayo_fn_val_lists_eq_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_lists_eq_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_val_lists_eq (ε := ε) xs ys) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_val_lists_eq_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_lists_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_lists_eq_dispatch]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl

theorem val_lists_eq_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_val_lists_eq (ε := Empty) xs ys) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_val_lists_eq_fuel __k xs ys := by
  unfold KayoProg.run
  rw [val_lists_eq_request_eval]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl


theorem val_field_maps_eq_zero (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel 0 es other = .timeout := rfl

theorem val_field_maps_eq_raw_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_val_field_maps_eq es other) =
      tagOutcome kayo_val_lists_eqOut.ret_val_field_maps_eq (KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_val_field_maps_eq

theorem val_field_maps_eq_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel (__k + 1) es other = KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_val_field_maps_eq_fuel
  rw [val_field_maps_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem val_field_maps_eq_dispatch (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_val_lists_eq_step __k (.call_val_field_maps_eq es other) = tagOutcome kayo_val_lists_eqOut.ret_val_field_maps_eq (__kayo_fn_val_field_maps_eq_fuel __k es other) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_field_maps_eq_raw_succ, val_field_maps_eq_succ]

theorem val_field_maps_eq_return_tag (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_val_field_maps_eq es other) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_field_maps_eq __v ∧ __kayo_fn_val_field_maps_eq_fuel __k es other = .ok __v := by
  rw [val_field_maps_eq_dispatch] at __h
  cases __r : __kayo_fn_val_field_maps_eq_fuel __k es other <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_field_maps_eq_request_eval {ε : Type} (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_val_field_maps_eq (ε := ε) es other) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_val_field_maps_eq_fuel __k es other with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_field_maps_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_field_maps_eq_dispatch]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl

theorem val_field_maps_eq_request_run (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_val_field_maps_eq (ε := Empty) es other) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_val_field_maps_eq_fuel __k es other := by
  unfold KayoProg.run
  rw [val_field_maps_eq_request_eval]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl


theorem vals_eq_zero (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel 0 a b = .timeout := rfl

theorem vals_eq_raw_succ (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_vals_eq a b) =
      tagOutcome kayo_val_lists_eqOut.ret_vals_eq (KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_vals_eq

theorem vals_eq_succ (__k : Nat) (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel (__k + 1) a b = KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_vals_eq_fuel
  rw [vals_eq_raw_succ]
  cases KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem vals_eq_dispatch (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_val_lists_eq_step __k (.call_vals_eq a b) = tagOutcome kayo_val_lists_eqOut.ret_vals_eq (__kayo_fn_vals_eq_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [vals_eq_raw_succ, vals_eq_succ]

theorem vals_eq_return_tag (__k : Nat) (a : KVal) (b : KVal) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_vals_eq a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_vals_eq __v ∧ __kayo_fn_vals_eq_fuel __k a b = .ok __v := by
  rw [vals_eq_dispatch] at __h
  cases __r : __kayo_fn_vals_eq_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem vals_eq_request_eval {ε : Type} (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_vals_eq (ε := ε) a b) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_vals_eq_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_vals_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, vals_eq_dispatch]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl

theorem vals_eq_request_run (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_vals_eq (ε := Empty) a b) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_vals_eq_fuel __k a b := by
  unfold KayoProg.run
  rw [vals_eq_request_eval]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl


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

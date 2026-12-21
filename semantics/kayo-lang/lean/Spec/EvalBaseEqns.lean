module
public import Spec.EvalBase
public import Spec.HelpersEqns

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


theorem match_tuple_pat_zero (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_tuple_pat_fuel 0 ps val env = .timeout := rfl

theorem match_tuple_pat_raw_succ (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_tuple_pat ps val env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_tuple_pat (KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_tuple_pat

theorem match_tuple_pat_succ (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_tuple_pat_fuel (__k + 1) ps val env = KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_tuple_pat_fuel
  rw [match_tuple_pat_raw_succ]
  cases KayoProg.run (__kayo_body_match_tuple_pat ps val env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_tuple_pat_dispatch (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_tuple_pat ps val env) = tagOutcome kayo_match_tuple_patOut.ret_match_tuple_pat (__kayo_fn_match_tuple_pat_fuel __k ps val env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_tuple_pat_raw_succ, match_tuple_pat_succ]

theorem match_tuple_pat_return_tag (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_tuple_pat ps val env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_tuple_pat __v ∧ __kayo_fn_match_tuple_pat_fuel __k ps val env = .ok __v := by
  rw [match_tuple_pat_dispatch] at __h
  cases __r : __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_tuple_pat_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_tuple_pat (ε := ε) ps val env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_tuple_pat_fuel __k ps val env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_tuple_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_tuple_pat_dispatch]
  cases __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rfl

theorem match_tuple_pat_request_run (__k : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_tuple_pat (ε := Empty) ps val env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_tuple_pat_fuel __k ps val env := by
  unfold KayoProg.run
  rw [match_tuple_pat_request_eval]
  cases __kayo_fn_match_tuple_pat_fuel __k ps val env <;> rfl


theorem match_pat_list_zero (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_list_fuel 0 ps vs env = .timeout := rfl

theorem match_pat_list_raw_succ (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_pat_list ps vs env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_pat_list (KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_pat_list

theorem match_pat_list_succ (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_list_fuel (__k + 1) ps vs env = KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_pat_list_fuel
  rw [match_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_match_pat_list ps vs env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_pat_list_dispatch (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_pat_list ps vs env) = tagOutcome kayo_match_tuple_patOut.ret_match_pat_list (__kayo_fn_match_pat_list_fuel __k ps vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_pat_list_raw_succ, match_pat_list_succ]

theorem match_pat_list_return_tag (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_pat_list ps vs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_pat_list __v ∧ __kayo_fn_match_pat_list_fuel __k ps vs env = .ok __v := by
  rw [match_pat_list_dispatch] at __h
  cases __r : __kayo_fn_match_pat_list_fuel __k ps vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_pat_list_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_pat_list (ε := ε) ps vs env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_pat_list_fuel __k ps vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_pat_list_dispatch]
  cases __kayo_fn_match_pat_list_fuel __k ps vs env <;> rfl

theorem match_pat_list_request_run (__k : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_pat_list (ε := Empty) ps vs env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_pat_list_fuel __k ps vs env := by
  unfold KayoProg.run
  rw [match_pat_list_request_eval]
  cases __kayo_fn_match_pat_list_fuel __k ps vs env <;> rfl


theorem match_list_pat_elems_zero (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_list_pat_elems_fuel 0 es vs env = .timeout := rfl

theorem match_list_pat_elems_raw_succ (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_list_pat_elems es vs env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_list_pat_elems (KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_list_pat_elems

theorem match_list_pat_elems_succ (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_list_pat_elems_fuel (__k + 1) es vs env = KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_list_pat_elems_fuel
  rw [match_list_pat_elems_raw_succ]
  cases KayoProg.run (__kayo_body_match_list_pat_elems es vs env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_list_pat_elems_dispatch (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_list_pat_elems es vs env) = tagOutcome kayo_match_tuple_patOut.ret_match_list_pat_elems (__kayo_fn_match_list_pat_elems_fuel __k es vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_list_pat_elems_raw_succ, match_list_pat_elems_succ]

theorem match_list_pat_elems_return_tag (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_list_pat_elems es vs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_list_pat_elems __v ∧ __kayo_fn_match_list_pat_elems_fuel __k es vs env = .ok __v := by
  rw [match_list_pat_elems_dispatch] at __h
  cases __r : __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_list_pat_elems_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_list_pat_elems (ε := ε) es vs env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_list_pat_elems_fuel __k es vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_list_pat_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_list_pat_elems_dispatch]
  cases __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rfl

theorem match_list_pat_elems_request_run (__k : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_list_pat_elems (ε := Empty) es vs env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_list_pat_elems_fuel __k es vs env := by
  unfold KayoProg.run
  rw [match_list_pat_elems_request_eval]
  cases __kayo_fn_match_list_pat_elems_fuel __k es vs env <;> rfl


theorem match_field_pats_zero (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_field_pats_fuel 0 fps fs env = .timeout := rfl

theorem match_field_pats_raw_succ (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_field_pats fps fs env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_field_pats (KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_field_pats

theorem match_field_pats_succ (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    __kayo_fn_match_field_pats_fuel (__k + 1) fps fs env = KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_field_pats_fuel
  rw [match_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_match_field_pats fps fs env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_field_pats_dispatch (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_field_pats fps fs env) = tagOutcome kayo_match_tuple_patOut.ret_match_field_pats (__kayo_fn_match_field_pats_fuel __k fps fs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_field_pats_raw_succ, match_field_pats_succ]

theorem match_field_pats_return_tag (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_field_pats fps fs env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_field_pats __v ∧ __kayo_fn_match_field_pats_fuel __k fps fs env = .ok __v := by
  rw [match_field_pats_dispatch] at __h
  cases __r : __kayo_fn_match_field_pats_fuel __k fps fs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_field_pats_request_eval {ε : Type} (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_field_pats (ε := ε) fps fs env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_field_pats_fuel __k fps fs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_field_pats_dispatch]
  cases __kayo_fn_match_field_pats_fuel __k fps fs env <;> rfl

theorem match_field_pats_request_run (__k : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_field_pats (ε := Empty) fps fs env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_field_pats_fuel __k fps fs env := by
  unfold KayoProg.run
  rw [match_field_pats_request_eval]
  cases __kayo_fn_match_field_pats_fuel __k fps fs env <;> rfl


theorem match_bit_fields_zero (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    __kayo_fn_match_bit_fields_fuel 0 bs rem raw w env = .timeout := rfl

theorem match_bit_fields_raw_succ (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_bit_fields bs rem raw w env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_bit_fields (KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_bit_fields

theorem match_bit_fields_succ (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    __kayo_fn_match_bit_fields_fuel (__k + 1) bs rem raw w env = KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_bit_fields_fuel
  rw [match_bit_fields_raw_succ]
  cases KayoProg.run (__kayo_body_match_bit_fields bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_bit_fields_dispatch (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_bit_fields bs rem raw w env) = tagOutcome kayo_match_tuple_patOut.ret_match_bit_fields (__kayo_fn_match_bit_fields_fuel __k bs rem raw w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_bit_fields_raw_succ, match_bit_fields_succ]

theorem match_bit_fields_return_tag (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_bit_fields bs rem raw w env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_bit_fields __v ∧ __kayo_fn_match_bit_fields_fuel __k bs rem raw w env = .ok __v := by
  rw [match_bit_fields_dispatch] at __h
  cases __r : __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_bit_fields_request_eval {ε : Type} (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_bit_fields (ε := ε) bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_bit_fields_fuel __k bs rem raw w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_bit_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_bit_fields_dispatch]
  cases __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rfl

theorem match_bit_fields_request_run (__k : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_bit_fields (ε := Empty) bs rem raw w env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_bit_fields_fuel __k bs rem raw w env := by
  unfold KayoProg.run
  rw [match_bit_fields_request_eval]
  cases __kayo_fn_match_bit_fields_fuel __k bs rem raw w env <;> rfl


theorem match_pat_zero (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_fuel 0 pat val env = .timeout := rfl

theorem match_pat_raw_succ (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step (__k + 1) (.call_match_pat pat val env) =
      tagOutcome kayo_match_tuple_patOut.ret_match_pat (KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_tuple_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_pat pat val env) (runFuel kayo_match_tuple_pat_step __k) kayo_match_tuple_patOut.ret_match_pat

theorem match_pat_succ (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    __kayo_fn_match_pat_fuel (__k + 1) pat val env = KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_tuple_pat_step __k) := by
  unfold __kayo_fn_match_pat_fuel
  rw [match_pat_raw_succ]
  cases KayoProg.run (__kayo_body_match_pat pat val env) (runFuel kayo_match_tuple_pat_step __k) <;> rfl

theorem match_pat_dispatch (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    runFuel kayo_match_tuple_pat_step __k (.call_match_pat pat val env) = tagOutcome kayo_match_tuple_patOut.ret_match_pat (__kayo_fn_match_pat_fuel __k pat val env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_pat_raw_succ, match_pat_succ]

theorem match_pat_return_tag (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) (__out : kayo_match_tuple_patOut)
    (__h : runFuel kayo_match_tuple_pat_step __k (.call_match_pat pat val env) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_match_pat __v ∧ __kayo_fn_match_pat_fuel __k pat val env = .ok __v := by
  rw [match_pat_dispatch] at __h
  cases __r : __kayo_fn_match_pat_fuel __k pat val env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_match_pat (ε := ε) pat val env) (runFuel kayo_match_tuple_pat_step __k) =
      match __kayo_fn_match_pat_fuel __k pat val env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_pat_dispatch]
  cases __kayo_fn_match_pat_fuel __k pat val env <;> rfl

theorem match_pat_request_run (__k : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_match_pat (ε := Empty) pat val env) (runFuel kayo_match_tuple_pat_step __k) = __kayo_fn_match_pat_fuel __k pat val env := by
  unfold KayoProg.run
  rw [match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel __k pat val env <;> rfl


theorem instantiate_pat_list_zero (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel 0 ps env w = .timeout := rfl

theorem instantiate_pat_list_raw_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_pat_list ps env w) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat_list (KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_pat_list

theorem instantiate_pat_list_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel (__k + 1) ps env w = KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_pat_list_fuel
  rw [instantiate_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_pat_list_dispatch (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat_list ps env w) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat_list (__kayo_fn_instantiate_pat_list_fuel __k ps env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_list_raw_succ, instantiate_pat_list_succ]

theorem instantiate_pat_list_return_tag (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat_list ps env w) = .ok __out) :
    ∃ __v : (Option (List KVal)), __out = .ret_instantiate_pat_list __v ∧ __kayo_fn_instantiate_pat_list_fuel __k ps env w = .ok __v := by
  rw [instantiate_pat_list_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_list_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat_list (ε := ε) ps env w) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_pat_list_fuel __k ps env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_list_dispatch]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl

theorem instantiate_pat_list_request_run (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat_list (ε := Empty) ps env w) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_pat_list_fuel __k ps env w := by
  unfold KayoProg.run
  rw [instantiate_pat_list_request_eval]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl


theorem instantiate_field_pats_zero (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel 0 fps env w acc = .timeout := rfl

theorem instantiate_field_pats_raw_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_field_pats fps env w acc) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_field_pats (KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_field_pats

theorem instantiate_field_pats_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel (__k + 1) fps env w acc = KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_field_pats_fuel
  rw [instantiate_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_field_pats_dispatch (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_field_pats fps env w acc) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_field_pats (__kayo_fn_instantiate_field_pats_fuel __k fps env w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_field_pats_raw_succ, instantiate_field_pats_succ]

theorem instantiate_field_pats_return_tag (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_field_pats fps env w acc) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_instantiate_field_pats __v ∧ __kayo_fn_instantiate_field_pats_fuel __k fps env w acc = .ok __v := by
  rw [instantiate_field_pats_dispatch] at __h
  cases __r : __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_field_pats_request_eval {ε : Type} (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_instantiate_field_pats (ε := ε) fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_field_pats_fuel __k fps env w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_field_pats_dispatch]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl

theorem instantiate_field_pats_request_run (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_instantiate_field_pats (ε := Empty) fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_field_pats_fuel __k fps env w acc := by
  unfold KayoProg.run
  rw [instantiate_field_pats_request_eval]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl


theorem instantiate_pat_zero (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel 0 pat env w = .timeout := rfl

theorem instantiate_pat_raw_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_pat pat env w) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat (KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_pat

theorem instantiate_pat_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel (__k + 1) pat env w = KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_pat_fuel
  rw [instantiate_pat_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_pat_dispatch (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat pat env w) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat (__kayo_fn_instantiate_pat_fuel __k pat env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_raw_succ, instantiate_pat_succ]

theorem instantiate_pat_return_tag (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat pat env w) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_instantiate_pat __v ∧ __kayo_fn_instantiate_pat_fuel __k pat env w = .ok __v := by
  rw [instantiate_pat_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_fuel __k pat env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat (ε := ε) pat env w) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_pat_fuel __k pat env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_dispatch]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl

theorem instantiate_pat_request_run (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat (ε := Empty) pat env w) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_pat_fuel __k pat env w := by
  unfold KayoProg.run
  rw [instantiate_pat_request_eval]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl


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


theorem parse_dec_str_loop_zero (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel 0 s idx len radix acc saw_digit = .timeout := rfl

theorem parse_dec_str_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step (__k + 1) (.call_parse_dec_str_loop s idx len radix acc saw_digit) =
      tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop

theorem parse_dec_str_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel (__k + 1) s idx len radix acc saw_digit = KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) := by
  unfold __kayo_fn_parse_dec_str_loop_fuel
  rw [parse_dec_str_loop_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) <;> rfl

theorem parse_dec_str_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (__kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_str_loop_raw_succ, parse_dec_str_loop_succ]

theorem parse_dec_str_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) (__out : kayo_parse_dec_str_loopOut)
    (__h : runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_parse_dec_str_loop __v ∧ __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit = .ok __v := by
  rw [parse_dec_str_loop_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_str_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.eval (__kayo_req_parse_dec_str_loop (ε := ε) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) =
      match __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_str_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_str_loop_dispatch]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl

theorem parse_dec_str_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.run (__kayo_req_parse_dec_str_loop (ε := Empty) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) = __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit := by
  unfold KayoProg.run
  rw [parse_dec_str_loop_request_eval]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl


theorem re_repeat_exact_zero (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_exact_fuel 0 a n = .timeout := rfl

theorem re_repeat_exact_raw_succ (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_exact_step (__k + 1) (.call_re_repeat_exact a n) =
      tagOutcome kayo_re_repeat_exactOut.ret_re_repeat_exact (KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) kayo_re_repeat_exactOut.ret_re_repeat_exact

theorem re_repeat_exact_succ (__k : Nat) (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_exact_fuel (__k + 1) a n = KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) := by
  unfold __kayo_fn_re_repeat_exact_fuel
  rw [re_repeat_exact_raw_succ]
  cases KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) <;> rfl

theorem re_repeat_exact_dispatch (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_exact_step __k (.call_re_repeat_exact a n) = tagOutcome kayo_re_repeat_exactOut.ret_re_repeat_exact (__kayo_fn_re_repeat_exact_fuel __k a n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_repeat_exact_raw_succ, re_repeat_exact_succ]

theorem re_repeat_exact_return_tag (__k : Nat) (a : Re) (n : UInt64) (__out : kayo_re_repeat_exactOut)
    (__h : runFuel kayo_re_repeat_exact_step __k (.call_re_repeat_exact a n) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_repeat_exact __v ∧ __kayo_fn_re_repeat_exact_fuel __k a n = .ok __v := by
  rw [re_repeat_exact_dispatch] at __h
  cases __r : __kayo_fn_re_repeat_exact_fuel __k a n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_repeat_exact_request_eval {ε : Type} (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.eval (__kayo_req_re_repeat_exact (ε := ε) a n) (runFuel kayo_re_repeat_exact_step __k) =
      match __kayo_fn_re_repeat_exact_fuel __k a n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_repeat_exact KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_repeat_exact_dispatch]
  cases __kayo_fn_re_repeat_exact_fuel __k a n <;> rfl

theorem re_repeat_exact_request_run (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.run (__kayo_req_re_repeat_exact (ε := Empty) a n) (runFuel kayo_re_repeat_exact_step __k) = __kayo_fn_re_repeat_exact_fuel __k a n := by
  unfold KayoProg.run
  rw [re_repeat_exact_request_eval]
  cases __kayo_fn_re_repeat_exact_fuel __k a n <;> rfl


theorem re_repeat_opt_zero (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_opt_fuel 0 a n = .timeout := rfl

theorem re_repeat_opt_raw_succ (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_opt_step (__k + 1) (.call_re_repeat_opt a n) =
      tagOutcome kayo_re_repeat_optOut.ret_re_repeat_opt (KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) kayo_re_repeat_optOut.ret_re_repeat_opt

theorem re_repeat_opt_succ (__k : Nat) (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_opt_fuel (__k + 1) a n = KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) := by
  unfold __kayo_fn_re_repeat_opt_fuel
  rw [re_repeat_opt_raw_succ]
  cases KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) <;> rfl

theorem re_repeat_opt_dispatch (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_opt_step __k (.call_re_repeat_opt a n) = tagOutcome kayo_re_repeat_optOut.ret_re_repeat_opt (__kayo_fn_re_repeat_opt_fuel __k a n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_repeat_opt_raw_succ, re_repeat_opt_succ]

theorem re_repeat_opt_return_tag (__k : Nat) (a : Re) (n : UInt64) (__out : kayo_re_repeat_optOut)
    (__h : runFuel kayo_re_repeat_opt_step __k (.call_re_repeat_opt a n) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_repeat_opt __v ∧ __kayo_fn_re_repeat_opt_fuel __k a n = .ok __v := by
  rw [re_repeat_opt_dispatch] at __h
  cases __r : __kayo_fn_re_repeat_opt_fuel __k a n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_repeat_opt_request_eval {ε : Type} (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.eval (__kayo_req_re_repeat_opt (ε := ε) a n) (runFuel kayo_re_repeat_opt_step __k) =
      match __kayo_fn_re_repeat_opt_fuel __k a n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_repeat_opt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_repeat_opt_dispatch]
  cases __kayo_fn_re_repeat_opt_fuel __k a n <;> rfl

theorem re_repeat_opt_request_run (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.run (__kayo_req_re_repeat_opt (ε := Empty) a n) (runFuel kayo_re_repeat_opt_step __k) = __kayo_fn_re_repeat_opt_fuel __k a n := by
  unfold KayoProg.run
  rw [re_repeat_opt_request_eval]
  cases __kayo_fn_re_repeat_opt_fuel __k a n <;> rfl


theorem re_parse_u64_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    __kayo_fn_re_parse_u64_loop_fuel 0 pat idx len acc saw overflow = .timeout := rfl

theorem re_parse_u64_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    runFuel kayo_re_parse_u64_loop_step (__k + 1) (.call_re_parse_u64_loop pat idx len acc saw overflow) =
      tagOutcome kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop (KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop

theorem re_parse_u64_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    __kayo_fn_re_parse_u64_loop_fuel (__k + 1) pat idx len acc saw overflow = KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) := by
  unfold __kayo_fn_re_parse_u64_loop_fuel
  rw [re_parse_u64_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) <;> rfl

theorem re_parse_u64_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    runFuel kayo_re_parse_u64_loop_step __k (.call_re_parse_u64_loop pat idx len acc saw overflow) = tagOutcome kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop (__kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_u64_loop_raw_succ, re_parse_u64_loop_succ]

theorem re_parse_u64_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) (__out : kayo_re_parse_u64_loopOut)
    (__h : runFuel kayo_re_parse_u64_loop_step __k (.call_re_parse_u64_loop pat idx len acc saw overflow) = .ok __out) :
    ∃ __v : (Option (UInt64 × (Bool × UInt64))), __out = .ret_re_parse_u64_loop __v ∧ __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow = .ok __v := by
  rw [re_parse_u64_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_u64_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    KayoProg.eval (__kayo_req_re_parse_u64_loop (ε := ε) pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) =
      match __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_u64_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_u64_loop_dispatch]
  cases __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rfl

theorem re_parse_u64_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    KayoProg.run (__kayo_req_re_parse_u64_loop (ε := Empty) pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) = __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow := by
  unfold KayoProg.run
  rw [re_parse_u64_loop_request_eval]
  cases __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rfl


theorem re_parse_class_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    __kayo_fn_re_parse_class_loop_fuel 0 pat idx len first neg acc has_non_ascii mb_atoms = .timeout := rfl

theorem re_parse_class_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    runFuel kayo_re_parse_class_loop_step (__k + 1) (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) =
      tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k) kayo_re_parse_class_loopOut.ret_re_parse_class_loop

theorem re_parse_class_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    __kayo_fn_re_parse_class_loop_fuel (__k + 1) pat idx len first neg acc has_non_ascii mb_atoms = KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k) := by
  unfold __kayo_fn_re_parse_class_loop_fuel
  rw [re_parse_class_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k) <;> rfl

theorem re_parse_class_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) = tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (__kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_class_loop_raw_succ, re_parse_class_loop_succ]

theorem re_parse_class_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (__out : kayo_re_parse_class_loopOut)
    (__h : runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms) = .ok __out) :
    ∃ __v : (Option ((List (UInt8 × UInt8)) × (Bool × ((List Re) × UInt64)))), __out = .ret_re_parse_class_loop __v ∧ __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms = .ok __v := by
  rw [re_parse_class_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_class_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    KayoProg.eval (__kayo_req_re_parse_class_loop (ε := ε) pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k) =
      match __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_class_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_class_loop_dispatch]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms <;> rfl

theorem re_parse_class_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) :
    KayoProg.run (__kayo_req_re_parse_class_loop (ε := Empty) pat idx len first neg acc has_non_ascii mb_atoms) (runFuel kayo_re_parse_class_loop_step __k) = __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms := by
  unfold KayoProg.run
  rw [re_parse_class_loop_request_eval]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms <;> rfl


theorem re_parse_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    __kayo_fn_re_parse_loop_fuel 0 pat idx len alts «prefix» last quantified stack = .timeout := rfl

theorem re_parse_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    runFuel kayo_re_parse_loop_step (__k + 1) (.call_re_parse_loop pat idx len alts «prefix» last quantified stack) =
      tagOutcome kayo_re_parse_loopOut.ret_re_parse_loop (KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_loop pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k) kayo_re_parse_loopOut.ret_re_parse_loop

theorem re_parse_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    __kayo_fn_re_parse_loop_fuel (__k + 1) pat idx len alts «prefix» last quantified stack = KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k) := by
  unfold __kayo_fn_re_parse_loop_fuel
  rw [re_parse_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k) <;> rfl

theorem re_parse_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    runFuel kayo_re_parse_loop_step __k (.call_re_parse_loop pat idx len alts «prefix» last quantified stack) = tagOutcome kayo_re_parse_loopOut.ret_re_parse_loop (__kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_loop_raw_succ, re_parse_loop_succ]

theorem re_parse_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) (__out : kayo_re_parse_loopOut)
    (__h : runFuel kayo_re_parse_loop_step __k (.call_re_parse_loop pat idx len alts «prefix» last quantified stack) = .ok __out) :
    ∃ __v : (Option Re), __out = .ret_re_parse_loop __v ∧ __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack = .ok __v := by
  rw [re_parse_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    KayoProg.eval (__kayo_req_re_parse_loop (ε := ε) pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k) =
      match __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_loop_dispatch]
  cases __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack <;> rfl

theorem re_parse_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (quantified : Bool) (stack : (List ((List Re) × (Option Re)))) :
    KayoProg.run (__kayo_req_re_parse_loop (ε := Empty) pat idx len alts «prefix» last quantified stack) (runFuel kayo_re_parse_loop_step __k) = __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack := by
  unfold KayoProg.run
  rw [re_parse_loop_request_eval]
  cases __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last quantified stack <;> rfl


theorem re_step_bytes_zero (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_re_step_bytes_fuel 0 rs s idx len = .timeout := rfl

theorem re_step_bytes_raw_succ (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_re_step_bytes_step (__k + 1) (.call_re_step_bytes rs s idx len) =
      tagOutcome kayo_re_step_bytesOut.ret_re_step_bytes (KayoProg.run (__kayo_body_re_step_bytes rs s idx len) (runFuel kayo_re_step_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_step_bytes rs s idx len) (runFuel kayo_re_step_bytes_step __k) kayo_re_step_bytesOut.ret_re_step_bytes

theorem re_step_bytes_succ (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_re_step_bytes_fuel (__k + 1) rs s idx len = KayoProg.run (__kayo_body_re_step_bytes rs s idx len) (runFuel kayo_re_step_bytes_step __k) := by
  unfold __kayo_fn_re_step_bytes_fuel
  rw [re_step_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_re_step_bytes rs s idx len) (runFuel kayo_re_step_bytes_step __k) <;> rfl

theorem re_step_bytes_dispatch (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_re_step_bytes_step __k (.call_re_step_bytes rs s idx len) = tagOutcome kayo_re_step_bytesOut.ret_re_step_bytes (__kayo_fn_re_step_bytes_fuel __k rs s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_step_bytes_raw_succ, re_step_bytes_succ]

theorem re_step_bytes_return_tag (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_re_step_bytesOut)
    (__h : runFuel kayo_re_step_bytes_step __k (.call_re_step_bytes rs s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_re_step_bytes __v ∧ __kayo_fn_re_step_bytes_fuel __k rs s idx len = .ok __v := by
  rw [re_step_bytes_dispatch] at __h
  cases __r : __kayo_fn_re_step_bytes_fuel __k rs s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_step_bytes_request_eval {ε : Type} (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_re_step_bytes (ε := ε) rs s idx len) (runFuel kayo_re_step_bytes_step __k) =
      match __kayo_fn_re_step_bytes_fuel __k rs s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_step_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_step_bytes_dispatch]
  cases __kayo_fn_re_step_bytes_fuel __k rs s idx len <;> rfl

theorem re_step_bytes_request_run (__k : Nat) (rs : (List Re)) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_re_step_bytes (ε := Empty) rs s idx len) (runFuel kayo_re_step_bytes_step __k) = __kayo_fn_re_step_bytes_fuel __k rs s idx len := by
  unfold KayoProg.run
  rw [re_step_bytes_request_eval]
  cases __kayo_fn_re_step_bytes_fuel __k rs s idx len <;> rfl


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


theorem scan_digits_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel 0 s idx len = .timeout := rfl

theorem scan_digits_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step (__k + 1) (.call_scan_digits_end s idx len) =
      tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) kayo_scan_digits_endOut.ret_scan_digits_end

theorem scan_digits_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) := by
  unfold __kayo_fn_scan_digits_end_fuel
  rw [scan_digits_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) <;> rfl

theorem scan_digits_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (__kayo_fn_scan_digits_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_digits_end_raw_succ, scan_digits_end_succ]

theorem scan_digits_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_digits_endOut)
    (__h : runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_digits_end __v ∧ __kayo_fn_scan_digits_end_fuel __k s idx len = .ok __v := by
  rw [scan_digits_end_dispatch] at __h
  cases __r : __kayo_fn_scan_digits_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_digits_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_digits_end (ε := ε) s idx len) (runFuel kayo_scan_digits_end_step __k) =
      match __kayo_fn_scan_digits_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_digits_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_digits_end_dispatch]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl

theorem scan_digits_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_digits_end (ε := Empty) s idx len) (runFuel kayo_scan_digits_end_step __k) = __kayo_fn_scan_digits_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_digits_end_request_eval]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl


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


theorem scan_ident_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ident_end_fuel 0 s idx len = .timeout := rfl

theorem scan_ident_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ident_end_step (__k + 1) (.call_scan_ident_end s idx len) =
      tagOutcome kayo_scan_ident_endOut.ret_scan_ident_end (KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) kayo_scan_ident_endOut.ret_scan_ident_end

theorem scan_ident_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ident_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) := by
  unfold __kayo_fn_scan_ident_end_fuel
  rw [scan_ident_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) <;> rfl

theorem scan_ident_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ident_end_step __k (.call_scan_ident_end s idx len) = tagOutcome kayo_scan_ident_endOut.ret_scan_ident_end (__kayo_fn_scan_ident_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_ident_end_raw_succ, scan_ident_end_succ]

theorem scan_ident_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_ident_endOut)
    (__h : runFuel kayo_scan_ident_end_step __k (.call_scan_ident_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_ident_end __v ∧ __kayo_fn_scan_ident_end_fuel __k s idx len = .ok __v := by
  rw [scan_ident_end_dispatch] at __h
  cases __r : __kayo_fn_scan_ident_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_ident_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_ident_end (ε := ε) s idx len) (runFuel kayo_scan_ident_end_step __k) =
      match __kayo_fn_scan_ident_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_ident_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_ident_end_dispatch]
  cases __kayo_fn_scan_ident_end_fuel __k s idx len <;> rfl

theorem scan_ident_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_ident_end (ε := Empty) s idx len) (runFuel kayo_scan_ident_end_step __k) = __kayo_fn_scan_ident_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_ident_end_request_eval]
  cases __kayo_fn_scan_ident_end_fuel __k s idx len <;> rfl


theorem scan_line_comment_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_line_comment_end_fuel 0 s idx len = .timeout := rfl

theorem scan_line_comment_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_line_comment_end_step (__k + 1) (.call_scan_line_comment_end s idx len) =
      tagOutcome kayo_scan_line_comment_endOut.ret_scan_line_comment_end (KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) kayo_scan_line_comment_endOut.ret_scan_line_comment_end

theorem scan_line_comment_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_line_comment_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) := by
  unfold __kayo_fn_scan_line_comment_end_fuel
  rw [scan_line_comment_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) <;> rfl

theorem scan_line_comment_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_line_comment_end_step __k (.call_scan_line_comment_end s idx len) = tagOutcome kayo_scan_line_comment_endOut.ret_scan_line_comment_end (__kayo_fn_scan_line_comment_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_line_comment_end_raw_succ, scan_line_comment_end_succ]

theorem scan_line_comment_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_line_comment_endOut)
    (__h : runFuel kayo_scan_line_comment_end_step __k (.call_scan_line_comment_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_line_comment_end __v ∧ __kayo_fn_scan_line_comment_end_fuel __k s idx len = .ok __v := by
  rw [scan_line_comment_end_dispatch] at __h
  cases __r : __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_line_comment_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_line_comment_end (ε := ε) s idx len) (runFuel kayo_scan_line_comment_end_step __k) =
      match __kayo_fn_scan_line_comment_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_line_comment_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_line_comment_end_dispatch]
  cases __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rfl

theorem scan_line_comment_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_line_comment_end (ε := Empty) s idx len) (runFuel kayo_scan_line_comment_end_step __k) = __kayo_fn_scan_line_comment_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_line_comment_end_request_eval]
  cases __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rfl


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


theorem obj_lex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel 0 s idx len lits line_comments block_comments acc fuel = .timeout := rfl

theorem obj_lex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step (__k + 1) (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) =
      tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) kayo_obj_lex_loopOut.ret_obj_lex_loop

theorem obj_lex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel (__k + 1) s idx len lits line_comments block_comments acc fuel = KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) := by
  unfold __kayo_fn_obj_lex_loop_fuel
  rw [obj_lex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) <;> rfl

theorem obj_lex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (__kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_lex_loop_raw_succ, obj_lex_loop_succ]

theorem obj_lex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) (__out : kayo_obj_lex_loopOut)
    (__h : runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = .ok __out) :
    ∃ __v : (Option (List String)), __out = .ret_obj_lex_loop __v ∧ __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel = .ok __v := by
  rw [obj_lex_loop_dispatch] at __h
  cases __r : __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_lex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_obj_lex_loop (ε := ε) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) =
      match __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_lex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_lex_loop_dispatch]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl

theorem obj_lex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_obj_lex_loop (ε := Empty) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) = __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel := by
  unfold KayoProg.run
  rw [obj_lex_loop_request_eval]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl


theorem lr0_closure_loop_zero (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel 0 queue seen items rules fuel = .timeout := rfl

theorem lr0_closure_loop_raw_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step (__k + 1) (.call_lr0_closure_loop queue seen items rules fuel) =
      tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) kayo_lr0_closure_loopOut.ret_lr0_closure_loop

theorem lr0_closure_loop_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel (__k + 1) queue seen items rules fuel = KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) := by
  unfold __kayo_fn_lr0_closure_loop_fuel
  rw [lr0_closure_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) <;> rfl

theorem lr0_closure_loop_dispatch (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (__kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr0_closure_loop_raw_succ, lr0_closure_loop_succ]

theorem lr0_closure_loop_return_tag (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) (__out : kayo_lr0_closure_loopOut)
    (__h : runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = .ok __out) :
    ∃ __v : (Except String ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64)))), __out = .ret_lr0_closure_loop __v ∧ __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel = .ok __v := by
  rw [lr0_closure_loop_dispatch] at __h
  cases __r : __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr0_closure_loop_request_eval {ε : Type} (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr0_closure_loop (ε := ε) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) =
      match __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr0_closure_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr0_closure_loop_dispatch]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl

theorem lr0_closure_loop_request_run (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr0_closure_loop (ε := Empty) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) = __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel := by
  unfold KayoProg.run
  rw [lr0_closure_loop_request_eval]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl


theorem build_lr1_states_loop_zero (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel 0 cursor sts_in act goto_tbl rules follows tok_prec fuel = .timeout := rfl

theorem build_lr1_states_loop_raw_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step (__k + 1) (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) =
      tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop

theorem build_lr1_states_loop_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel (__k + 1) cursor sts_in act goto_tbl rules follows tok_prec fuel = KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) := by
  unfold __kayo_fn_build_lr1_states_loop_fuel
  rw [build_lr1_states_loop_raw_succ]
  cases KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) <;> rfl

theorem build_lr1_states_loop_dispatch (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) = tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (__kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [build_lr1_states_loop_raw_succ, build_lr1_states_loop_succ]

theorem build_lr1_states_loop_return_tag (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) (__out : kayo_build_lr1_states_loopOut)
    (__h : runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) = .ok __out) :
    ∃ __v : (Except String LrTable), __out = .ret_build_lr1_states_loop __v ∧ __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel = .ok __v := by
  rw [build_lr1_states_loop_dispatch] at __h
  cases __r : __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem build_lr1_states_loop_request_eval {ε : Type} (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_build_lr1_states_loop (ε := ε) cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) =
      match __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_build_lr1_states_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, build_lr1_states_loop_dispatch]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rfl

theorem build_lr1_states_loop_request_run (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.run (__kayo_req_build_lr1_states_loop (ε := Empty) cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) = __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel := by
  unfold KayoProg.run
  rw [build_lr1_states_loop_request_eval]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rfl


theorem compute_follow_sets_zero (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel 0 rules nullable firsts rounds follows = .timeout := rfl

theorem compute_follow_sets_raw_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step (__k + 1) (.call_compute_follow_sets rules nullable firsts rounds follows) =
      tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) kayo_compute_follow_setsOut.ret_compute_follow_sets

theorem compute_follow_sets_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel (__k + 1) rules nullable firsts rounds follows = KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) := by
  unfold __kayo_fn_compute_follow_sets_fuel
  rw [compute_follow_sets_raw_succ]
  cases KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) <;> rfl

theorem compute_follow_sets_dispatch (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (__kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_follow_sets_raw_succ, compute_follow_sets_succ]

theorem compute_follow_sets_return_tag (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) (__out : kayo_compute_follow_setsOut)
    (__h : runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (List String))), __out = .ret_compute_follow_sets __v ∧ __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows = .ok __v := by
  rw [compute_follow_sets_dispatch] at __h
  cases __r : __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_follow_sets_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_follow_sets (ε := ε) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) =
      match __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_follow_sets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_follow_sets_dispatch]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl

theorem compute_follow_sets_request_run (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_follow_sets (ε := Empty) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) = __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows := by
  unfold KayoProg.run
  rw [compute_follow_sets_request_eval]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl


theorem compute_nullable_and_first_zero (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel 0 rules rounds nullable firsts = .timeout := rfl

theorem compute_nullable_and_first_raw_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step (__k + 1) (.call_compute_nullable_and_first rules rounds nullable firsts) =
      tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first

theorem compute_nullable_and_first_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel (__k + 1) rules rounds nullable firsts = KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) := by
  unfold __kayo_fn_compute_nullable_and_first_fuel
  rw [compute_nullable_and_first_raw_succ]
  cases KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) <;> rfl

theorem compute_nullable_and_first_dispatch (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (__kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_nullable_and_first_raw_succ, compute_nullable_and_first_succ]

theorem compute_nullable_and_first_return_tag (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (__out : kayo_compute_nullable_and_firstOut)
    (__h : runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = .ok __out) :
    ∃ __v : ((KayoSet String) × (KayoMap String (List String))), __out = .ret_compute_nullable_and_first __v ∧ __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts = .ok __v := by
  rw [compute_nullable_and_first_dispatch] at __h
  cases __r : __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_nullable_and_first_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_nullable_and_first (ε := ε) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) =
      match __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_nullable_and_first KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_nullable_and_first_dispatch]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl

theorem compute_nullable_and_first_request_run (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_nullable_and_first (ε := Empty) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) = __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts := by
  unfold KayoProg.run
  rw [compute_nullable_and_first_request_eval]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl


theorem lr1_parse_loop_zero (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel 0 tbl g toks pos st_stack val_stack fuel = .timeout := rfl

theorem lr1_parse_loop_raw_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step (__k + 1) (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) =
      tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) kayo_lr1_parse_loopOut.ret_lr1_parse_loop

theorem lr1_parse_loop_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel (__k + 1) tbl g toks pos st_stack val_stack fuel = KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) := by
  unfold __kayo_fn_lr1_parse_loop_fuel
  rw [lr1_parse_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) <;> rfl

theorem lr1_parse_loop_dispatch (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (__kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr1_parse_loop_raw_succ, lr1_parse_loop_succ]

theorem lr1_parse_loop_return_tag (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) (__out : kayo_lr1_parse_loopOut)
    (__h : runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_lr1_parse_loop __v ∧ __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel = .ok __v := by
  rw [lr1_parse_loop_dispatch] at __h
  cases __r : __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr1_parse_loop_request_eval {ε : Type} (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr1_parse_loop (ε := ε) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) =
      match __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr1_parse_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr1_parse_loop_dispatch]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl

theorem lr1_parse_loop_request_run (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr1_parse_loop (ε := Empty) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) = __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel := by
  unfold KayoProg.run
  rw [lr1_parse_loop_request_eval]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl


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


theorem fw_ctz_loop_zero (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel 0 a = .timeout := rfl

theorem fw_ctz_loop_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step (__k + 1) (.call_fw_ctz_loop a) =
      tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) kayo_fw_ctz_loopOut.ret_fw_ctz_loop

theorem fw_ctz_loop_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) := by
  unfold __kayo_fn_fw_ctz_loop_fuel
  rw [fw_ctz_loop_raw_succ]
  cases KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) <;> rfl

theorem fw_ctz_loop_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (__kayo_fn_fw_ctz_loop_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_ctz_loop_raw_succ, fw_ctz_loop_succ]

theorem fw_ctz_loop_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_ctz_loopOut)
    (__h : runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_ctz_loop __v ∧ __kayo_fn_fw_ctz_loop_fuel __k a = .ok __v := by
  rw [fw_ctz_loop_dispatch] at __h
  cases __r : __kayo_fn_fw_ctz_loop_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_ctz_loop_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_ctz_loop (ε := ε) a) (runFuel kayo_fw_ctz_loop_step __k) =
      match __kayo_fn_fw_ctz_loop_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_ctz_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_ctz_loop_dispatch]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl

theorem fw_ctz_loop_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_ctz_loop (ε := Empty) a) (runFuel kayo_fw_ctz_loop_step __k) = __kayo_fn_fw_ctz_loop_fuel __k a := by
  unfold KayoProg.run
  rw [fw_ctz_loop_request_eval]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl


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


theorem extract_obj_grammar_block_zero (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel 0 cur_nt ds toks raw_rls pmap = .timeout := rfl

theorem extract_obj_grammar_block_raw_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step (__k + 1) (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) =
      tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block

theorem extract_obj_grammar_block_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel (__k + 1) cur_nt ds toks raw_rls pmap = KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) := by
  unfold __kayo_fn_extract_obj_grammar_block_fuel
  rw [extract_obj_grammar_block_raw_succ]
  cases KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) <;> rfl

theorem extract_obj_grammar_block_dispatch (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) = tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (__kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap) := by
  cases __k with
  | zero => rfl
  | succ k => rw [extract_obj_grammar_block_raw_succ, extract_obj_grammar_block_succ]

theorem extract_obj_grammar_block_return_tag (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) (__out : kayo_extract_obj_grammar_blockOut)
    (__h : runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) = .ok __out) :
    ∃ __v : ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))), __out = .ret_extract_obj_grammar_block __v ∧ __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap = .ok __v := by
  rw [extract_obj_grammar_block_dispatch] at __h
  cases __r : __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem extract_obj_grammar_block_request_eval {ε : Type} (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.eval (__kayo_req_extract_obj_grammar_block (ε := ε) cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) =
      match __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_extract_obj_grammar_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, extract_obj_grammar_block_dispatch]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rfl

theorem extract_obj_grammar_block_request_run (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.run (__kayo_req_extract_obj_grammar_block (ε := Empty) cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) = __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap := by
  unfold KayoProg.run
  rw [extract_obj_grammar_block_request_eval]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rfl


theorem vals_eq_U256Val_Int (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.U256Val a) (.Int w n) =
      .ok (if n ≥ 0 then Int.ofNat a.val == n else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem vals_eq_Int_U256Val (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.Int w n) (.U256Val a) =
      .ok (if n ≥ 0 then n == Int.ofNat a.val else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem match_pat_Wild (k : Nat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) .Wild v env = .ok (some env) := by
  rw [match_pat_succ]
  rfl

theorem match_pat_Var_fresh (k : Nat) (x : String) (v : KVal) (env : KayoMap String KVal)
    (fresh : env.get x = none) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env = .ok (some (env.insert x v)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, fresh]
  rfl

theorem match_pat_Var_bound (k : Nat) (x : String) (v old : KVal) (env : KayoMap String KVal)
    (bound : env.get x = some old) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env =
      (do let same ← __kayo_fn_vals_eq old v; pure (if same then some env else none)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, bound]
  cases __kayo_fn_vals_eq old v with
  | ok b => cases b <;> rfl
  | _ => rfl

theorem match_pat_Tuple (k : Nat) (p : KPat) (ps : KPatList) (v : KVal)
    (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) (.Tuple p ps) v env =
      __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, List.cons_append, List.nil_append, KayoBody.finish,
    KayoProg.run_finish, match_tuple_pat_request_eval]
  cases __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env <;> rfl

theorem match_tuple_pat_single (k : Nat) (p : KPat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p] v env = __kayo_fn_match_pat_fuel k p v env := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p v env <;> rfl

theorem match_tuple_pat_pair (k : Nat) (p q : KPat) (a b : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p, q] (.Tuple a b) env =
      (do match ← __kayo_fn_match_pat_fuel k p a env with
          | none => pure none
          | some e => __kayo_fn_match_tuple_pat_fuel k [q] b e) := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish,
    KayoProg.eval_bind_op, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p a env with
  | ok opt =>
    cases opt with
    | none => rfl
    | some e =>
      simp only [KayoBody.opt, KayoProg.eval_opt, match_tuple_pat_request_eval, Bind.bind, Outcome.bind]
      cases __kayo_fn_match_tuple_pat_fuel k [q] b e <;> rfl
  | _ => rfl

end KayoSpec

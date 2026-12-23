module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_subst_list_zero (ts : KTypeList) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_list_fuel 0 ts m = .timeout := rfl

theorem v2_subst_list_raw_succ (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_list_step (__k + 1) (.call_v2_subst_list ts m) =
      tagOutcome kayo_v2_subst_listOut.ret_v2_subst_list (KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_list_step __k) kayo_v2_subst_listOut.ret_v2_subst_list

theorem v2_subst_list_succ (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_list_fuel (__k + 1) ts m = KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_list_step __k) := by
  unfold __kayo_fn_v2_subst_list_fuel
  rw [v2_subst_list_raw_succ]
  cases KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_list_step __k) <;> rfl

theorem v2_subst_list_dispatch (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_list_step __k (.call_v2_subst_list ts m) = tagOutcome kayo_v2_subst_listOut.ret_v2_subst_list (__kayo_fn_v2_subst_list_fuel __k ts m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_subst_list_raw_succ, v2_subst_list_succ]

theorem v2_subst_list_return_tag (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) (__out : kayo_v2_subst_listOut)
    (__h : runFuel kayo_v2_subst_list_step __k (.call_v2_subst_list ts m) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_subst_list __v ∧ __kayo_fn_v2_subst_list_fuel __k ts m = .ok __v := by
  rw [v2_subst_list_dispatch] at __h
  cases __r : __kayo_fn_v2_subst_list_fuel __k ts m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_subst_list_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_subst_list (ε := ε) ts m) (runFuel kayo_v2_subst_list_step __k) =
      match __kayo_fn_v2_subst_list_fuel __k ts m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_subst_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_subst_list_dispatch]
  cases __kayo_fn_v2_subst_list_fuel __k ts m <;> rfl

theorem v2_subst_list_request_run (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_subst_list (ε := Empty) ts m) (runFuel kayo_v2_subst_list_step __k) = __kayo_fn_v2_subst_list_fuel __k ts m := by
  unfold KayoProg.run
  rw [v2_subst_list_request_eval]
  cases __kayo_fn_v2_subst_list_fuel __k ts m <;> rfl


theorem v2_subst_zero (t : KType) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_fuel 0 t m = .timeout := rfl

theorem v2_subst_raw_succ (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_list_step (__k + 1) (.call_v2_subst t m) =
      tagOutcome kayo_v2_subst_listOut.ret_v2_subst (KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_list_step __k) kayo_v2_subst_listOut.ret_v2_subst

theorem v2_subst_succ (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_fuel (__k + 1) t m = KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_list_step __k) := by
  unfold __kayo_fn_v2_subst_fuel
  rw [v2_subst_raw_succ]
  cases KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_list_step __k) <;> rfl

theorem v2_subst_dispatch (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_list_step __k (.call_v2_subst t m) = tagOutcome kayo_v2_subst_listOut.ret_v2_subst (__kayo_fn_v2_subst_fuel __k t m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_subst_raw_succ, v2_subst_succ]

theorem v2_subst_return_tag (__k : Nat) (t : KType) (m : (KayoMap String KType)) (__out : kayo_v2_subst_listOut)
    (__h : runFuel kayo_v2_subst_list_step __k (.call_v2_subst t m) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_subst __v ∧ __kayo_fn_v2_subst_fuel __k t m = .ok __v := by
  rw [v2_subst_dispatch] at __h
  cases __r : __kayo_fn_v2_subst_fuel __k t m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_subst_request_eval {ε : Type} (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_subst (ε := ε) t m) (runFuel kayo_v2_subst_list_step __k) =
      match __kayo_fn_v2_subst_fuel __k t m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_subst KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_subst_dispatch]
  cases __kayo_fn_v2_subst_fuel __k t m <;> rfl

theorem v2_subst_request_run (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_subst (ε := Empty) t m) (runFuel kayo_v2_subst_list_step __k) = __kayo_fn_v2_subst_fuel __k t m := by
  unfold KayoProg.run
  rw [v2_subst_request_eval]
  cases __kayo_fn_v2_subst_fuel __k t m <;> rfl


theorem try_ok_attrs_zero (attrs : (List KAttr)) :
    __kayo_fn_try_ok_attrs_fuel 0 attrs = .timeout := rfl

theorem try_ok_attrs_raw_succ (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_try_ok_attrs_step (__k + 1) (.call_try_ok_attrs attrs) =
      tagOutcome kayo_try_ok_attrsOut.ret_try_ok_attrs (KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) kayo_try_ok_attrsOut.ret_try_ok_attrs

theorem try_ok_attrs_succ (__k : Nat) (attrs : (List KAttr)) :
    __kayo_fn_try_ok_attrs_fuel (__k + 1) attrs = KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) := by
  unfold __kayo_fn_try_ok_attrs_fuel
  rw [try_ok_attrs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) <;> rfl

theorem try_ok_attrs_dispatch (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_try_ok_attrs_step __k (.call_try_ok_attrs attrs) = tagOutcome kayo_try_ok_attrsOut.ret_try_ok_attrs (__kayo_fn_try_ok_attrs_fuel __k attrs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_attrs_raw_succ, try_ok_attrs_succ]

theorem try_ok_attrs_return_tag (__k : Nat) (attrs : (List KAttr)) (__out : kayo_try_ok_attrsOut)
    (__h : runFuel kayo_try_ok_attrs_step __k (.call_try_ok_attrs attrs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_attrs __v ∧ __kayo_fn_try_ok_attrs_fuel __k attrs = .ok __v := by
  rw [try_ok_attrs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_attrs_fuel __k attrs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_attrs_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.eval (__kayo_req_try_ok_attrs (ε := ε) attrs) (runFuel kayo_try_ok_attrs_step __k) =
      match __kayo_fn_try_ok_attrs_fuel __k attrs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_attrs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_attrs_dispatch]
  cases __kayo_fn_try_ok_attrs_fuel __k attrs <;> rfl

theorem try_ok_attrs_request_run (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.run (__kayo_req_try_ok_attrs (ε := Empty) attrs) (runFuel kayo_try_ok_attrs_step __k) = __kayo_fn_try_ok_attrs_fuel __k attrs := by
  unfold KayoProg.run
  rw [try_ok_attrs_request_eval]
  cases __kayo_fn_try_ok_attrs_fuel __k attrs <;> rfl


end KayoSpec

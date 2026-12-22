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


theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_typesOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) kayo_visible_typesOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_typesOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_typesOut)
    (__h : runFuel kayo_visible_types_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_types_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_types_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


end KayoSpec

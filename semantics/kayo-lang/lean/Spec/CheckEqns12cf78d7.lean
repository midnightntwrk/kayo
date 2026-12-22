module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_relational_zero (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    __kayo_fn_v2_relational_fuel 0 laws rels = .timeout := rfl

theorem v2_relational_raw_succ (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    runFuel kayo_v2_relational_step (__k + 1) (.call_v2_relational laws rels) =
      tagOutcome kayo_v2_relationalOut.ret_v2_relational (KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) kayo_v2_relationalOut.ret_v2_relational

theorem v2_relational_succ (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    __kayo_fn_v2_relational_fuel (__k + 1) laws rels = KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) := by
  unfold __kayo_fn_v2_relational_fuel
  rw [v2_relational_raw_succ]
  cases KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) <;> rfl

theorem v2_relational_dispatch (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    runFuel kayo_v2_relational_step __k (.call_v2_relational laws rels) = tagOutcome kayo_v2_relationalOut.ret_v2_relational (__kayo_fn_v2_relational_fuel __k laws rels) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_relational_raw_succ, v2_relational_succ]

theorem v2_relational_return_tag (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) (__out : kayo_v2_relationalOut)
    (__h : runFuel kayo_v2_relational_step __k (.call_v2_relational laws rels) = .ok __out) :
    ∃ __v : (List (String × Bool)), __out = .ret_v2_relational __v ∧ __kayo_fn_v2_relational_fuel __k laws rels = .ok __v := by
  rw [v2_relational_dispatch] at __h
  cases __r : __kayo_fn_v2_relational_fuel __k laws rels <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_relational_request_eval {ε : Type} (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    KayoProg.eval (__kayo_req_v2_relational (ε := ε) laws rels) (runFuel kayo_v2_relational_step __k) =
      match __kayo_fn_v2_relational_fuel __k laws rels with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_relational KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_relational_dispatch]
  cases __kayo_fn_v2_relational_fuel __k laws rels <;> rfl

theorem v2_relational_request_run (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    KayoProg.run (__kayo_req_v2_relational (ε := Empty) laws rels) (runFuel kayo_v2_relational_step __k) = __kayo_fn_v2_relational_fuel __k laws rels := by
  unfold KayoProg.run
  rw [v2_relational_request_eval]
  cases __kayo_fn_v2_relational_fuel __k laws rels <;> rfl


theorem ctor_enum_name_zero (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel 0 c i n = .timeout := rfl

theorem ctor_enum_name_raw_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step (__k + 1) (.call_ctor_enum_name c i n) =
      tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) kayo_ctor_enum_nameOut.ret_ctor_enum_name

theorem ctor_enum_name_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel (__k + 1) c i n = KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) := by
  unfold __kayo_fn_ctor_enum_name_fuel
  rw [ctor_enum_name_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) <;> rfl

theorem ctor_enum_name_dispatch (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (__kayo_fn_ctor_enum_name_fuel __k c i n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_enum_name_raw_succ, ctor_enum_name_succ]

theorem ctor_enum_name_return_tag (__k : Nat) (c : String) (i : UInt64) (n : UInt64) (__out : kayo_ctor_enum_nameOut)
    (__h : runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = .ok __out) :
    ∃ __v : String, __out = .ret_ctor_enum_name __v ∧ __kayo_fn_ctor_enum_name_fuel __k c i n = .ok __v := by
  rw [ctor_enum_name_dispatch] at __h
  cases __r : __kayo_fn_ctor_enum_name_fuel __k c i n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_enum_name_request_eval {ε : Type} (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.eval (__kayo_req_ctor_enum_name (ε := ε) c i n) (runFuel kayo_ctor_enum_name_step __k) =
      match __kayo_fn_ctor_enum_name_fuel __k c i n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_enum_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_enum_name_dispatch]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl

theorem ctor_enum_name_request_run (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.run (__kayo_req_ctor_enum_name (ε := Empty) c i n) (runFuel kayo_ctor_enum_name_step __k) = __kayo_fn_ctor_enum_name_fuel __k c i n := by
  unfold KayoProg.run
  rw [ctor_enum_name_request_eval]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl


theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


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


end KayoSpec

module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lower_items_zero (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    __kayo_fn_lower_items_fuel 0 items base datas c_decls f_decls = .timeout := rfl

theorem lower_items_raw_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    runFuel kayo_lower_items_step (__k + 1) (.call_lower_items items base datas c_decls f_decls) =
      tagOutcome kayo_lower_itemsOut.ret_lower_items (KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) kayo_lower_itemsOut.ret_lower_items

theorem lower_items_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    __kayo_fn_lower_items_fuel (__k + 1) items base datas c_decls f_decls = KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) := by
  unfold __kayo_fn_lower_items_fuel
  rw [lower_items_raw_succ]
  cases KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) <;> rfl

theorem lower_items_dispatch (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = tagOutcome kayo_lower_itemsOut.ret_lower_items (__kayo_fn_lower_items_fuel __k items base datas c_decls f_decls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_items_raw_succ, lower_items_succ]

theorem lower_items_return_tag (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) (__out : kayo_lower_itemsOut)
    (__h : runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = .ok __out) :
    ∃ __v : (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))), __out = .ret_lower_items __v ∧ __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls = .ok __v := by
  rw [lower_items_dispatch] at __h
  cases __r : __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_items_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    KayoProg.eval (__kayo_req_lower_items (ε := ε) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) =
      match __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_items_dispatch]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl

theorem lower_items_request_run (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) :
    KayoProg.run (__kayo_req_lower_items (ε := Empty) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) = __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls := by
  unfold KayoProg.run
  rw [lower_items_request_eval]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl


theorem hm_resolve_item_zero (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    __kayo_fn_hm_resolve_item_fuel 0 it env consts = .timeout := rfl

theorem hm_resolve_item_raw_succ (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    runFuel kayo_hm_resolve_item_step (__k + 1) (.call_hm_resolve_item it env consts) =
      tagOutcome kayo_hm_resolve_itemOut.ret_hm_resolve_item (KayoProg.run (__kayo_body_hm_resolve_item it env consts) (runFuel kayo_hm_resolve_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_resolve_item it env consts) (runFuel kayo_hm_resolve_item_step __k) kayo_hm_resolve_itemOut.ret_hm_resolve_item

theorem hm_resolve_item_succ (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    __kayo_fn_hm_resolve_item_fuel (__k + 1) it env consts = KayoProg.run (__kayo_body_hm_resolve_item it env consts) (runFuel kayo_hm_resolve_item_step __k) := by
  unfold __kayo_fn_hm_resolve_item_fuel
  rw [hm_resolve_item_raw_succ]
  cases KayoProg.run (__kayo_body_hm_resolve_item it env consts) (runFuel kayo_hm_resolve_item_step __k) <;> rfl

theorem hm_resolve_item_dispatch (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    runFuel kayo_hm_resolve_item_step __k (.call_hm_resolve_item it env consts) = tagOutcome kayo_hm_resolve_itemOut.ret_hm_resolve_item (__kayo_fn_hm_resolve_item_fuel __k it env consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_resolve_item_raw_succ, hm_resolve_item_succ]

theorem hm_resolve_item_return_tag (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) (__out : kayo_hm_resolve_itemOut)
    (__h : runFuel kayo_hm_resolve_item_step __k (.call_hm_resolve_item it env consts) = .ok __out) :
    ∃ __v : KTopItem, __out = .ret_hm_resolve_item __v ∧ __kayo_fn_hm_resolve_item_fuel __k it env consts = .ok __v := by
  rw [hm_resolve_item_dispatch] at __h
  cases __r : __kayo_fn_hm_resolve_item_fuel __k it env consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_resolve_item_request_eval {ε : Type} (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_resolve_item (ε := ε) it env consts) (runFuel kayo_hm_resolve_item_step __k) =
      match __kayo_fn_hm_resolve_item_fuel __k it env consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_resolve_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_resolve_item_dispatch]
  cases __kayo_fn_hm_resolve_item_fuel __k it env consts <;> rfl

theorem hm_resolve_item_request_run (__k : Nat) (it : KTopItem) (env : CheckEnv) (consts : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_resolve_item (ε := Empty) it env consts) (runFuel kayo_hm_resolve_item_step __k) = __kayo_fn_hm_resolve_item_fuel __k it env consts := by
  unfold KayoProg.run
  rw [hm_resolve_item_request_eval]
  cases __kayo_fn_hm_resolve_item_fuel __k it env consts <;> rfl


end KayoSpec

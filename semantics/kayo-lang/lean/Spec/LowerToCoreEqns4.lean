module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lower_fn_params_zero (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel 0 ps ctx acc = .timeout := rfl

theorem lower_fn_params_raw_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step (__k + 1) (.call_lower_fn_params ps ctx acc) =
      tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) kayo_lower_fn_paramsOut.ret_lower_fn_params

theorem lower_fn_params_succ (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    __kayo_fn_lower_fn_params_fuel (__k + 1) ps ctx acc = KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) := by
  unfold __kayo_fn_lower_fn_params_fuel
  rw [lower_fn_params_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_params ps ctx acc) (runFuel kayo_lower_fn_params_step __k) <;> rfl

theorem lower_fn_params_dispatch (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = tagOutcome kayo_lower_fn_paramsOut.ret_lower_fn_params (__kayo_fn_lower_fn_params_fuel __k ps ctx acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_params_raw_succ, lower_fn_params_succ]

theorem lower_fn_params_return_tag (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) (__out : kayo_lower_fn_paramsOut)
    (__h : runFuel kayo_lower_fn_params_step __k (.call_lower_fn_params ps ctx acc) = .ok __out) :
    ∃ __v : ((List String) × LowerCtx), __out = .ret_lower_fn_params __v ∧ __kayo_fn_lower_fn_params_fuel __k ps ctx acc = .ok __v := by
  rw [lower_fn_params_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.eval (__kayo_req_lower_fn_params (ε := ε) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) =
      match __kayo_fn_lower_fn_params_fuel __k ps ctx acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_params_dispatch]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl

theorem lower_fn_params_request_run (__k : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) :
    KayoProg.run (__kayo_req_lower_fn_params (ε := Empty) ps ctx acc) (runFuel kayo_lower_fn_params_step __k) = __kayo_fn_lower_fn_params_fuel __k ps ctx acc := by
  unfold KayoProg.run
  rw [lower_fn_params_request_eval]
  cases __kayo_fn_lower_fn_params_fuel __k ps ctx acc <;> rfl


theorem lower_fn_parts_zero (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel 0 is_partial attrs name tps ps ret_ty req_opt body base = .timeout := rfl

theorem lower_fn_parts_raw_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step (__k + 1) (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) =
      tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) kayo_lower_fn_partsOut.ret_lower_fn_parts

theorem lower_fn_parts_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel (__k + 1) is_partial attrs name tps ps ret_ty req_opt body base = KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) := by
  unfold __kayo_fn_lower_fn_parts_fuel
  rw [lower_fn_parts_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) <;> rfl

theorem lower_fn_parts_dispatch (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (__kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_parts_raw_succ, lower_fn_parts_succ]

theorem lower_fn_parts_return_tag (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) (__out : kayo_lower_fn_partsOut)
    (__h : runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
  rw [lower_fn_parts_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_parts_request_eval {ε : Type} (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_parts (ε := ε) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) =
      match __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_parts_dispatch]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl

theorem lower_fn_parts_request_run (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KOptTypeParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_parts (ε := Empty) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) = __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base := by
  unfold KayoProg.run
  rw [lower_fn_parts_request_eval]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl


theorem lower_fn_decl_zero (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel 0 f base = .timeout := rfl

theorem lower_fn_decl_raw_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step (__k + 1) (.call_lower_fn_decl f base) =
      tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) kayo_lower_fn_declOut.ret_lower_fn_decl

theorem lower_fn_decl_succ (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    __kayo_fn_lower_fn_decl_fuel (__k + 1) f base = KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) := by
  unfold __kayo_fn_lower_fn_decl_fuel
  rw [lower_fn_decl_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_decl f base) (runFuel kayo_lower_fn_decl_step __k) <;> rfl

theorem lower_fn_decl_dispatch (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = tagOutcome kayo_lower_fn_declOut.ret_lower_fn_decl (__kayo_fn_lower_fn_decl_fuel __k f base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_decl_raw_succ, lower_fn_decl_succ]

theorem lower_fn_decl_return_tag (__k : Nat) (f : KFnDecl) (base : LowerCtx) (__out : kayo_lower_fn_declOut)
    (__h : runFuel kayo_lower_fn_decl_step __k (.call_lower_fn_decl f base) = .ok __out) :
    ∃ __v : (Except String String), __out = .ret_lower_fn_decl __v ∧ __kayo_fn_lower_fn_decl_fuel __k f base = .ok __v := by
  rw [lower_fn_decl_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_decl_fuel __k f base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_decl_request_eval {ε : Type} (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_decl (ε := ε) f base) (runFuel kayo_lower_fn_decl_step __k) =
      match __kayo_fn_lower_fn_decl_fuel __k f base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_decl KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_decl_dispatch]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl

theorem lower_fn_decl_request_run (__k : Nat) (f : KFnDecl) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_decl (ε := Empty) f base) (runFuel kayo_lower_fn_decl_step __k) = __kayo_fn_lower_fn_decl_fuel __k f base := by
  unfold KayoProg.run
  rw [lower_fn_decl_request_eval]
  cases __kayo_fn_lower_fn_decl_fuel __k f base <;> rfl


theorem variant_sig_zero (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel 0 vd = .timeout := rfl

theorem variant_sig_raw_succ (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step (__k + 1) (.call_variant_sig vd) =
      tagOutcome kayo_variant_sigOut.ret_variant_sig (KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) kayo_variant_sigOut.ret_variant_sig

theorem variant_sig_succ (__k : Nat) (vd : KVariantDecl) :
    __kayo_fn_variant_sig_fuel (__k + 1) vd = KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) := by
  unfold __kayo_fn_variant_sig_fuel
  rw [variant_sig_raw_succ]
  cases KayoProg.run (__kayo_body_variant_sig vd) (runFuel kayo_variant_sig_step __k) <;> rfl

theorem variant_sig_dispatch (__k : Nat) (vd : KVariantDecl) :
    runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = tagOutcome kayo_variant_sigOut.ret_variant_sig (__kayo_fn_variant_sig_fuel __k vd) := by
  cases __k with
  | zero => rfl
  | succ k => rw [variant_sig_raw_succ, variant_sig_succ]

theorem variant_sig_return_tag (__k : Nat) (vd : KVariantDecl) (__out : kayo_variant_sigOut)
    (__h : runFuel kayo_variant_sig_step __k (.call_variant_sig vd) = .ok __out) :
    ∃ __v : String, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd = .ok __v := by
  rw [variant_sig_dispatch] at __h
  cases __r : __kayo_fn_variant_sig_fuel __k vd <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem variant_sig_request_eval {ε : Type} (__k : Nat) (vd : KVariantDecl) :
    KayoProg.eval (__kayo_req_variant_sig (ε := ε) vd) (runFuel kayo_variant_sig_step __k) =
      match __kayo_fn_variant_sig_fuel __k vd with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_variant_sig KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, variant_sig_dispatch]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl

theorem variant_sig_request_run (__k : Nat) (vd : KVariantDecl) :
    KayoProg.run (__kayo_req_variant_sig (ε := Empty) vd) (runFuel kayo_variant_sig_step __k) = __kayo_fn_variant_sig_fuel __k vd := by
  unfold KayoProg.run
  rw [variant_sig_request_eval]
  cases __kayo_fn_variant_sig_fuel __k vd <;> rfl


theorem lower_items_zero (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    __kayo_fn_lower_items_fuel 0 items base datas c_decls f_decls = .timeout := rfl

theorem lower_items_raw_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    runFuel kayo_lower_items_step (__k + 1) (.call_lower_items items base datas c_decls f_decls) =
      tagOutcome kayo_lower_itemsOut.ret_lower_items (KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) kayo_lower_itemsOut.ret_lower_items

theorem lower_items_succ (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    __kayo_fn_lower_items_fuel (__k + 1) items base datas c_decls f_decls = KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) := by
  unfold __kayo_fn_lower_items_fuel
  rw [lower_items_raw_succ]
  cases KayoProg.run (__kayo_body_lower_items items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) <;> rfl

theorem lower_items_dispatch (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = tagOutcome kayo_lower_itemsOut.ret_lower_items (__kayo_fn_lower_items_fuel __k items base datas c_decls f_decls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_items_raw_succ, lower_items_succ]

theorem lower_items_return_tag (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) (__out : kayo_lower_itemsOut)
    (__h : runFuel kayo_lower_items_step __k (.call_lower_items items base datas c_decls f_decls) = .ok __out) :
    ∃ __v : (Except String ((List String) × ((List String) × (List String)))), __out = .ret_lower_items __v ∧ __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls = .ok __v := by
  rw [lower_items_dispatch] at __h
  cases __r : __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_items_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    KayoProg.eval (__kayo_req_lower_items (ε := ε) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) =
      match __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_items_dispatch]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl

theorem lower_items_request_run (__k : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) :
    KayoProg.run (__kayo_req_lower_items (ε := Empty) items base datas c_decls f_decls) (runFuel kayo_lower_items_step __k) = __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls := by
  unfold KayoProg.run
  rw [lower_items_request_eval]
  cases __kayo_fn_lower_items_fuel __k items base datas c_decls f_decls <;> rfl


end KayoSpec

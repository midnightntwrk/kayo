module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem field_decl_sigs_zero (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    __kayo_fn_field_decl_sigs_fuel 0 fs nats = .timeout := rfl

theorem field_decl_sigs_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    runFuel kayo_field_decl_sigs_step (__k + 1) (.call_field_decl_sigs fs nats) =
      tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) kayo_field_decl_sigsOut.ret_field_decl_sigs

theorem field_decl_sigs_succ (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    __kayo_fn_field_decl_sigs_fuel (__k + 1) fs nats = KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) := by
  unfold __kayo_fn_field_decl_sigs_fuel
  rw [field_decl_sigs_raw_succ]
  cases KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) <;> rfl

theorem field_decl_sigs_dispatch (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs nats) = tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (__kayo_fn_field_decl_sigs_fuel __k fs nats) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_decl_sigs_raw_succ, field_decl_sigs_succ]

theorem field_decl_sigs_return_tag (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) (__out : kayo_field_decl_sigsOut)
    (__h : runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs nats) = .ok __out) :
    ∃ __v : (List FieldTy), __out = .ret_field_decl_sigs __v ∧ __kayo_fn_field_decl_sigs_fuel __k fs nats = .ok __v := by
  rw [field_decl_sigs_dispatch] at __h
  cases __r : __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_decl_sigs_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_field_decl_sigs (ε := ε) fs nats) (runFuel kayo_field_decl_sigs_step __k) =
      match __kayo_fn_field_decl_sigs_fuel __k fs nats with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_decl_sigs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_decl_sigs_dispatch]
  cases __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rfl

theorem field_decl_sigs_request_run (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_field_decl_sigs (ε := Empty) fs nats) (runFuel kayo_field_decl_sigs_step __k) = __kayo_fn_field_decl_sigs_fuel __k fs nats := by
  unfold KayoProg.run
  rw [field_decl_sigs_request_eval]
  cases __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rfl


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


theorem lower_fn_parts_zero (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel 0 is_partial attrs name tps ps ret_ty req_opt body base = .timeout := rfl

theorem lower_fn_parts_raw_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step (__k + 1) (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) =
      tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) kayo_lower_fn_partsOut.ret_lower_fn_parts

theorem lower_fn_parts_succ (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    __kayo_fn_lower_fn_parts_fuel (__k + 1) is_partial attrs name tps ps ret_ty req_opt body base = KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) := by
  unfold __kayo_fn_lower_fn_parts_fuel
  rw [lower_fn_parts_raw_succ]
  cases KayoProg.run (__kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) <;> rfl

theorem lower_fn_parts_dispatch (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = tagOutcome kayo_lower_fn_partsOut.ret_lower_fn_parts (__kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_fn_parts_raw_succ, lower_fn_parts_succ]

theorem lower_fn_parts_return_tag (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) (__out : kayo_lower_fn_partsOut)
    (__h : runFuel kayo_lower_fn_parts_step __k (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) = .ok __out) :
    ∃ __v : (Except String CoreFn), __out = .ret_lower_fn_parts __v ∧ __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base = .ok __v := by
  rw [lower_fn_parts_dispatch] at __h
  cases __r : __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_fn_parts_request_eval {ε : Type} (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_fn_parts (ε := ε) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) =
      match __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_fn_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_fn_parts_dispatch]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl

theorem lower_fn_parts_request_run (__k : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) :
    KayoProg.run (__kayo_req_lower_fn_parts (ε := Empty) is_partial attrs name tps ps ret_ty req_opt body base) (runFuel kayo_lower_fn_parts_step __k) = __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base := by
  unfold KayoProg.run
  rw [lower_fn_parts_request_eval]
  cases __kayo_fn_lower_fn_parts_fuel __k is_partial attrs name tps ps ret_ty req_opt body base <;> rfl


end KayoSpec

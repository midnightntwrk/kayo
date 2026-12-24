module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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
    ∃ __v : (Except String CoreFn), __out = .ret_lower_fn_decl __v ∧ __kayo_fn_lower_fn_decl_fuel __k f base = .ok __v := by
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


theorem render_ty_zero (t : CoreTy) :
    __kayo_fn_render_ty_fuel 0 t = .timeout := rfl

theorem render_ty_raw_succ (__k : Nat) (t : CoreTy) :
    runFuel kayo_render_ty_step (__k + 1) (.call_render_ty t) =
      tagOutcome kayo_render_tyOut.ret_render_ty (KayoProg.run (__kayo_body_render_ty t) (runFuel kayo_render_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_ty t) (runFuel kayo_render_ty_step __k) kayo_render_tyOut.ret_render_ty

theorem render_ty_succ (__k : Nat) (t : CoreTy) :
    __kayo_fn_render_ty_fuel (__k + 1) t = KayoProg.run (__kayo_body_render_ty t) (runFuel kayo_render_ty_step __k) := by
  unfold __kayo_fn_render_ty_fuel
  rw [render_ty_raw_succ]
  cases KayoProg.run (__kayo_body_render_ty t) (runFuel kayo_render_ty_step __k) <;> rfl

theorem render_ty_dispatch (__k : Nat) (t : CoreTy) :
    runFuel kayo_render_ty_step __k (.call_render_ty t) = tagOutcome kayo_render_tyOut.ret_render_ty (__kayo_fn_render_ty_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_ty_raw_succ, render_ty_succ]

theorem render_ty_return_tag (__k : Nat) (t : CoreTy) (__out : kayo_render_tyOut)
    (__h : runFuel kayo_render_ty_step __k (.call_render_ty t) = .ok __out) :
    ∃ __v : String, __out = .ret_render_ty __v ∧ __kayo_fn_render_ty_fuel __k t = .ok __v := by
  rw [render_ty_dispatch] at __h
  cases __r : __kayo_fn_render_ty_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_ty_request_eval {ε : Type} (__k : Nat) (t : CoreTy) :
    KayoProg.eval (__kayo_req_render_ty (ε := ε) t) (runFuel kayo_render_ty_step __k) =
      match __kayo_fn_render_ty_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_ty_dispatch]
  cases __kayo_fn_render_ty_fuel __k t <;> rfl

theorem render_ty_request_run (__k : Nat) (t : CoreTy) :
    KayoProg.run (__kayo_req_render_ty (ε := Empty) t) (runFuel kayo_render_ty_step __k) = __kayo_fn_render_ty_fuel __k t := by
  unfold KayoProg.run
  rw [render_ty_request_eval]
  cases __kayo_fn_render_ty_fuel __k t <;> rfl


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


theorem field_decl_sigs_zero (fs : (List KFieldDecl)) :
    __kayo_fn_field_decl_sigs_fuel 0 fs = .timeout := rfl

theorem field_decl_sigs_raw_succ (__k : Nat) (fs : (List KFieldDecl)) :
    runFuel kayo_field_decl_sigs_step (__k + 1) (.call_field_decl_sigs fs) =
      tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) kayo_field_decl_sigsOut.ret_field_decl_sigs

theorem field_decl_sigs_succ (__k : Nat) (fs : (List KFieldDecl)) :
    __kayo_fn_field_decl_sigs_fuel (__k + 1) fs = KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) := by
  unfold __kayo_fn_field_decl_sigs_fuel
  rw [field_decl_sigs_raw_succ]
  cases KayoProg.run (__kayo_body_field_decl_sigs fs) (runFuel kayo_field_decl_sigs_step __k) <;> rfl

theorem field_decl_sigs_dispatch (__k : Nat) (fs : (List KFieldDecl)) :
    runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs) = tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (__kayo_fn_field_decl_sigs_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_decl_sigs_raw_succ, field_decl_sigs_succ]

theorem field_decl_sigs_return_tag (__k : Nat) (fs : (List KFieldDecl)) (__out : kayo_field_decl_sigsOut)
    (__h : runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs) = .ok __out) :
    ∃ __v : (List FieldTy), __out = .ret_field_decl_sigs __v ∧ __kayo_fn_field_decl_sigs_fuel __k fs = .ok __v := by
  rw [field_decl_sigs_dispatch] at __h
  cases __r : __kayo_fn_field_decl_sigs_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_decl_sigs_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) :
    KayoProg.eval (__kayo_req_field_decl_sigs (ε := ε) fs) (runFuel kayo_field_decl_sigs_step __k) =
      match __kayo_fn_field_decl_sigs_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_decl_sigs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_decl_sigs_dispatch]
  cases __kayo_fn_field_decl_sigs_fuel __k fs <;> rfl

theorem field_decl_sigs_request_run (__k : Nat) (fs : (List KFieldDecl)) :
    KayoProg.run (__kayo_req_field_decl_sigs (ε := Empty) fs) (runFuel kayo_field_decl_sigs_step __k) = __kayo_fn_field_decl_sigs_fuel __k fs := by
  unfold KayoProg.run
  rw [field_decl_sigs_request_eval]
  cases __kayo_fn_field_decl_sigs_fuel __k fs <;> rfl


end KayoSpec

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


theorem hm_fresh_param_map_zero (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_fresh_param_map_fuel 0 tps pmap st = .timeout := rfl

theorem hm_fresh_param_map_raw_succ (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_fresh_param_map_step (__k + 1) (.call_hm_fresh_param_map tps pmap st) =
      tagOutcome kayo_hm_fresh_param_mapOut.ret_hm_fresh_param_map (KayoProg.run (__kayo_body_hm_fresh_param_map tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_fresh_param_map tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k) kayo_hm_fresh_param_mapOut.ret_hm_fresh_param_map

theorem hm_fresh_param_map_succ (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_fresh_param_map_fuel (__k + 1) tps pmap st = KayoProg.run (__kayo_body_hm_fresh_param_map tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k) := by
  unfold __kayo_fn_hm_fresh_param_map_fuel
  rw [hm_fresh_param_map_raw_succ]
  cases KayoProg.run (__kayo_body_hm_fresh_param_map tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k) <;> rfl

theorem hm_fresh_param_map_dispatch (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_fresh_param_map_step __k (.call_hm_fresh_param_map tps pmap st) = tagOutcome kayo_hm_fresh_param_mapOut.ret_hm_fresh_param_map (__kayo_fn_hm_fresh_param_map_fuel __k tps pmap st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_fresh_param_map_raw_succ, hm_fresh_param_map_succ]

theorem hm_fresh_param_map_return_tag (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_fresh_param_mapOut)
    (__h : runFuel kayo_hm_fresh_param_map_step __k (.call_hm_fresh_param_map tps pmap st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × HmState), __out = .ret_hm_fresh_param_map __v ∧ __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st = .ok __v := by
  rw [hm_fresh_param_map_dispatch] at __h
  cases __r : __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_fresh_param_map_request_eval {ε : Type} (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_fresh_param_map (ε := ε) tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k) =
      match __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_fresh_param_map KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_fresh_param_map_dispatch]
  cases __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st <;> rfl

theorem hm_fresh_param_map_request_run (__k : Nat) (tps : (List String)) (pmap : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_fresh_param_map (ε := Empty) tps pmap st) (runFuel kayo_hm_fresh_param_map_step __k) = __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st := by
  unfold KayoProg.run
  rw [hm_fresh_param_map_request_eval]
  cases __kayo_fn_hm_fresh_param_map_fuel __k tps pmap st <;> rfl


theorem sig_ty_zero (t : KType) (nats : (KayoMap String Int)) :
    __kayo_fn_sig_ty_fuel 0 t nats = .timeout := rfl

theorem sig_ty_raw_succ (__k : Nat) (t : KType) (nats : (KayoMap String Int)) :
    runFuel kayo_sig_ty_step (__k + 1) (.call_sig_ty t nats) =
      tagOutcome kayo_sig_tyOut.ret_sig_ty (KayoProg.run (__kayo_body_sig_ty t nats) (runFuel kayo_sig_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sig_ty t nats) (runFuel kayo_sig_ty_step __k) kayo_sig_tyOut.ret_sig_ty

theorem sig_ty_succ (__k : Nat) (t : KType) (nats : (KayoMap String Int)) :
    __kayo_fn_sig_ty_fuel (__k + 1) t nats = KayoProg.run (__kayo_body_sig_ty t nats) (runFuel kayo_sig_ty_step __k) := by
  unfold __kayo_fn_sig_ty_fuel
  rw [sig_ty_raw_succ]
  cases KayoProg.run (__kayo_body_sig_ty t nats) (runFuel kayo_sig_ty_step __k) <;> rfl

theorem sig_ty_dispatch (__k : Nat) (t : KType) (nats : (KayoMap String Int)) :
    runFuel kayo_sig_ty_step __k (.call_sig_ty t nats) = tagOutcome kayo_sig_tyOut.ret_sig_ty (__kayo_fn_sig_ty_fuel __k t nats) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sig_ty_raw_succ, sig_ty_succ]

theorem sig_ty_return_tag (__k : Nat) (t : KType) (nats : (KayoMap String Int)) (__out : kayo_sig_tyOut)
    (__h : runFuel kayo_sig_ty_step __k (.call_sig_ty t nats) = .ok __out) :
    ∃ __v : CoreTy, __out = .ret_sig_ty __v ∧ __kayo_fn_sig_ty_fuel __k t nats = .ok __v := by
  rw [sig_ty_dispatch] at __h
  cases __r : __kayo_fn_sig_ty_fuel __k t nats <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sig_ty_request_eval {ε : Type} (__k : Nat) (t : KType) (nats : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_sig_ty (ε := ε) t nats) (runFuel kayo_sig_ty_step __k) =
      match __kayo_fn_sig_ty_fuel __k t nats with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sig_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sig_ty_dispatch]
  cases __kayo_fn_sig_ty_fuel __k t nats <;> rfl

theorem sig_ty_request_run (__k : Nat) (t : KType) (nats : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_sig_ty (ε := Empty) t nats) (runFuel kayo_sig_ty_step __k) = __kayo_fn_sig_ty_fuel __k t nats := by
  unfold KayoProg.run
  rw [sig_ty_request_eval]
  cases __kayo_fn_sig_ty_fuel __k t nats <;> rfl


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


theorem hm_subst_params_zero (t : KType) (pmap : (KayoMap String KType)) :
    __kayo_fn_hm_subst_params_fuel 0 t pmap = .timeout := rfl

theorem hm_subst_params_raw_succ (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) :
    runFuel kayo_hm_subst_params_step (__k + 1) (.call_hm_subst_params t pmap) =
      tagOutcome kayo_hm_subst_paramsOut.ret_hm_subst_params (KayoProg.run (__kayo_body_hm_subst_params t pmap) (runFuel kayo_hm_subst_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_subst_params t pmap) (runFuel kayo_hm_subst_params_step __k) kayo_hm_subst_paramsOut.ret_hm_subst_params

theorem hm_subst_params_succ (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) :
    __kayo_fn_hm_subst_params_fuel (__k + 1) t pmap = KayoProg.run (__kayo_body_hm_subst_params t pmap) (runFuel kayo_hm_subst_params_step __k) := by
  unfold __kayo_fn_hm_subst_params_fuel
  rw [hm_subst_params_raw_succ]
  cases KayoProg.run (__kayo_body_hm_subst_params t pmap) (runFuel kayo_hm_subst_params_step __k) <;> rfl

theorem hm_subst_params_dispatch (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) :
    runFuel kayo_hm_subst_params_step __k (.call_hm_subst_params t pmap) = tagOutcome kayo_hm_subst_paramsOut.ret_hm_subst_params (__kayo_fn_hm_subst_params_fuel __k t pmap) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_subst_params_raw_succ, hm_subst_params_succ]

theorem hm_subst_params_return_tag (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) (__out : kayo_hm_subst_paramsOut)
    (__h : runFuel kayo_hm_subst_params_step __k (.call_hm_subst_params t pmap) = .ok __out) :
    ∃ __v : KType, __out = .ret_hm_subst_params __v ∧ __kayo_fn_hm_subst_params_fuel __k t pmap = .ok __v := by
  rw [hm_subst_params_dispatch] at __h
  cases __r : __kayo_fn_hm_subst_params_fuel __k t pmap <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_subst_params_request_eval {ε : Type} (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_subst_params (ε := ε) t pmap) (runFuel kayo_hm_subst_params_step __k) =
      match __kayo_fn_hm_subst_params_fuel __k t pmap with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_subst_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_subst_params_dispatch]
  cases __kayo_fn_hm_subst_params_fuel __k t pmap <;> rfl

theorem hm_subst_params_request_run (__k : Nat) (t : KType) (pmap : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_subst_params (ε := Empty) t pmap) (runFuel kayo_hm_subst_params_step __k) = __kayo_fn_hm_subst_params_fuel __k t pmap := by
  unfold KayoProg.run
  rw [hm_subst_params_request_eval]
  cases __kayo_fn_hm_subst_params_fuel __k t pmap <;> rfl


end KayoSpec

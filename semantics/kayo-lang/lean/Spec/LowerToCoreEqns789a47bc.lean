module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_resolve_zero (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_resolve_fuel 0 t subst = .timeout := rfl

theorem hm_resolve_raw_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_resolve_step (__k + 1) (.call_hm_resolve t subst) =
      tagOutcome kayo_hm_resolveOut.ret_hm_resolve (KayoProg.run (__kayo_body_hm_resolve t subst) (runFuel kayo_hm_resolve_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_resolve t subst) (runFuel kayo_hm_resolve_step __k) kayo_hm_resolveOut.ret_hm_resolve

theorem hm_resolve_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_resolve_fuel (__k + 1) t subst = KayoProg.run (__kayo_body_hm_resolve t subst) (runFuel kayo_hm_resolve_step __k) := by
  unfold __kayo_fn_hm_resolve_fuel
  rw [hm_resolve_raw_succ]
  cases KayoProg.run (__kayo_body_hm_resolve t subst) (runFuel kayo_hm_resolve_step __k) <;> rfl

theorem hm_resolve_dispatch (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_resolve_step __k (.call_hm_resolve t subst) = tagOutcome kayo_hm_resolveOut.ret_hm_resolve (__kayo_fn_hm_resolve_fuel __k t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_resolve_raw_succ, hm_resolve_succ]

theorem hm_resolve_return_tag (__k : Nat) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_hm_resolveOut)
    (__h : runFuel kayo_hm_resolve_step __k (.call_hm_resolve t subst) = .ok __out) :
    ∃ __v : KType, __out = .ret_hm_resolve __v ∧ __kayo_fn_hm_resolve_fuel __k t subst = .ok __v := by
  rw [hm_resolve_dispatch] at __h
  cases __r : __kayo_fn_hm_resolve_fuel __k t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_resolve_request_eval {ε : Type} (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_resolve (ε := ε) t subst) (runFuel kayo_hm_resolve_step __k) =
      match __kayo_fn_hm_resolve_fuel __k t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_resolve KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_resolve_dispatch]
  cases __kayo_fn_hm_resolve_fuel __k t subst <;> rfl

theorem hm_resolve_request_run (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_resolve (ε := Empty) t subst) (runFuel kayo_hm_resolve_step __k) = __kayo_fn_hm_resolve_fuel __k t subst := by
  unfold KayoProg.run
  rw [hm_resolve_request_eval]
  cases __kayo_fn_hm_resolve_fuel __k t subst <;> rfl


theorem pair_ty_zero (xs : (List CoreTy)) :
    __kayo_fn_pair_ty_fuel 0 xs = .timeout := rfl

theorem pair_ty_raw_succ (__k : Nat) (xs : (List CoreTy)) :
    runFuel kayo_pair_ty_step (__k + 1) (.call_pair_ty xs) =
      tagOutcome kayo_pair_tyOut.ret_pair_ty (KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) kayo_pair_tyOut.ret_pair_ty

theorem pair_ty_succ (__k : Nat) (xs : (List CoreTy)) :
    __kayo_fn_pair_ty_fuel (__k + 1) xs = KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) := by
  unfold __kayo_fn_pair_ty_fuel
  rw [pair_ty_raw_succ]
  cases KayoProg.run (__kayo_body_pair_ty xs) (runFuel kayo_pair_ty_step __k) <;> rfl

theorem pair_ty_dispatch (__k : Nat) (xs : (List CoreTy)) :
    runFuel kayo_pair_ty_step __k (.call_pair_ty xs) = tagOutcome kayo_pair_tyOut.ret_pair_ty (__kayo_fn_pair_ty_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pair_ty_raw_succ, pair_ty_succ]

theorem pair_ty_return_tag (__k : Nat) (xs : (List CoreTy)) (__out : kayo_pair_tyOut)
    (__h : runFuel kayo_pair_ty_step __k (.call_pair_ty xs) = .ok __out) :
    ∃ __v : CoreTy, __out = .ret_pair_ty __v ∧ __kayo_fn_pair_ty_fuel __k xs = .ok __v := by
  rw [pair_ty_dispatch] at __h
  cases __r : __kayo_fn_pair_ty_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pair_ty_request_eval {ε : Type} (__k : Nat) (xs : (List CoreTy)) :
    KayoProg.eval (__kayo_req_pair_ty (ε := ε) xs) (runFuel kayo_pair_ty_step __k) =
      match __kayo_fn_pair_ty_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pair_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pair_ty_dispatch]
  cases __kayo_fn_pair_ty_fuel __k xs <;> rfl

theorem pair_ty_request_run (__k : Nat) (xs : (List CoreTy)) :
    KayoProg.run (__kayo_req_pair_ty (ε := Empty) xs) (runFuel kayo_pair_ty_step __k) = __kayo_fn_pair_ty_fuel __k xs := by
  unfold KayoProg.run
  rw [pair_ty_request_eval]
  cases __kayo_fn_pair_ty_fuel __k xs <;> rfl


end KayoSpec

module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sig_ty_zero (t : KType) :
    __kayo_fn_sig_ty_fuel 0 t = .timeout := rfl

theorem sig_ty_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_sig_ty_step (__k + 1) (.call_sig_ty t) =
      tagOutcome kayo_sig_tyOut.ret_sig_ty (KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) kayo_sig_tyOut.ret_sig_ty

theorem sig_ty_succ (__k : Nat) (t : KType) :
    __kayo_fn_sig_ty_fuel (__k + 1) t = KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) := by
  unfold __kayo_fn_sig_ty_fuel
  rw [sig_ty_raw_succ]
  cases KayoProg.run (__kayo_body_sig_ty t) (runFuel kayo_sig_ty_step __k) <;> rfl

theorem sig_ty_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_sig_ty_step __k (.call_sig_ty t) = tagOutcome kayo_sig_tyOut.ret_sig_ty (__kayo_fn_sig_ty_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sig_ty_raw_succ, sig_ty_succ]

theorem sig_ty_return_tag (__k : Nat) (t : KType) (__out : kayo_sig_tyOut)
    (__h : runFuel kayo_sig_ty_step __k (.call_sig_ty t) = .ok __out) :
    ∃ __v : CoreTy, __out = .ret_sig_ty __v ∧ __kayo_fn_sig_ty_fuel __k t = .ok __v := by
  rw [sig_ty_dispatch] at __h
  cases __r : __kayo_fn_sig_ty_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sig_ty_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_sig_ty (ε := ε) t) (runFuel kayo_sig_ty_step __k) =
      match __kayo_fn_sig_ty_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sig_ty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sig_ty_dispatch]
  cases __kayo_fn_sig_ty_fuel __k t <;> rfl

theorem sig_ty_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_sig_ty (ε := Empty) t) (runFuel kayo_sig_ty_step __k) = __kayo_fn_sig_ty_fuel __k t := by
  unfold KayoProg.run
  rw [sig_ty_request_eval]
  cases __kayo_fn_sig_ty_fuel __k t <;> rfl


end KayoSpec

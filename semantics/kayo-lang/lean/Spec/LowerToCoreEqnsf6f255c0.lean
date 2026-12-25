module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec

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

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_type_apps_zero (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel 0 t acc = .timeout := rfl

theorem v2_type_apps_raw_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step (__k + 1) (.call_v2_type_apps t acc) =
      tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) kayo_v2_type_appsOut.ret_v2_type_apps

theorem v2_type_apps_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) := by
  unfold __kayo_fn_v2_type_apps_fuel
  rw [v2_type_apps_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) <;> rfl

theorem v2_type_apps_dispatch (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (__kayo_fn_v2_type_apps_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_apps_raw_succ, v2_type_apps_succ]

theorem v2_type_apps_return_tag (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) (__out : kayo_v2_type_appsOut)
    (__h : runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = .ok __out) :
    ∃ __v : (List (String × (List KType))), __out = .ret_v2_type_apps __v ∧ __kayo_fn_v2_type_apps_fuel __k t acc = .ok __v := by
  rw [v2_type_apps_dispatch] at __h
  cases __r : __kayo_fn_v2_type_apps_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_apps_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_type_apps (ε := ε) t acc) (runFuel kayo_v2_type_apps_step __k) =
      match __kayo_fn_v2_type_apps_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_apps KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_apps_dispatch]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl

theorem v2_type_apps_request_run (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_type_apps (ε := Empty) t acc) (runFuel kayo_v2_type_apps_step __k) = __kayo_fn_v2_type_apps_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_apps_request_eval]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl


end KayoSpec

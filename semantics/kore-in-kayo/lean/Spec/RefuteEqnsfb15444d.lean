module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_open_apps_zero (p : KorePattern) :
    __kayo_fn_rf_open_apps_fuel 0 p = .timeout := rfl

theorem rf_open_apps_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_open_apps_step (__k + 1) (.call_rf_open_apps p) =
      tagOutcome kayo_rf_open_appsOut.ret_rf_open_apps (KayoProg.run (__kayo_body_rf_open_apps p) (runFuel kayo_rf_open_apps_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_open_apps p) (runFuel kayo_rf_open_apps_step __k) kayo_rf_open_appsOut.ret_rf_open_apps

theorem rf_open_apps_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_open_apps_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_open_apps p) (runFuel kayo_rf_open_apps_step __k) := by
  unfold __kayo_fn_rf_open_apps_fuel
  rw [rf_open_apps_raw_succ]
  cases KayoProg.run (__kayo_body_rf_open_apps p) (runFuel kayo_rf_open_apps_step __k) <;> rfl

theorem rf_open_apps_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_open_apps_step __k (.call_rf_open_apps p) = tagOutcome kayo_rf_open_appsOut.ret_rf_open_apps (__kayo_fn_rf_open_apps_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_open_apps_raw_succ, rf_open_apps_succ]

theorem rf_open_apps_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_open_appsOut)
    (__h : runFuel kayo_rf_open_apps_step __k (.call_rf_open_apps p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_rf_open_apps __v ∧ __kayo_fn_rf_open_apps_fuel __k p = .ok __v := by
  rw [rf_open_apps_dispatch] at __h
  cases __r : __kayo_fn_rf_open_apps_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_open_apps_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_open_apps (ε := ε) p) (runFuel kayo_rf_open_apps_step __k) =
      match __kayo_fn_rf_open_apps_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_open_apps KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_open_apps_dispatch]
  cases __kayo_fn_rf_open_apps_fuel __k p <;> rfl

theorem rf_open_apps_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_open_apps (ε := Empty) p) (runFuel kayo_rf_open_apps_step __k) = __kayo_fn_rf_open_apps_fuel __k p := by
  unfold KayoProg.run
  rw [rf_open_apps_request_eval]
  cases __kayo_fn_rf_open_apps_fuel __k p <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem ordered_consts_zero (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_ordered_consts_fuel 0 mods = .timeout := rfl

theorem ordered_consts_raw_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_ordered_consts_step (__k + 1) (.call_ordered_consts mods) =
      tagOutcome kayo_ordered_constsOut.ret_ordered_consts (KayoProg.run (__kayo_body_ordered_consts mods) (runFuel kayo_ordered_consts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ordered_consts mods) (runFuel kayo_ordered_consts_step __k) kayo_ordered_constsOut.ret_ordered_consts

theorem ordered_consts_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_ordered_consts_fuel (__k + 1) mods = KayoProg.run (__kayo_body_ordered_consts mods) (runFuel kayo_ordered_consts_step __k) := by
  unfold __kayo_fn_ordered_consts_fuel
  rw [ordered_consts_raw_succ]
  cases KayoProg.run (__kayo_body_ordered_consts mods) (runFuel kayo_ordered_consts_step __k) <;> rfl

theorem ordered_consts_dispatch (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_ordered_consts_step __k (.call_ordered_consts mods) = tagOutcome kayo_ordered_constsOut.ret_ordered_consts (__kayo_fn_ordered_consts_fuel __k mods) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ordered_consts_raw_succ, ordered_consts_succ]

theorem ordered_consts_return_tag (__k : Nat) (mods : (List (String × (List KTopItem)))) (__out : kayo_ordered_constsOut)
    (__h : runFuel kayo_ordered_consts_step __k (.call_ordered_consts mods) = .ok __out) :
    ∃ __v : (Except String (List (String × (KTopItem × (KayoMap String String))))), __out = .ret_ordered_consts __v ∧ __kayo_fn_ordered_consts_fuel __k mods = .ok __v := by
  rw [ordered_consts_dispatch] at __h
  cases __r : __kayo_fn_ordered_consts_fuel __k mods <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ordered_consts_request_eval {ε : Type} (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.eval (__kayo_req_ordered_consts (ε := ε) mods) (runFuel kayo_ordered_consts_step __k) =
      match __kayo_fn_ordered_consts_fuel __k mods with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ordered_consts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ordered_consts_dispatch]
  cases __kayo_fn_ordered_consts_fuel __k mods <;> rfl

theorem ordered_consts_request_run (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.run (__kayo_req_ordered_consts (ε := Empty) mods) (runFuel kayo_ordered_consts_step __k) = __kayo_fn_ordered_consts_fuel __k mods := by
  unfold KayoProg.run
  rw [ordered_consts_request_eval]
  cases __kayo_fn_ordered_consts_fuel __k mods <;> rfl


end KayoSpec

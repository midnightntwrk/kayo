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

theorem merge_wanted_zero (want : (List KType)) (tys : (List KType)) :
    __kayo_fn_merge_wanted_fuel 0 want tys = .timeout := rfl

theorem merge_wanted_raw_succ (__k : Nat) (want : (List KType)) (tys : (List KType)) :
    runFuel kayo_merge_wanted_step (__k + 1) (.call_merge_wanted want tys) =
      tagOutcome kayo_merge_wantedOut.ret_merge_wanted (KayoProg.run (__kayo_body_merge_wanted want tys) (runFuel kayo_merge_wanted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_wanted want tys) (runFuel kayo_merge_wanted_step __k) kayo_merge_wantedOut.ret_merge_wanted

theorem merge_wanted_succ (__k : Nat) (want : (List KType)) (tys : (List KType)) :
    __kayo_fn_merge_wanted_fuel (__k + 1) want tys = KayoProg.run (__kayo_body_merge_wanted want tys) (runFuel kayo_merge_wanted_step __k) := by
  unfold __kayo_fn_merge_wanted_fuel
  rw [merge_wanted_raw_succ]
  cases KayoProg.run (__kayo_body_merge_wanted want tys) (runFuel kayo_merge_wanted_step __k) <;> rfl

theorem merge_wanted_dispatch (__k : Nat) (want : (List KType)) (tys : (List KType)) :
    runFuel kayo_merge_wanted_step __k (.call_merge_wanted want tys) = tagOutcome kayo_merge_wantedOut.ret_merge_wanted (__kayo_fn_merge_wanted_fuel __k want tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_wanted_raw_succ, merge_wanted_succ]

theorem merge_wanted_return_tag (__k : Nat) (want : (List KType)) (tys : (List KType)) (__out : kayo_merge_wantedOut)
    (__h : runFuel kayo_merge_wanted_step __k (.call_merge_wanted want tys) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_merge_wanted __v ∧ __kayo_fn_merge_wanted_fuel __k want tys = .ok __v := by
  rw [merge_wanted_dispatch] at __h
  cases __r : __kayo_fn_merge_wanted_fuel __k want tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_wanted_request_eval {ε : Type} (__k : Nat) (want : (List KType)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_merge_wanted (ε := ε) want tys) (runFuel kayo_merge_wanted_step __k) =
      match __kayo_fn_merge_wanted_fuel __k want tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_wanted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_wanted_dispatch]
  cases __kayo_fn_merge_wanted_fuel __k want tys <;> rfl

theorem merge_wanted_request_run (__k : Nat) (want : (List KType)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_merge_wanted (ε := Empty) want tys) (runFuel kayo_merge_wanted_step __k) = __kayo_fn_merge_wanted_fuel __k want tys := by
  unfold KayoProg.run
  rw [merge_wanted_request_eval]
  cases __kayo_fn_merge_wanted_fuel __k want tys <;> rfl


end KayoSpec

module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem replace_any_with_conflict_zero (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel 0 t = .timeout := rfl

theorem replace_any_with_conflict_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step (__k + 1) (.call_replace_any_with_conflict t) =
      tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict

theorem replace_any_with_conflict_succ (__k : Nat) (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel (__k + 1) t = KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) := by
  unfold __kayo_fn_replace_any_with_conflict_fuel
  rw [replace_any_with_conflict_raw_succ]
  cases KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) <;> rfl

theorem replace_any_with_conflict_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (__kayo_fn_replace_any_with_conflict_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_any_with_conflict_raw_succ, replace_any_with_conflict_succ]

theorem replace_any_with_conflict_return_tag (__k : Nat) (t : KType) (__out : kayo_replace_any_with_conflictOut)
    (__h : runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = .ok __out) :
    ∃ __v : KType, __out = .ret_replace_any_with_conflict __v ∧ __kayo_fn_replace_any_with_conflict_fuel __k t = .ok __v := by
  rw [replace_any_with_conflict_dispatch] at __h
  cases __r : __kayo_fn_replace_any_with_conflict_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_any_with_conflict_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_replace_any_with_conflict (ε := ε) t) (runFuel kayo_replace_any_with_conflict_step __k) =
      match __kayo_fn_replace_any_with_conflict_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_any_with_conflict KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_any_with_conflict_dispatch]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl

theorem replace_any_with_conflict_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_replace_any_with_conflict (ε := Empty) t) (runFuel kayo_replace_any_with_conflict_step __k) = __kayo_fn_replace_any_with_conflict_fuel __k t := by
  unfold KayoProg.run
  rw [replace_any_with_conflict_request_eval]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl


end KayoSpec

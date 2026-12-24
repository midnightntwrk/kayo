module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_comparisons_zero (p : KorePattern) :
    __kayo_fn_rf_comparisons_fuel 0 p = .timeout := rfl

theorem rf_comparisons_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_comparisons_step (__k + 1) (.call_rf_comparisons p) =
      tagOutcome kayo_rf_comparisonsOut.ret_rf_comparisons (KayoProg.run (__kayo_body_rf_comparisons p) (runFuel kayo_rf_comparisons_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_comparisons p) (runFuel kayo_rf_comparisons_step __k) kayo_rf_comparisonsOut.ret_rf_comparisons

theorem rf_comparisons_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_comparisons_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_comparisons p) (runFuel kayo_rf_comparisons_step __k) := by
  unfold __kayo_fn_rf_comparisons_fuel
  rw [rf_comparisons_raw_succ]
  cases KayoProg.run (__kayo_body_rf_comparisons p) (runFuel kayo_rf_comparisons_step __k) <;> rfl

theorem rf_comparisons_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_comparisons_step __k (.call_rf_comparisons p) = tagOutcome kayo_rf_comparisonsOut.ret_rf_comparisons (__kayo_fn_rf_comparisons_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_comparisons_raw_succ, rf_comparisons_succ]

theorem rf_comparisons_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_comparisonsOut)
    (__h : runFuel kayo_rf_comparisons_step __k (.call_rf_comparisons p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_comparisons __v ∧ __kayo_fn_rf_comparisons_fuel __k p = .ok __v := by
  rw [rf_comparisons_dispatch] at __h
  cases __r : __kayo_fn_rf_comparisons_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_comparisons_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_comparisons (ε := ε) p) (runFuel kayo_rf_comparisons_step __k) =
      match __kayo_fn_rf_comparisons_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_comparisons KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_comparisons_dispatch]
  cases __kayo_fn_rf_comparisons_fuel __k p <;> rfl

theorem rf_comparisons_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_comparisons (ε := Empty) p) (runFuel kayo_rf_comparisons_step __k) = __kayo_fn_rf_comparisons_fuel __k p := by
  unfold KayoProg.run
  rw [rf_comparisons_request_eval]
  cases __kayo_fn_rf_comparisons_fuel __k p <;> rfl


end KayoSpec

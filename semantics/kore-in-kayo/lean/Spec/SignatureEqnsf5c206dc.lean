module
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem references_zero (p : KorePattern) :
    __kayo_fn_references_fuel 0 p = .timeout := rfl

theorem references_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_references_step (__k + 1) (.call_references p) =
      tagOutcome kayo_referencesOut.ret_references (KayoProg.run (__kayo_body_references p) (runFuel kayo_references_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_references p) (runFuel kayo_references_step __k) kayo_referencesOut.ret_references

theorem references_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_references_fuel (__k + 1) p = KayoProg.run (__kayo_body_references p) (runFuel kayo_references_step __k) := by
  unfold __kayo_fn_references_fuel
  rw [references_raw_succ]
  cases KayoProg.run (__kayo_body_references p) (runFuel kayo_references_step __k) <;> rfl

theorem references_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_references_step __k (.call_references p) = tagOutcome kayo_referencesOut.ret_references (__kayo_fn_references_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [references_raw_succ, references_succ]

theorem references_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_referencesOut)
    (__h : runFuel kayo_references_step __k (.call_references p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_references __v ∧ __kayo_fn_references_fuel __k p = .ok __v := by
  rw [references_dispatch] at __h
  cases __r : __kayo_fn_references_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem references_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_references (ε := ε) p) (runFuel kayo_references_step __k) =
      match __kayo_fn_references_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_references KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, references_dispatch]
  cases __kayo_fn_references_fuel __k p <;> rfl

theorem references_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_references (ε := Empty) p) (runFuel kayo_references_step __k) = __kayo_fn_references_fuel __k p := by
  unfold KayoProg.run
  rw [references_request_eval]
  cases __kayo_fn_references_fuel __k p <;> rfl


end KayoSpec

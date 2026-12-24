module
public import Spec.Rulings

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem conditioned_zero (p : KorePattern) :
    __kayo_fn_conditioned_fuel 0 p = .timeout := rfl

theorem conditioned_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_conditioned_step (__k + 1) (.call_conditioned p) =
      tagOutcome kayo_conditionedOut.ret_conditioned (KayoProg.run (__kayo_body_conditioned p) (runFuel kayo_conditioned_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conditioned p) (runFuel kayo_conditioned_step __k) kayo_conditionedOut.ret_conditioned

theorem conditioned_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_conditioned_fuel (__k + 1) p = KayoProg.run (__kayo_body_conditioned p) (runFuel kayo_conditioned_step __k) := by
  unfold __kayo_fn_conditioned_fuel
  rw [conditioned_raw_succ]
  cases KayoProg.run (__kayo_body_conditioned p) (runFuel kayo_conditioned_step __k) <;> rfl

theorem conditioned_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_conditioned_step __k (.call_conditioned p) = tagOutcome kayo_conditionedOut.ret_conditioned (__kayo_fn_conditioned_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conditioned_raw_succ, conditioned_succ]

theorem conditioned_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_conditionedOut)
    (__h : runFuel kayo_conditioned_step __k (.call_conditioned p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conditioned __v ∧ __kayo_fn_conditioned_fuel __k p = .ok __v := by
  rw [conditioned_dispatch] at __h
  cases __r : __kayo_fn_conditioned_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conditioned_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_conditioned (ε := ε) p) (runFuel kayo_conditioned_step __k) =
      match __kayo_fn_conditioned_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conditioned KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conditioned_dispatch]
  cases __kayo_fn_conditioned_fuel __k p <;> rfl

theorem conditioned_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_conditioned (ε := Empty) p) (runFuel kayo_conditioned_step __k) = __kayo_fn_conditioned_fuel __k p := by
  unfold KayoProg.run
  rw [conditioned_request_eval]
  cases __kayo_fn_conditioned_fuel __k p <;> rfl


end KayoSpec

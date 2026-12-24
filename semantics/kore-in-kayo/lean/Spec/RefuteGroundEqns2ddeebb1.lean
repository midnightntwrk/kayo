module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_generators_zero (bound : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_gk_generators_fuel 0 bound p = .timeout := rfl

theorem gk_generators_raw_succ (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_gk_generators_step (__k + 1) (.call_gk_generators bound p) =
      tagOutcome kayo_gk_generatorsOut.ret_gk_generators (KayoProg.run (__kayo_body_gk_generators bound p) (runFuel kayo_gk_generators_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_generators bound p) (runFuel kayo_gk_generators_step __k) kayo_gk_generatorsOut.ret_gk_generators

theorem gk_generators_succ (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_gk_generators_fuel (__k + 1) bound p = KayoProg.run (__kayo_body_gk_generators bound p) (runFuel kayo_gk_generators_step __k) := by
  unfold __kayo_fn_gk_generators_fuel
  rw [gk_generators_raw_succ]
  cases KayoProg.run (__kayo_body_gk_generators bound p) (runFuel kayo_gk_generators_step __k) <;> rfl

theorem gk_generators_dispatch (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_gk_generators_step __k (.call_gk_generators bound p) = tagOutcome kayo_gk_generatorsOut.ret_gk_generators (__kayo_fn_gk_generators_fuel __k bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_generators_raw_succ, gk_generators_succ]

theorem gk_generators_return_tag (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) (__out : kayo_gk_generatorsOut)
    (__h : runFuel kayo_gk_generators_step __k (.call_gk_generators bound p) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_gk_generators __v ∧ __kayo_fn_gk_generators_fuel __k bound p = .ok __v := by
  rw [gk_generators_dispatch] at __h
  cases __r : __kayo_fn_gk_generators_fuel __k bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_generators_request_eval {ε : Type} (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_generators (ε := ε) bound p) (runFuel kayo_gk_generators_step __k) =
      match __kayo_fn_gk_generators_fuel __k bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_generators KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_generators_dispatch]
  cases __kayo_fn_gk_generators_fuel __k bound p <;> rfl

theorem gk_generators_request_run (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_generators (ε := Empty) bound p) (runFuel kayo_gk_generators_step __k) = __kayo_fn_gk_generators_fuel __k bound p := by
  unfold KayoProg.run
  rw [gk_generators_request_eval]
  cases __kayo_fn_gk_generators_fuel __k bound p <;> rfl


end KayoSpec

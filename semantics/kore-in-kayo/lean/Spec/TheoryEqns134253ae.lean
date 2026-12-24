module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem size_claim_zero (p : KorePattern) :
    __kayo_fn_size_claim_fuel 0 p = .timeout := rfl

theorem size_claim_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_size_claim_step (__k + 1) (.call_size_claim p) =
      tagOutcome kayo_size_claimOut.ret_size_claim (KayoProg.run (__kayo_body_size_claim p) (runFuel kayo_size_claim_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_size_claim p) (runFuel kayo_size_claim_step __k) kayo_size_claimOut.ret_size_claim

theorem size_claim_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_size_claim_fuel (__k + 1) p = KayoProg.run (__kayo_body_size_claim p) (runFuel kayo_size_claim_step __k) := by
  unfold __kayo_fn_size_claim_fuel
  rw [size_claim_raw_succ]
  cases KayoProg.run (__kayo_body_size_claim p) (runFuel kayo_size_claim_step __k) <;> rfl

theorem size_claim_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_size_claim_step __k (.call_size_claim p) = tagOutcome kayo_size_claimOut.ret_size_claim (__kayo_fn_size_claim_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [size_claim_raw_succ, size_claim_succ]

theorem size_claim_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_size_claimOut)
    (__h : runFuel kayo_size_claim_step __k (.call_size_claim p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_size_claim __v ∧ __kayo_fn_size_claim_fuel __k p = .ok __v := by
  rw [size_claim_dispatch] at __h
  cases __r : __kayo_fn_size_claim_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem size_claim_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_size_claim (ε := ε) p) (runFuel kayo_size_claim_step __k) =
      match __kayo_fn_size_claim_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_size_claim KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, size_claim_dispatch]
  cases __kayo_fn_size_claim_fuel __k p <;> rfl

theorem size_claim_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_size_claim (ε := Empty) p) (runFuel kayo_size_claim_step __k) = __kayo_fn_size_claim_fuel __k p := by
  unfold KayoProg.run
  rw [size_claim_request_eval]
  cases __kayo_fn_size_claim_fuel __k p <;> rfl


end KayoSpec

module
public import Spec.Loose

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem unbound_body_zero (p : KorePattern) :
    __kayo_fn_unbound_body_fuel 0 p = .timeout := rfl

theorem unbound_body_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_unbound_body_step (__k + 1) (.call_unbound_body p) =
      tagOutcome kayo_unbound_bodyOut.ret_unbound_body (KayoProg.run (__kayo_body_unbound_body p) (runFuel kayo_unbound_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unbound_body p) (runFuel kayo_unbound_body_step __k) kayo_unbound_bodyOut.ret_unbound_body

theorem unbound_body_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_unbound_body_fuel (__k + 1) p = KayoProg.run (__kayo_body_unbound_body p) (runFuel kayo_unbound_body_step __k) := by
  unfold __kayo_fn_unbound_body_fuel
  rw [unbound_body_raw_succ]
  cases KayoProg.run (__kayo_body_unbound_body p) (runFuel kayo_unbound_body_step __k) <;> rfl

theorem unbound_body_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_unbound_body_step __k (.call_unbound_body p) = tagOutcome kayo_unbound_bodyOut.ret_unbound_body (__kayo_fn_unbound_body_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unbound_body_raw_succ, unbound_body_succ]

theorem unbound_body_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_unbound_bodyOut)
    (__h : runFuel kayo_unbound_body_step __k (.call_unbound_body p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_unbound_body __v ∧ __kayo_fn_unbound_body_fuel __k p = .ok __v := by
  rw [unbound_body_dispatch] at __h
  cases __r : __kayo_fn_unbound_body_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unbound_body_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unbound_body (ε := ε) p) (runFuel kayo_unbound_body_step __k) =
      match __kayo_fn_unbound_body_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unbound_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unbound_body_dispatch]
  cases __kayo_fn_unbound_body_fuel __k p <;> rfl

theorem unbound_body_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_unbound_body (ε := Empty) p) (runFuel kayo_unbound_body_step __k) = __kayo_fn_unbound_body_fuel __k p := by
  unfold KayoProg.run
  rw [unbound_body_request_eval]
  cases __kayo_fn_unbound_body_fuel __k p <;> rfl


end KayoSpec

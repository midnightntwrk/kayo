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

theorem resolve_bound_zero (p : KGenericParam) (cs : NatScope) :
    __kayo_fn_resolve_bound_fuel 0 p cs = .timeout := rfl

theorem resolve_bound_raw_succ (__k : Nat) (p : KGenericParam) (cs : NatScope) :
    runFuel kayo_resolve_bound_step (__k + 1) (.call_resolve_bound p cs) =
      tagOutcome kayo_resolve_boundOut.ret_resolve_bound (KayoProg.run (__kayo_body_resolve_bound p cs) (runFuel kayo_resolve_bound_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_bound p cs) (runFuel kayo_resolve_bound_step __k) kayo_resolve_boundOut.ret_resolve_bound

theorem resolve_bound_succ (__k : Nat) (p : KGenericParam) (cs : NatScope) :
    __kayo_fn_resolve_bound_fuel (__k + 1) p cs = KayoProg.run (__kayo_body_resolve_bound p cs) (runFuel kayo_resolve_bound_step __k) := by
  unfold __kayo_fn_resolve_bound_fuel
  rw [resolve_bound_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_bound p cs) (runFuel kayo_resolve_bound_step __k) <;> rfl

theorem resolve_bound_dispatch (__k : Nat) (p : KGenericParam) (cs : NatScope) :
    runFuel kayo_resolve_bound_step __k (.call_resolve_bound p cs) = tagOutcome kayo_resolve_boundOut.ret_resolve_bound (__kayo_fn_resolve_bound_fuel __k p cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_bound_raw_succ, resolve_bound_succ]

theorem resolve_bound_return_tag (__k : Nat) (p : KGenericParam) (cs : NatScope) (__out : kayo_resolve_boundOut)
    (__h : runFuel kayo_resolve_bound_step __k (.call_resolve_bound p cs) = .ok __out) :
    ∃ __v : (Except String KGenericParam), __out = .ret_resolve_bound __v ∧ __kayo_fn_resolve_bound_fuel __k p cs = .ok __v := by
  rw [resolve_bound_dispatch] at __h
  cases __r : __kayo_fn_resolve_bound_fuel __k p cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_bound_request_eval {ε : Type} (__k : Nat) (p : KGenericParam) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_bound (ε := ε) p cs) (runFuel kayo_resolve_bound_step __k) =
      match __kayo_fn_resolve_bound_fuel __k p cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_bound KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_bound_dispatch]
  cases __kayo_fn_resolve_bound_fuel __k p cs <;> rfl

theorem resolve_bound_request_run (__k : Nat) (p : KGenericParam) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_bound (ε := Empty) p cs) (runFuel kayo_resolve_bound_step __k) = __kayo_fn_resolve_bound_fuel __k p cs := by
  unfold KayoProg.run
  rw [resolve_bound_request_eval]
  cases __kayo_fn_resolve_bound_fuel __k p cs <;> rfl


end KayoSpec

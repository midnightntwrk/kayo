module
public import EarleySpec.Nullable

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec

theorem nullable_fixpoint_zero (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    __kayo_fn_nullable_fixpoint_fuel 0 prods nulls fuel = .timeout := rfl

theorem nullable_fixpoint_raw_succ (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    runFuel kayo_nullable_fixpoint_step (__k + 1) (.call_nullable_fixpoint prods nulls fuel) =
      tagOutcome kayo_nullable_fixpointOut.ret_nullable_fixpoint (KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k) kayo_nullable_fixpointOut.ret_nullable_fixpoint

theorem nullable_fixpoint_succ (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    __kayo_fn_nullable_fixpoint_fuel (__k + 1) prods nulls fuel = KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k) := by
  unfold __kayo_fn_nullable_fixpoint_fuel
  rw [nullable_fixpoint_raw_succ]
  cases KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k) <;> rfl

theorem nullable_fixpoint_dispatch (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    runFuel kayo_nullable_fixpoint_step __k (.call_nullable_fixpoint prods nulls fuel) = tagOutcome kayo_nullable_fixpointOut.ret_nullable_fixpoint (__kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [nullable_fixpoint_raw_succ, nullable_fixpoint_succ]

theorem nullable_fixpoint_return_tag (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) (__out : kayo_nullable_fixpointOut)
    (__h : runFuel kayo_nullable_fixpoint_step __k (.call_nullable_fixpoint prods nulls fuel) = .ok __out) :
    ∃ __v : (KayoSet Int), __out = .ret_nullable_fixpoint __v ∧ __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel = .ok __v := by
  rw [nullable_fixpoint_dispatch] at __h
  cases __r : __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem nullable_fixpoint_request_eval {ε : Type} (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_nullable_fixpoint (ε := ε) prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k) =
      match __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_nullable_fixpoint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, nullable_fixpoint_dispatch]
  cases __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel <;> rfl

theorem nullable_fixpoint_request_run (__k : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_nullable_fixpoint (ε := Empty) prods nulls fuel) (runFuel kayo_nullable_fixpoint_step __k) = __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel := by
  unfold KayoProg.run
  rw [nullable_fixpoint_request_eval]
  cases __kayo_fn_nullable_fixpoint_fuel __k prods nulls fuel <;> rfl


end KayoSpec.EarleySpec

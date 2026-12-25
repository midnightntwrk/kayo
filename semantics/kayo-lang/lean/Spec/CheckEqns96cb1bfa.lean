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

theorem pools_resource_zero (t : KType) (env : CheckEnv) :
    __kayo_fn_pools_resource_fuel 0 t env = .timeout := rfl

theorem pools_resource_raw_succ (__k : Nat) (t : KType) (env : CheckEnv) :
    runFuel kayo_pools_resource_step (__k + 1) (.call_pools_resource t env) =
      tagOutcome kayo_pools_resourceOut.ret_pools_resource (KayoProg.run (__kayo_body_pools_resource t env) (runFuel kayo_pools_resource_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pools_resource t env) (runFuel kayo_pools_resource_step __k) kayo_pools_resourceOut.ret_pools_resource

theorem pools_resource_succ (__k : Nat) (t : KType) (env : CheckEnv) :
    __kayo_fn_pools_resource_fuel (__k + 1) t env = KayoProg.run (__kayo_body_pools_resource t env) (runFuel kayo_pools_resource_step __k) := by
  unfold __kayo_fn_pools_resource_fuel
  rw [pools_resource_raw_succ]
  cases KayoProg.run (__kayo_body_pools_resource t env) (runFuel kayo_pools_resource_step __k) <;> rfl

theorem pools_resource_dispatch (__k : Nat) (t : KType) (env : CheckEnv) :
    runFuel kayo_pools_resource_step __k (.call_pools_resource t env) = tagOutcome kayo_pools_resourceOut.ret_pools_resource (__kayo_fn_pools_resource_fuel __k t env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pools_resource_raw_succ, pools_resource_succ]

theorem pools_resource_return_tag (__k : Nat) (t : KType) (env : CheckEnv) (__out : kayo_pools_resourceOut)
    (__h : runFuel kayo_pools_resource_step __k (.call_pools_resource t env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_pools_resource __v ∧ __kayo_fn_pools_resource_fuel __k t env = .ok __v := by
  rw [pools_resource_dispatch] at __h
  cases __r : __kayo_fn_pools_resource_fuel __k t env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pools_resource_request_eval {ε : Type} (__k : Nat) (t : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_pools_resource (ε := ε) t env) (runFuel kayo_pools_resource_step __k) =
      match __kayo_fn_pools_resource_fuel __k t env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pools_resource KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pools_resource_dispatch]
  cases __kayo_fn_pools_resource_fuel __k t env <;> rfl

theorem pools_resource_request_run (__k : Nat) (t : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_pools_resource (ε := Empty) t env) (runFuel kayo_pools_resource_step __k) = __kayo_fn_pools_resource_fuel __k t env := by
  unfold KayoProg.run
  rw [pools_resource_request_eval]
  cases __kayo_fn_pools_resource_fuel __k t env <;> rfl


end KayoSpec

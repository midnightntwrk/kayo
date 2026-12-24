module
public import Spec.HookViews
public import Spec.DomainEqns
public import Spec.HelpersEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ground_zero (s : KoreSort) :
    __kayo_fn_ground_fuel 0 s = .timeout := rfl

theorem ground_raw_succ (__k : Nat) (s : KoreSort) :
    runFuel kayo_ground_step (__k + 1) (.call_ground s) =
      tagOutcome kayo_groundOut.ret_ground (KayoProg.run (__kayo_body_ground s) (runFuel kayo_ground_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ground s) (runFuel kayo_ground_step __k) kayo_groundOut.ret_ground

theorem ground_succ (__k : Nat) (s : KoreSort) :
    __kayo_fn_ground_fuel (__k + 1) s = KayoProg.run (__kayo_body_ground s) (runFuel kayo_ground_step __k) := by
  unfold __kayo_fn_ground_fuel
  rw [ground_raw_succ]
  cases KayoProg.run (__kayo_body_ground s) (runFuel kayo_ground_step __k) <;> rfl

theorem ground_dispatch (__k : Nat) (s : KoreSort) :
    runFuel kayo_ground_step __k (.call_ground s) = tagOutcome kayo_groundOut.ret_ground (__kayo_fn_ground_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ground_raw_succ, ground_succ]

theorem ground_return_tag (__k : Nat) (s : KoreSort) (__out : kayo_groundOut)
    (__h : runFuel kayo_ground_step __k (.call_ground s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ground __v ∧ __kayo_fn_ground_fuel __k s = .ok __v := by
  rw [ground_dispatch] at __h
  cases __r : __kayo_fn_ground_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ground_request_eval {ε : Type} (__k : Nat) (s : KoreSort) :
    KayoProg.eval (__kayo_req_ground (ε := ε) s) (runFuel kayo_ground_step __k) =
      match __kayo_fn_ground_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ground KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ground_dispatch]
  cases __kayo_fn_ground_fuel __k s <;> rfl

theorem ground_request_run (__k : Nat) (s : KoreSort) :
    KayoProg.run (__kayo_req_ground (ε := Empty) s) (runFuel kayo_ground_step __k) = __kayo_fn_ground_fuel __k s := by
  unfold KayoProg.run
  rw [ground_request_eval]
  cases __kayo_fn_ground_fuel __k s <;> rfl


end KayoSpec

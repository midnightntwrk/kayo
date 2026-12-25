module
public import Spec.Usefulness

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem wilds_zero (n : UInt64) :
    __kayo_fn_wilds_fuel 0 n = .timeout := rfl

theorem wilds_raw_succ (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step (__k + 1) (.call_wilds n) =
      tagOutcome kayo_wildsOut.ret_wilds (KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) kayo_wildsOut.ret_wilds

theorem wilds_succ (__k : Nat) (n : UInt64) :
    __kayo_fn_wilds_fuel (__k + 1) n = KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) := by
  unfold __kayo_fn_wilds_fuel
  rw [wilds_raw_succ]
  cases KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) <;> rfl

theorem wilds_dispatch (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step __k (.call_wilds n) = tagOutcome kayo_wildsOut.ret_wilds (__kayo_fn_wilds_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [wilds_raw_succ, wilds_succ]

theorem wilds_return_tag (__k : Nat) (n : UInt64) (__out : kayo_wildsOut)
    (__h : runFuel kayo_wilds_step __k (.call_wilds n) = .ok __out) :
    ∃ __v : (List MPat), __out = .ret_wilds __v ∧ __kayo_fn_wilds_fuel __k n = .ok __v := by
  rw [wilds_dispatch] at __h
  cases __r : __kayo_fn_wilds_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem wilds_request_eval {ε : Type} (__k : Nat) (n : UInt64) :
    KayoProg.eval (__kayo_req_wilds (ε := ε) n) (runFuel kayo_wilds_step __k) =
      match __kayo_fn_wilds_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_wilds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, wilds_dispatch]
  cases __kayo_fn_wilds_fuel __k n <;> rfl

theorem wilds_request_run (__k : Nat) (n : UInt64) :
    KayoProg.run (__kayo_req_wilds (ε := Empty) n) (runFuel kayo_wilds_step __k) = __kayo_fn_wilds_fuel __k n := by
  unfold KayoProg.run
  rw [wilds_request_eval]
  cases __kayo_fn_wilds_fuel __k n <;> rfl


end KayoSpec

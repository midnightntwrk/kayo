module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem zeros_zero (n : Int) :
    __kayo_fn_zeros_fuel 0 n = .timeout := rfl

theorem zeros_raw_succ (__k : Nat) (n : Int) :
    runFuel kayo_zeros_step (__k + 1) (.call_zeros n) =
      tagOutcome kayo_zerosOut.ret_zeros (KayoProg.run (__kayo_body_zeros n) (runFuel kayo_zeros_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_zeros n) (runFuel kayo_zeros_step __k) kayo_zerosOut.ret_zeros

theorem zeros_succ (__k : Nat) (n : Int) :
    __kayo_fn_zeros_fuel (__k + 1) n = KayoProg.run (__kayo_body_zeros n) (runFuel kayo_zeros_step __k) := by
  unfold __kayo_fn_zeros_fuel
  rw [zeros_raw_succ]
  cases KayoProg.run (__kayo_body_zeros n) (runFuel kayo_zeros_step __k) <;> rfl

theorem zeros_dispatch (__k : Nat) (n : Int) :
    runFuel kayo_zeros_step __k (.call_zeros n) = tagOutcome kayo_zerosOut.ret_zeros (__kayo_fn_zeros_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [zeros_raw_succ, zeros_succ]

theorem zeros_return_tag (__k : Nat) (n : Int) (__out : kayo_zerosOut)
    (__h : runFuel kayo_zeros_step __k (.call_zeros n) = .ok __out) :
    ∃ __v : String, __out = .ret_zeros __v ∧ __kayo_fn_zeros_fuel __k n = .ok __v := by
  rw [zeros_dispatch] at __h
  cases __r : __kayo_fn_zeros_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem zeros_request_eval {ε : Type} (__k : Nat) (n : Int) :
    KayoProg.eval (__kayo_req_zeros (ε := ε) n) (runFuel kayo_zeros_step __k) =
      match __kayo_fn_zeros_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_zeros KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, zeros_dispatch]
  cases __kayo_fn_zeros_fuel __k n <;> rfl

theorem zeros_request_run (__k : Nat) (n : Int) :
    KayoProg.run (__kayo_req_zeros (ε := Empty) n) (runFuel kayo_zeros_step __k) = __kayo_fn_zeros_fuel __k n := by
  unfold KayoProg.run
  rw [zeros_request_eval]
  cases __kayo_fn_zeros_fuel __k n <;> rfl


end KayoSpec

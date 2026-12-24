module
public import Spec.BuiltinsInt

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem int_modpow_zero (a : Int) (b : Int) (m : Int) :
    __kayo_fn_int_modpow_fuel 0 a b m = .timeout := rfl

theorem int_modpow_raw_succ (__k : Nat) (a : Int) (b : Int) (m : Int) :
    runFuel kayo_int_modpow_step (__k + 1) (.call_int_modpow a b m) =
      tagOutcome kayo_int_modpowOut.ret_int_modpow (KayoProg.run (__kayo_body_int_modpow a b m) (runFuel kayo_int_modpow_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_int_modpow a b m) (runFuel kayo_int_modpow_step __k) kayo_int_modpowOut.ret_int_modpow

theorem int_modpow_succ (__k : Nat) (a : Int) (b : Int) (m : Int) :
    __kayo_fn_int_modpow_fuel (__k + 1) a b m = KayoProg.run (__kayo_body_int_modpow a b m) (runFuel kayo_int_modpow_step __k) := by
  unfold __kayo_fn_int_modpow_fuel
  rw [int_modpow_raw_succ]
  cases KayoProg.run (__kayo_body_int_modpow a b m) (runFuel kayo_int_modpow_step __k) <;> rfl

theorem int_modpow_dispatch (__k : Nat) (a : Int) (b : Int) (m : Int) :
    runFuel kayo_int_modpow_step __k (.call_int_modpow a b m) = tagOutcome kayo_int_modpowOut.ret_int_modpow (__kayo_fn_int_modpow_fuel __k a b m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [int_modpow_raw_succ, int_modpow_succ]

theorem int_modpow_return_tag (__k : Nat) (a : Int) (b : Int) (m : Int) (__out : kayo_int_modpowOut)
    (__h : runFuel kayo_int_modpow_step __k (.call_int_modpow a b m) = .ok __out) :
    ∃ __v : Int, __out = .ret_int_modpow __v ∧ __kayo_fn_int_modpow_fuel __k a b m = .ok __v := by
  rw [int_modpow_dispatch] at __h
  cases __r : __kayo_fn_int_modpow_fuel __k a b m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem int_modpow_request_eval {ε : Type} (__k : Nat) (a : Int) (b : Int) (m : Int) :
    KayoProg.eval (__kayo_req_int_modpow (ε := ε) a b m) (runFuel kayo_int_modpow_step __k) =
      match __kayo_fn_int_modpow_fuel __k a b m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_int_modpow KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, int_modpow_dispatch]
  cases __kayo_fn_int_modpow_fuel __k a b m <;> rfl

theorem int_modpow_request_run (__k : Nat) (a : Int) (b : Int) (m : Int) :
    KayoProg.run (__kayo_req_int_modpow (ε := Empty) a b m) (runFuel kayo_int_modpow_step __k) = __kayo_fn_int_modpow_fuel __k a b m := by
  unfold KayoProg.run
  rw [int_modpow_request_eval]
  cases __kayo_fn_int_modpow_fuel __k a b m <;> rfl


end KayoSpec

module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem is_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_is_value_fuel 0 th p = .timeout := rfl

theorem is_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_is_value_step (__k + 1) (.call_is_value th p) =
      tagOutcome kayo_is_valueOut.ret_is_value (KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) kayo_is_valueOut.ret_is_value

theorem is_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_is_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) := by
  unfold __kayo_fn_is_value_fuel
  rw [is_value_raw_succ]
  cases KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) <;> rfl

theorem is_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_is_value_step __k (.call_is_value th p) = tagOutcome kayo_is_valueOut.ret_is_value (__kayo_fn_is_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [is_value_raw_succ, is_value_succ]

theorem is_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_is_valueOut)
    (__h : runFuel kayo_is_value_step __k (.call_is_value th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_is_value __v ∧ __kayo_fn_is_value_fuel __k th p = .ok __v := by
  rw [is_value_dispatch] at __h
  cases __r : __kayo_fn_is_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem is_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_is_value (ε := ε) th p) (runFuel kayo_is_value_step __k) =
      match __kayo_fn_is_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_is_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, is_value_dispatch]
  cases __kayo_fn_is_value_fuel __k th p <;> rfl

theorem is_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_is_value (ε := Empty) th p) (runFuel kayo_is_value_step __k) = __kayo_fn_is_value_fuel __k th p := by
  unfold KayoProg.run
  rw [is_value_request_eval]
  cases __kayo_fn_is_value_fuel __k th p <;> rfl


end KayoSpec
